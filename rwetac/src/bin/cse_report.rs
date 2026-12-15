//! Generates a print-ready HTML before-and-after comparison report for CSE
//! over all `.eta` programs in a folder (default: `tests/`).
//!
//! Usage:
//!     cargo run --bin cse_report
//!     cargo run --bin cse_report -- tests -o tests/cse_report.html

use std::collections::HashMap;
use std::fmt::Write as _;
use std::fs;
use std::io::BufWriter;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result};
use clap::Parser;

use rwetac::emitter::Emitter;
use rwetac::lexer::Lexer;
use rwetac::opt::available_expressions::AvailableExpressionsAnalysis;
use rwetac::opt::cfg::Cfg;
use rwetac::opt::facts;
use rwetac::opt::optimizer;
use rwetac::opt::solver::Solver;
use rwetac::parser::Parser as EtaParser;
use rwetac::resolver::Resolver;
use rwetac::setting::Pipeline;
use rwetac::source_map::SourceMap;
use rwetac::typecheck::Typechecker;
use rwetac::wtac::wtac_ast::{self as W, Program, TopLevel};
use rwetac::wtac::wtac_gen::WtacGen;

#[derive(Parser, Debug)]
#[command(
    name = "cse_report",
    about = "Generate a print-ready HTML before/after comparison report for CSE"
)]
struct Cli {
    /// Directory containing `.eta` programs
    #[arg(default_value = "tests")]
    dir: PathBuf,

    /// Output HTML file path (defaults to `<dir>/cse_report.html`)
    #[arg(short, long)]
    output: Option<PathBuf>,

    /// Skip executing compiled `.wat` files through `runtime`
    #[arg(long)]
    no_run: bool,

    /// Also include Before/After `.wat` sections
    #[arg(long)]
    wat: bool,
}

const BASELINE_PIPELINE: &str = "fixpoint(cp,copy,cf,dce,ptr,stl)";
const CSE_PIPELINE: &str = "fixpoint(cp,copy,cf,dce,cse,ptr,stl)";

struct FuncCounts {
    name: String,
    unopt: usize,
    before: usize,
    after: usize,
}

struct RuntimeCheck {
    expected: Option<String>,
    before_res: Option<String>,
    after_res: Option<String>,
    status: CheckStatus,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CheckStatus {
    Pass,
    Fail,
    Skipped,
}

struct ProgramReport {
    id: String,
    file_name: String,
    source: String,
    func_counts: Vec<FuncCounts>,
    total_unopt: usize,
    total_before: usize,
    total_after: usize,
    before_wtac: String,
    after_wtac: String,
    before_wat: String,
    after_wat: String,
    facts_dumps: Vec<(String, String)>,
    runtime: RuntimeCheck,
}

enum ProgramEntry {
    Ok(ProgramReport),
    Err { file_name: String, error: String },
}

fn main() -> Result<()> {
    let args = Cli::parse();
    let dir = &args.dir;
    let output_path = args.output.unwrap_or_else(|| dir.join("cse_report.html"));

    let mut eta_files: Vec<PathBuf> = fs::read_dir(dir)
        .with_context(|| format!("Failed to read directory `{}`", dir.display()))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|ext| ext == "eta"))
        .collect();
    eta_files.sort();

    if eta_files.is_empty() {
        anyhow::bail!("No `.eta` files found in `{}`", dir.display());
    }

    let baseline_pipe = Pipeline::parse(BASELINE_PIPELINE)
        .map_err(|e| anyhow::anyhow!("Invalid baseline pipeline: {e}"))?;
    let cse_pipe =
        Pipeline::parse(CSE_PIPELINE).map_err(|e| anyhow::anyhow!("Invalid CSE pipeline: {e}"))?;

    let mut entries = Vec::with_capacity(eta_files.len());
    for path in &eta_files {
        let file_name = path
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        match analyze_program(path, &baseline_pipe, &cse_pipe, !args.no_run) {
            Ok(report) => entries.push(ProgramEntry::Ok(report)),
            Err(err) => entries.push(ProgramEntry::Err {
                file_name,
                error: format!("{err:#}"),
            }),
        }
    }

    let html = render_html(&entries, args.wat);
    if let Some(parent) = output_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    fs::write(&output_path, html)
        .with_context(|| format!("Failed to write report to `{}`", output_path.display()))?;

    println!(
        "Wrote CSE report for {} program(s) to {}",
        entries.len(),
        output_path.display()
    );
    Ok(())
}

fn analyze_program(
    path: &Path,
    baseline_pipe: &Pipeline,
    cse_pipe: &Pipeline,
    run_wasm: bool,
) -> Result<ProgramReport> {
    let raw_source =
        fs::read_to_string(path).with_context(|| format!("Failed to read `{}`", path.display()))?;
    let source = raw_source.replace("\r\n", "\n");

    let file_name = path
        .file_name()
        .unwrap_or_default()
        .to_string_lossy()
        .into_owned();
    let stem = path
        .file_stem()
        .unwrap_or_default()
        .to_string_lossy()
        .into_owned();
    let id = format!(
        "prog-{}",
        stem.chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '-' })
            .collect::<String>()
    );

    let expected = extract_expected(&source);

    let wtac_raw = compile_to_wtac(&source)?;
    let facts_dumps = compute_available_facts(&wtac_raw);

    let dummy_dump = Path::new(".");
    let wtac_before = optimizer::optmize(wtac_raw.clone(), false, dummy_dump, baseline_pipe, None);
    let wtac_after = optimizer::optmize(wtac_raw.clone(), false, dummy_dump, cse_pipe, None);

    let raw_counts: HashMap<String, usize> = W::function_counts(&wtac_raw).into_iter().collect();
    let before_counts_vec = W::function_counts(&wtac_before);
    let after_counts: HashMap<String, usize> =
        W::function_counts(&wtac_after).into_iter().collect();

    let mut func_counts = Vec::new();
    let mut total_unopt = 0;
    let mut total_before = 0;
    let mut total_after = 0;
    for (name, before_n) in before_counts_vec {
        if name == "length" {
            continue;
        }
        let unopt_n = *raw_counts.get(&name).unwrap_or(&0);
        let after_n = *after_counts.get(&name).unwrap_or(&0);
        total_unopt += unopt_n;
        total_before += before_n;
        total_after += after_n;
        func_counts.push(FuncCounts {
            name,
            unopt: unopt_n,
            before: before_n,
            after: after_n,
        });
    }

    let before_wtac = compact_indent(&format_user_wtac(&wtac_before));
    let after_wtac = compact_indent(&format_user_wtac(&wtac_after));
    let before_wat = emit_wat_string(wtac_before)?;
    let after_wat = emit_wat_string(wtac_after)?;

    let runtime = if run_wasm {
        verify_runtime(&stem, &before_wat, &after_wat, expected)
    } else {
        RuntimeCheck {
            expected,
            before_res: None,
            after_res: None,
            status: CheckStatus::Skipped,
        }
    };

    Ok(ProgramReport {
        id,
        file_name,
        source,
        func_counts,
        total_unopt,
        total_before,
        total_after,
        before_wtac,
        after_wtac,
        before_wat,
        after_wat,
        facts_dumps,
        runtime,
    })
}

fn extract_expected(source: &str) -> Option<String> {
    for line in source.lines() {
        if let Some(rest) = line.trim().strip_prefix("// EXPECT:") {
            return Some(rest.trim().to_string());
        }
    }
    None
}

fn compile_to_wtac(source: &str) -> Result<Program> {
    let source_map = SourceMap::new(source.to_string());
    let lexer = Lexer::new(source);
    let mut parser = EtaParser::new(lexer);
    let mut ast = parser.parse().map_err(|e| {
        let (line, col) = source_map.get_span_location(e.span());
        anyhow::anyhow!("Parsing failed at {line}:{col}: {e}")
    })?;

    let mut resolver = Resolver::new();
    resolver.resolve(&mut ast).map_err(|e| {
        let (line, col) = source_map.get_span_location(&e.span);
        anyhow::anyhow!("Resolving failed at {line}:{col}: {}", e.msg)
    })?;

    let mut tc = Typechecker::new();
    tc.typecheck(&ast).map_err(|e| {
        let msg = match e {
            rwetac::typecheck::TypeError::MismatchedTypes { msg, span, .. }
            | rwetac::typecheck::TypeError::Generic { msg, span } => {
                let (line, col) = source_map.get_span_location(&span);
                format!("Type error at {line}:{col}: {msg}")
            }
        };
        anyhow::anyhow!("{msg}")
    })?;

    Ok(WtacGen::new(tc).generate(ast))
}

fn compute_available_facts(prog: &Program) -> Vec<(String, String)> {
    let mut globals: Vec<TopLevel> = prog
        .decls
        .iter()
        .filter(|d| matches!(d, TopLevel::Data { .. }))
        .cloned()
        .collect();
    globals.push(TopLevel::Data {
        name: "__stack_pointer".to_string(),
        t: W::WType::I32,
        v: W::Value::Imm(0, W::WType::I32),
    });

    let mut dumps = Vec::new();
    for decl in &prog.decls {
        if let TopLevel::Function {
            name,
            body,
            params,
            locals,
            ..
        } = decl
        {
            if name == "length" {
                continue;
            }
            let cfg = Cfg::new(name.clone(), params, body, locals.clone(), &globals);
            let ana = AvailableExpressionsAnalysis::new(&cfg);
            let mut solver = Solver::new(&cfg, ana.clone());
            solver.solve();
            let res = solver.into_results();
            let dump = facts::collect(&cfg, &ana, &res, "available expressions", true);
            dumps.push((name.clone(), dump.to_string()));
        }
    }
    dumps
}

fn format_user_wtac(prog: &Program) -> String {
    let mut out = String::new();
    for decl in &prog.decls {
        if matches!(decl, TopLevel::Function { name, .. } if name == "length") {
            continue;
        }
        let _ = writeln!(out, "{decl}");
    }
    out.trim_end().to_string()
}

/// Compacts WTAC's 8-space nesting down to 2 spaces per level so side-by-side
/// code fits cleanly on an A4 page without clipping or awkward wrapping.
fn compact_indent(text: &str) -> String {
    text.lines()
        .map(|line| {
            let spaces = line.bytes().take_while(|&b| b == b' ').count();
            if spaces >= 4 {
                format!("{}{}", " ".repeat(spaces / 4), &line[spaces..])
            } else {
                line.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn emit_wat_string(prog: Program) -> Result<String> {
    let mut buf: Vec<u8> = Vec::new();
    {
        let writer = BufWriter::new(&mut buf);
        let mut emitter = Emitter::new(writer);
        emitter
            .emit(prog)
            .map_err(|e| anyhow::anyhow!("WASM emission failed: {e}"))?;
    }
    String::from_utf8(buf).context("Emitted WAT is not valid UTF-8")
}

fn verify_runtime(
    stem: &str,
    before_wat: &str,
    after_wat: &str,
    expected: Option<String>,
) -> RuntimeCheck {
    let tmp = std::env::temp_dir().join("rwetac_cse_report");
    let _ = fs::create_dir_all(&tmp);
    let before_path = tmp.join(format!("{stem}_before.wat"));
    let after_path = tmp.join(format!("{stem}_after.wat"));

    if fs::write(&before_path, before_wat).is_err() || fs::write(&after_path, after_wat).is_err() {
        return RuntimeCheck {
            expected,
            before_res: Some("io error".to_string()),
            after_res: Some("io error".to_string()),
            status: CheckStatus::Fail,
        };
    }

    let before_res = run_wat_file(&before_path);
    let after_res = run_wat_file(&after_path);

    let _ = fs::remove_file(&before_path);
    let _ = fs::remove_file(&after_path);

    let status = match (&before_res, &after_res) {
        (Ok(b), Ok(a)) if b == a => match &expected {
            Some(exp) if exp == a => CheckStatus::Pass,
            Some(_) => CheckStatus::Fail,
            None => CheckStatus::Pass,
        },
        _ => CheckStatus::Fail,
    };

    RuntimeCheck {
        expected,
        before_res: Some(before_res.unwrap_or_else(|e| format!("ERR: {e}"))),
        after_res: Some(after_res.unwrap_or_else(|e| format!("ERR: {e}"))),
        status,
    }
}

fn run_wat_file(wat_path: &Path) -> Result<String> {
    let runtime_bin = std::env::current_exe().ok().and_then(|exe| {
        let dir = exe.parent()?;
        let candidate = dir.join(if cfg!(windows) {
            "runtime.exe"
        } else {
            "runtime"
        });
        candidate.exists().then_some(candidate)
    });

    let output = if let Some(bin) = runtime_bin {
        Command::new(bin).arg(wat_path).output()
    } else {
        Command::new("cargo")
            .args(["run", "-q", "-p", "runtime", "--"])
            .arg(wat_path)
            .output()
    }
    .context("Failed to launch `runtime`")?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        anyhow::bail!("{}", stderr.trim());
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    for line in stdout.lines() {
        if let Some(rest) = line.trim().strip_prefix("Result :") {
            return Ok(extract_scalar_result(rest.trim()));
        }
    }
    anyhow::bail!("No `Result :` line in runtime output")
}

fn extract_scalar_result(raw: &str) -> String {
    let trimmed = raw.trim().trim_start_matches('[').trim_end_matches(']');
    for prefix in ["I64(", "I32("] {
        if let Some(inner) = trimmed
            .strip_prefix(prefix)
            .and_then(|s| s.strip_suffix(')'))
        {
            return inner.to_string();
        }
    }
    raw.to_string()
}

fn render_side_by_side_diff(before: &str, after: &str) -> (String, String) {
    let a: Vec<&str> = before.lines().collect();
    let b: Vec<&str> = after.lines().collect();
    let n = a.len();
    let m = b.len();

    let mut dp = vec![vec![0usize; m + 1]; n + 1];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            dp[i][j] = if a[i] == b[j] {
                dp[i + 1][j + 1] + 1
            } else {
                dp[i + 1][j].max(dp[i][j + 1])
            };
        }
    }

    let mut before_out = String::new();
    let mut after_out = String::new();
    let (mut i, mut j) = (0, 0);
    while i < n || j < m {
        if i < n && j < m && a[i] == b[j] {
            let esc = escape_html(a[i]);
            let _ = writeln!(before_out, "<span class=\"ln\">{esc}</span>");
            let _ = writeln!(after_out, "<span class=\"ln\">{esc}</span>");
            i += 1;
            j += 1;
        } else if i < n && (j == m || dp[i + 1][j] >= dp[i][j + 1]) {
            let esc = escape_html(a[i]);
            let _ = writeln!(before_out, "<span class=\"ln del\">{esc}</span>");
            i += 1;
        } else {
            let esc = escape_html(b[j]);
            let _ = writeln!(after_out, "<span class=\"ln add\">{esc}</span>");
            j += 1;
        }
    }

    (before_out, after_out)
}

fn escape_html(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            _ => out.push(c),
        }
    }
    out
}

fn format_delta(before: usize, after: usize) -> String {
    let diff = after as isize - before as isize;
    if diff < 0 {
        let pct = if before > 0 {
            ((-diff) as f64 / before as f64) * 100.0
        } else {
            0.0
        };
        format!("{diff} (-{pct:.1}%)")
    } else if diff > 0 {
        format!("+{diff}")
    } else {
        "0".to_string()
    }
}

fn runtime_text(rt: &RuntimeCheck) -> String {
    match rt.status {
        CheckStatus::Pass => {
            let val = rt.after_res.as_deref().unwrap_or("ok");
            format!("OK ({val})")
        }
        CheckStatus::Fail => {
            let b = rt.before_res.as_deref().unwrap_or("?");
            let a = rt.after_res.as_deref().unwrap_or("?");
            let exp = rt.expected.as_deref().unwrap_or("-");
            format!("FAIL (before={b}, after={a}, expect={exp})")
        }
        CheckStatus::Skipped => "skipped".to_string(),
    }
}

fn render_html(entries: &[ProgramEntry], include_wat: bool) -> String {
    let mut html = String::new();
    let _ = write!(
        html,
        r#"<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<title>Available Expressions &amp; CSE — Before / After Comparison</title>
<style>
  @page {{
    size: A4 portrait;
    margin: 14mm 14mm 16mm 14mm;
  }}
  * {{ box-sizing: border-box; }}
  html, body {{
    margin: 0;
    padding: 0;
    background: #ffffff;
    color: #111111;
    font-family: Georgia, "Times New Roman", serif;
    font-size: 10pt;
    line-height: 1.4;
    -webkit-print-color-adjust: exact;
    print-color-adjust: exact;
  }}
  .page {{
    max-width: 190mm;
    margin: 0 auto;
    padding: 12mm 6mm;
  }}
  @media print {{
    .page {{ max-width: none; padding: 0; }}
  }}
  h1 {{
    font-size: 15pt;
    margin: 0 0 4pt;
    font-weight: 700;
  }}
  .meta {{
    font-size: 8.5pt;
    color: #444;
    margin: 0 0 14pt;
    padding-bottom: 8pt;
    border-bottom: 1.5pt solid #111;
  }}
  .meta code {{
    font-family: "Consolas", "SFMono-Regular", Menlo, monospace;
    font-size: 8pt;
  }}
  h2 {{
    font-size: 12pt;
    margin: 0 0 6pt;
    padding-bottom: 3pt;
    border-bottom: 0.75pt solid #111;
    break-after: avoid;
    page-break-after: avoid;
  }}
  h3 {{
    font-size: 9.5pt;
    margin: 10pt 0 4pt;
    font-weight: 700;
    break-after: avoid;
    page-break-after: avoid;
  }}
  table {{
    width: 100%;
    border-collapse: collapse;
    font-size: 9pt;
    margin-bottom: 10pt;
    break-inside: avoid;
  }}
  thead tr {{
    border-top: 1pt solid #111;
    border-bottom: 0.75pt solid #111;
  }}
  tbody tr:last-child {{
    border-bottom: 1pt solid #111;
  }}
  th, td {{
    padding: 3.5pt 6pt;
    text-align: left;
  }}
  th.num, td.num {{
    text-align: right;
    font-variant-numeric: tabular-nums;
  }}
  code {{
    font-family: "Consolas", "SFMono-Regular", Menlo, monospace;
    font-size: 8.5pt;
  }}
  a {{ color: inherit; text-decoration: none; }}
  .program {{
    margin-top: 16pt;
    break-before: page;
    page-break-before: always;
  }}
  .program-head {{
    display: flex;
    justify-content: space-between;
    align-items: baseline;
    gap: 10pt;
  }}
  .runtime-note {{
    font-size: 8.5pt;
    color: #333;
    font-family: "Consolas", "SFMono-Regular", Menlo, monospace;
  }}
  .split {{
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 8pt;
    align-items: start;
  }}
  .box {{
    border: 0.5pt solid #bbb;
    background: #fafafa;
  }}
  .box-title {{
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
    font-size: 7.5pt;
    font-weight: 600;
    padding: 3pt 6pt;
    border-bottom: 0.5pt solid #bbb;
    background: #efefef;
  }}
  pre {{
    margin: 0;
    padding: 5pt 6pt;
    font-family: "Consolas", "SFMono-Regular", Menlo, monospace;
    font-size: 7.5pt;
    line-height: 1.35;
    white-space: pre-wrap;
    word-break: break-word;
  }}
  .facts pre {{
    font-size: 7pt;
    line-height: 1.3;
  }}
  .ln {{ display: block; padding: 0 2pt; }}
  .del {{ background: #fde8e8; }}
  .add {{ background: #e6f6e6; }}
  .err {{
    border: 0.75pt solid #a00;
    background: #fde8e8;
    padding: 6pt 8pt;
    font-family: "Consolas", "SFMono-Regular", Menlo, monospace;
    font-size: 8pt;
  }}
</style>
</head>
<body>
<div class="page">
  <h1>Available Expressions &amp; CSE — Before / After Comparison</h1>
  <p class="meta">
    Before (class compiler): <code>{}</code><br />
    After (with CSE): <code>{}</code><br />
    WTAC counts and IR exclude the built-in <code>length</code> function.
  </p>

  <h2>Overview</h2>
  <table>
    <thead>
      <tr>
        <th>Program</th>
        <th class="num">Unoptimized</th>
        <th class="num">Before</th>
        <th class="num">After</th>
        <th class="num">Delta</th>
        <th>Runtime</th>
      </tr>
    </thead>
    <tbody>
"#,
        escape_html(BASELINE_PIPELINE),
        escape_html(CSE_PIPELINE),
    );

    for entry in entries {
        match entry {
            ProgramEntry::Ok(r) => {
                let _ = writeln!(
                    html,
                    r##"      <tr>
        <td><a href="#{id}"><code>{name}</code></a></td>
        <td class="num">{unopt}</td>
        <td class="num">{before}</td>
        <td class="num">{after}</td>
        <td class="num">{delta}</td>
        <td><code>{rt}</code></td>
      </tr>"##,
                    id = r.id,
                    name = escape_html(&r.file_name),
                    unopt = r.total_unopt,
                    before = r.total_before,
                    after = r.total_after,
                    delta = escape_html(&format_delta(r.total_before, r.total_after)),
                    rt = escape_html(&runtime_text(&r.runtime)),
                );
            }
            ProgramEntry::Err { file_name, .. } => {
                let _ = writeln!(
                    html,
                    r#"      <tr>
        <td><code>{}</code></td>
        <td colspan="5">Compilation error</td>
      </tr>"#,
                    escape_html(file_name),
                );
            }
        }
    }

    html.push_str("    </tbody>\n  </table>\n");

    for (idx, entry) in entries.iter().enumerate() {
        let num = idx + 1;
        match entry {
            ProgramEntry::Ok(r) => render_program_section(&mut html, num, r, include_wat),
            ProgramEntry::Err { file_name, error } => {
                let _ = writeln!(
                    html,
                    r#"  <section class="program">
    <h2>{num}. <code>{}</code></h2>
    <div class="err">{}</div>
  </section>"#,
                    escape_html(file_name),
                    escape_html(error),
                );
            }
        }
    }

    html.push_str("</div>\n</body>\n</html>\n");
    html
}

fn render_program_section(html: &mut String, num: usize, r: &ProgramReport, include_wat: bool) {
    let (before_diff, after_diff) = render_side_by_side_diff(&r.before_wtac, &r.after_wtac);
    let rt = runtime_text(&r.runtime);

    let _ = writeln!(
        html,
        r#"  <section class="program" id="{id}">
    <h2 class="program-head">
      <span>{num}. <code>{name}</code></span>
      <span class="runtime-note">Runtime: {rt}</span>
    </h2>"#,
        id = r.id,
        name = escape_html(&r.file_name),
        rt = escape_html(&rt),
    );

    // Source
    let _ = writeln!(
        html,
        r#"    <h3>Source</h3>
    <div class="box"><pre>{}</pre></div>"#,
        escape_html(r.source.trim_end()),
    );

    // Per-function counts
    html.push_str(
        r#"    <h3>WTAC Instruction Counts</h3>
    <table>
      <thead>
        <tr>
          <th>Function</th>
          <th class="num">Unoptimized</th>
          <th class="num">Before</th>
          <th class="num">After</th>
          <th class="num">Delta</th>
        </tr>
      </thead>
      <tbody>
"#,
    );
    for fc in &r.func_counts {
        let _ = writeln!(
            html,
            r#"        <tr>
          <td><code>{}</code></td>
          <td class="num">{}</td>
          <td class="num">{}</td>
          <td class="num">{}</td>
          <td class="num">{}</td>
        </tr>"#,
            escape_html(&fc.name),
            fc.unopt,
            fc.before,
            fc.after,
            escape_html(&format_delta(fc.before, fc.after)),
        );
    }
    html.push_str("      </tbody>\n    </table>\n");

    // Side-by-side WTAC IR
    let _ = writeln!(
        html,
        r#"    <h3>WTAC IR — Before vs. After CSE</h3>
    <div class="split">
      <div class="box">
        <div class="box-title">Before (class compiler)</div>
        <pre>{before_diff}</pre>
      </div>
      <div class="box">
        <div class="box-title">After (with CSE)</div>
        <pre>{after_diff}</pre>
      </div>
    </div>"#
    );

    // Available expressions facts
    if !r.facts_dumps.is_empty() {
        html.push_str("    <h3>Available Expressions Facts</h3>\n");
        for (fn_name, dump) in &r.facts_dumps {
            let _ = writeln!(
                html,
                r#"    <div class="box facts" style="margin-bottom:6pt;">
      <div class="box-title"><code>{}</code></div>
      <pre>{}</pre>
    </div>"#,
                escape_html(fn_name),
                escape_html(dump.trim_end()),
            );
        }
    }

    // Optional WAT diff
    if include_wat {
        let (wat_before, wat_after) = render_side_by_side_diff(&r.before_wat, &r.after_wat);
        let _ = writeln!(
            html,
            r#"    <h3>Emitted WebAssembly (.wat)</h3>
    <div class="split">
      <div class="box">
        <div class="box-title">Before (.wat)</div>
        <pre>{wat_before}</pre>
      </div>
      <div class="box">
        <div class="box-title">After (.wat)</div>
        <pre>{wat_after}</pre>
      </div>
    </div>"#
        );
    }

    html.push_str("  </section>\n");
}
