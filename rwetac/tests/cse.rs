//! Tests for Available Expressions analysis and Common Subexpression Elimination (CSE).
//!
//! Run with output visible to inspect the before/after CFG and analysis facts:
//!     cargo test -p rwetac --test cse -- --nocapture

use rwetac::opt::{
    available_expressions::{self, AvailableExpressionsAnalysis},
    cfg::Cfg,
    copies::{self, AvailableCopiesAnalysis},
    facts,
    liveness::{self, LivenessAnalysis},
    solver::Solver,
};
use rwetac::resolver::Resolver;
use rwetac::typecheck::Typechecker;
use rwetac::wtac::wtac_ast as W;
use rwetac::wtac::wtac_gen::WtacGen;

fn cfg_for(src: &str, function: &str) -> Cfg {
    let lexer = rwetac::lexer::Lexer::new(src);
    let mut parser = rwetac::parser::Parser::new(lexer);
    let mut ast = parser.parse().expect("parse failed");
    Resolver::new().resolve(&mut ast).expect("resolve failed");
    let mut tc = Typechecker::new();
    tc.typecheck(&ast).expect("typecheck failed");
    let prog = WtacGen::new(tc).generate(ast);

    let globals: Vec<_> = prog
        .decls
        .iter()
        .filter(|t| matches!(t, W::TopLevel::Data { .. }))
        .cloned()
        .collect();

    prog.decls
        .into_iter()
        .filter_map(|tl| match tl {
            W::TopLevel::Function {
                name,
                body,
                params,
                locals,
                ..
            } if name == function => Some(Cfg::new(name, &params, &body, locals, &globals)),
            _ => None,
        })
        .next()
        .unwrap_or_else(|| panic!("function `{function}` not found"))
}

fn format_cfg(cfg: &Cfg) -> String {
    let mut out = String::new();
    for id in cfg.reverse_postorder() {
        let block = cfg.get_block(id);
        let label = block.label.as_deref().unwrap_or("");
        out.push_str(&format!(
            "Block {id} {label}  <- {:?}  -> {:?}\n",
            block.preds, block.succs
        ));
        for (instr_id, instr) in &block.lab_instructions {
            out.push_str(&format!("  {instr_id}: {}\n", instr.to_string().trim()));
        }
    }
    out
}

fn count_binop(cfg: &Cfg, target: W::BinaryOp) -> usize {
    cfg.blocks
        .values()
        .flat_map(|b| &b.lab_instructions)
        .filter(|(_, instr)| matches!(instr, W::Instruction::Binary { op, .. } if *op == target))
        .count()
}

/// Runs AvailableExpressionsAnalysis + CSE, printing the facts and before/after CFGs
/// (visible with `-- --nocapture`). Returns whether CSE modified the CFG.
fn inspect_cse(title: &str, src: &str, function: &str) -> (Cfg, bool) {
    let mut cfg = cfg_for(src, function);

    let analysis = AvailableExpressionsAnalysis::new(&cfg);
    let mut solver = Solver::new(&cfg, analysis.clone());
    solver.solve();
    let results = solver.into_results();

    let fact_dump = facts::collect(&cfg, &analysis, &results, "available expressions", true);
    let before = format_cfg(&cfg);

    let changed = available_expressions::cse(&mut cfg, &results);
    let after_cse = format_cfg(&cfg);

    // Also show what it looks like after copy propagation + DCE clean up the extra copies.
    let mut cleaned = cfg_for(src, function);
    available_expressions::cse(&mut cleaned, &results);
    let copy_ana = AvailableCopiesAnalysis::new(&cleaned);
    let mut copy_solver = Solver::new(&cleaned, copy_ana);
    copy_solver.solve();
    let copy_res = copy_solver.into_results();
    copies::copy_propagation(&mut cleaned, &copy_res);

    let live_ana = LivenessAnalysis::new(&cleaned);
    let mut live_solver = Solver::new(&cleaned, live_ana);
    live_solver.solve();
    let live_res = live_solver.into_results();
    liveness::dce(&mut cleaned, &live_res);
    let after_cleanup = format_cfg(&cleaned);

    println!("================ {title} ================");
    println!("--- AVAILABLE EXPRESSIONS FACTS ---\n{fact_dump}");
    println!("--- BEFORE CSE ---\n{before}");
    println!("--- AFTER CSE (changed = {changed}) ---\n{after_cse}");
    println!("--- AFTER CSE + COPY + DCE ---\n{after_cleanup}");

    (cfg, changed)
}

#[test]
fn cse_straight_line_duplicate() {
    let src = "
f(a : int, b : int) : int {
    c : int = a + b
    d : int = a + b
    return c * d
}
";
    let (cfg, changed) = inspect_cse("straight-line duplicate", src, "f");

    assert!(changed, "expected CSE to eliminate the redundant `a + b`");
    assert_eq!(
        count_binop(&cfg, W::BinaryOp::Add),
        1,
        "expected only one `+` after CSE"
    );
    assert!(
        cfg.locals
            .iter()
            .any(|(name, _)| name.starts_with("tmp.cse.")),
        "expected a fresh `tmp.cse.*` local to be registered in cfg.locals"
    );
}

#[test]
fn cse_survives_destination_overwrite() {
    let src = "
f(a : int, b : int) : int {
    c : int = a + b
    c = 99
    d : int = a + b
    return c * d
}
";
    let (cfg, changed) = inspect_cse("destination overwritten", src, "f");

    assert!(changed, "overwriting `c` must not kill `a + b`");
    assert_eq!(
        count_binop(&cfg, W::BinaryOp::Add),
        1,
        "expected only one `+` after CSE"
    );
}

#[test]
fn cse_killed_by_operand_redefinition() {
    let src = "
f(a : int, b : int) : int {
    c : int = a * b
    a = a + 1
    d : int = a * b
    return c + d
}
";
    let (cfg, changed) = inspect_cse("operand redefined (kill)", src, "f");

    assert!(
        !changed,
        "redefining `a` kills `a * b`, so CSE must not eliminate the second `a * b`"
    );
    assert_eq!(
        count_binop(&cfg, W::BinaryOp::Mult),
        2,
        "both `a * b` computations must remain"
    );
}

#[test]
fn cse_across_if_else_join() {
    let src = "
f(cond : bool, a : int, b : int) : int {
    res : int = 0
    if (cond) {
        c : int = a * b
        res = c
    } else {
        d : int = a * b
        res = d
    }
    x : int = a * b
    return res + x
}
";
    let (cfg, changed) = inspect_cse("if/else join (both branches)", src, "f");

    assert!(
        changed,
        "`a * b` is available on both branches, so `x = a * b` after the join should be eliminated"
    );
    assert_eq!(
        count_binop(&cfg, W::BinaryOp::Mult),
        2,
        "expected the 2 branch producers to remain and the 3rd post-join `a * b` to be eliminated"
    );
}

#[test]
fn cse_not_available_when_only_one_branch_computes_it() {
    let src = "
f(cond : bool, a : int, b : int) : int {
    res : int = 0
    if (cond) {
        res = a * b
    }
    x : int = a * b
    return res + x
}
";
    let (cfg, changed) = inspect_cse("if without else (must analysis)", src, "f");

    assert!(
        !changed,
        "`a * b` is only computed on one path, so it must NOT be available after the join"
    );
    assert_eq!(
        count_binop(&cfg, W::BinaryOp::Mult),
        2,
        "both `a * b` computations must remain"
    );
}

#[test]
fn cse_loop_invariant_expression() {
    let src = "
f(a : int, b : int, n : int) : int {
    base : int = a * b
    i : int = 0
    acc : int = base
    while (i < n) {
        acc = acc + (a * b)
        i = i + 1
    }
    return acc
}
";
    let (cfg, changed) = inspect_cse("loop invariant expression", src, "f");

    assert!(
        changed,
        "`a * b` is computed before the loop and neither `a` nor `b` changes inside"
    );
    assert_eq!(
        count_binop(&cfg, W::BinaryOp::Mult),
        1,
        "expected `a * b` inside the loop to be replaced by a copy from `tmp.cse.0`"
    );
}

#[test]
fn cse_commutative_operands() {
    let src = "
f(a : int, b : int) : int {
    c : int = a + b
    d : int = b + a
    e : int = a - b
    g : int = b - a
    return (c * d) + (e * g)
}
";
    let (cfg, changed) = inspect_cse("commutative vs non-commutative", src, "f");

    assert!(changed, "expected `b + a` to reuse `a + b`");
    // 2 `+` left: one for `a + b` (reused by `b + a`) and one for the final return `(c * d) + (e * g)`
    assert_eq!(
        count_binop(&cfg, W::BinaryOp::Add),
        2,
        "expected `b + a` to be eliminated, leaving `a + b` and the return `+`"
    );
    // `-` is NOT commutative: both `a - b` and `b - a` must stay (plus the prologue `__stack_pointer - 0`)
    assert_eq!(
        count_binop(&cfg, W::BinaryOp::Sub),
        3,
        "`a - b` and `b - a` are not commutative and must both remain"
    );
}

#[test]
fn cse_call_kills_global_expressions() {
    let src = "
glob : int = 1
bump() : int {
    glob = glob + 1
    return 0
}
f(a : int, b : int) : int {
    x : int = glob * 2
    y : int = a + b
    r : int = bump()
    z : int = glob * 2
    w : int = a + b
    return x + y + r + z + w
}
";
    let (cfg, changed) = inspect_cse("function call kills global expressions", src, "f");

    assert!(
        changed,
        "local expression `a + b` should still survive the call"
    );
    assert_eq!(
        count_binop(&cfg, W::BinaryOp::Mult),
        2,
        "`glob * 2` must be killed by `bump()` and recomputed afterwards"
    );
    // `a + b` (1 after CSE) + 4 additions in `x + y + r + z + w` = 5
    assert_eq!(
        count_binop(&cfg, W::BinaryOp::Add),
        5,
        "local `a + b` should be eliminated across the call"
    );
}
