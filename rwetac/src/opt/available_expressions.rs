use crate::ast::BinOp;
use crate::opt::solver::AnalysisResults;
use crate::opt::cfg::Cfg;
use crate::opt::solver::Analysis;
use crate::wtac::wtac_ast::{self, Instruction, Value};
use std::collections::HashMap;

/// Forward must analysis: computes the set of available expressions at each program point.
#[derive(Debug, Clone)]
pub struct AvailableExpressionsAnalysis {
}


impl AvailableExpressionsAnalysis {
    
    pub fn new(cfg : & Cfg) -> Self {
        todo!()
    }
}

impl Analysis for AvailableExpressionsAnalysis {
    type Fact = HashMap<Instruction, (Value, Vec<Value>)>;

    fn combine(&self, facts: &[&Self::Fact]) -> Self::Fact { // A
        todo!()
    }
   
    fn flow(&self, in_fact: &Self::Fact, lab_instr: (usize, &wtac_ast::Instruction)) -> Self::Fact { // B
        use wtac_ast::BinaryOp;

        let mut fact = in_fact.clone();
        let instr = lab_instr.1;

        // TODO: kill global-dependent entries on FCall once AvailableExpressionsAnalysis holds cfg.globals

        // KILL: drop any expression whose operand or cached dst is redefined
        let def = crate::opt::liveness::def_of_instr(instr);
        if let Some(ref def_name) = def {
            let uses_def =
                |v: &Value| matches!(v, Value::Var(n) | Value::Mem { name: n, .. } if n == def_name);
            fact.retain(|_, (dst, ops)| !uses_def(dst) && !ops.iter().any(uses_def));
        }

        // GEN: only pure ops (Mem aliasing is handled in memory.rs)
        let is_pure = |v: &Value| matches!(v, Value::Var(_) | Value::Imm(_, _));
        let new_expr = match instr {
            Instruction::Binary { op, src1, src2, dst: dst @ Value::Var(_), t }
                if is_pure(src1) && is_pure(src2) =>
            {
                let comm = matches!(
                    op,
                    BinaryOp::Add | BinaryOp::Mult | BinaryOp::And | BinaryOp::Or | BinaryOp::Eq | BinaryOp::Neq
                );
                // normalize order so a + b and b + a produce the same key
                let (s1, s2) = if comm && src1.to_string() > src2.to_string() {
                    (src2.clone(), src1.clone())
                } else {
                    (src1.clone(), src2.clone())
                };
                let key = Instruction::Binary {
                    op: op.clone(),
                    src1: s1.clone(),
                    src2: s2.clone(),
                    dst: Value::Var(String::new()), // dummy dst so key only reflects the RHS
                    t: t.clone(),
                };
                Some((key, dst.clone(), vec![s1, s2]))
            }
            Instruction::Unary { op, src, dst: dst @ Value::Var(_), t } if is_pure(src) => {
                let key = Instruction::Unary {
                    op: op.clone(),
                    src: src.clone(),
                    dst: Value::Var(String::new()), // dummy dst so key only reflects the RHS
                    t: t.clone(),
                };
                Some((key, dst.clone(), vec![src.clone()]))
            }
            _ => None,
        };

        if let Some((key, dst, ops)) = new_expr {
            // skip self-updates like x = x + 1 (operand changed in place)
            let self_killed = def
                .as_deref()
                .is_some_and(|d| ops.iter().any(|v| matches!(v, Value::Var(n) if n == d)));
            if !self_killed {
                fact.entry(key).or_insert((dst, ops)); // keep original holder if already available
            }
        }

        fact
    }

    fn direction() -> super::solver::Direction {
        super::solver::Direction::Forwards
    }

    // Print expr before dst so facts.rs doesn't filter it out when dst is a tmp.
    fn describe_fact(&self, fact: &Self::Fact) -> Vec<String> { // B
        fact.iter()
            .map(|(instr, (dst, _operands))| match instr {
                Instruction::Binary { op, src1, src2, .. } => {
                    format!("{src1} {op} {src2} -> {dst}")
                }
                Instruction::Unary { op, src, .. } => {
                    format!("{op} {src} -> {dst}")
                }
                other => format!("{} -> {dst}", other.to_string().trim()),
            })
            .collect()
    }

    fn initial_fact(&self) -> Self::Fact { // A
        todo!()
    }

    fn init_facts(&self, cfg: &Cfg) -> (HashMap<usize, Self::Fact>, HashMap<usize, Self::Fact>) { // C
       todo!()
    }
}

pub fn cse(cfg: &mut Cfg, res_ana: &AnalysisResults<AvailableExpressionsAnalysis>) -> bool { // C
    todo!()
}
