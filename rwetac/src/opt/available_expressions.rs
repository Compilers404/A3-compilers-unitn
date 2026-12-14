use crate::opt::solver::AnalysisResults;
use crate::opt::cfg::Cfg;
use crate::opt::solver::Analysis;
use crate::wtac::wtac_ast::{self, Instruction, Value};
use std::collections::HashMap;
use crate::wtac::wtac_ast::BinaryOp;
use crate::wtac::wtac_ast::WType;
use crate::wtac::wtac_ast::UnaryOp;
use std::collections::HashSet;
use std::cmp::Ordering;
use crate::opt::cfg::get_instr_id;

/// Forward must analysis: computes the set of available expressions at each program point.
#[derive(Debug, Clone)]
pub struct AvailableExpressionsAnalysis {
    globals : HashSet<String>
}

impl AvailableExpressionsAnalysis {    
    pub fn new(cfg : & Cfg) -> Self {
        AvailableExpressionsAnalysis { globals: cfg.globals.keys().cloned().collect() } 
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
// NOTE: It does NOT include the destination
// if we have c = a + b and d = a + b, we should be able to say that both a + b expressions are the same
pub enum Expression {
    Unary {
        op: UnaryOp,
        src: Value,
        // t: WType, Do we need it?
    },
    Binary {
        op: BinaryOp,
        src1: Value,
        src2: Value,
        // t: WType, Do we need it?
    },
    // Should have copy be here too?
   /* Copy { 
        src: Value, 
        dst: Value, 
        //t: WType Do we need it
    }, */
}

pub fn is_commutative(op: &BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Add
            | BinaryOp::Mult
            | BinaryOp::And
            | BinaryOp::Or
            | BinaryOp::Eq
            | BinaryOp::Neq
    )
}

pub fn insert_exp(set: &mut HashSet<Expression>, expr: Expression) {
    match expr {
        Expression::Binary { op, src1, src2 } => {
            if is_commutative(&op) && cmp_value(&src1, &src2).is_gt() {
                set.insert(Expression::Binary {
                    op,
                    src1: src2,
                    src2: src1,
                });
            } else {
                set.insert(Expression::Binary { op, src1, src2 });
            }
        }
        Expression::Unary { .. } => {
            set.insert(expr);
        }
    }
}

impl Expression {
    /// Extracts the canonical `Expression` from an instruction, if it computes one.
    /// Commutative binary operands are ordered deterministically so `a + b` and
    /// `b + a` map to the same `Expression`.
    pub fn from_instr(instr: &Instruction) -> Option<Self> {
        match instr {
            Instruction::Binary { op, src1, src2, .. } => {
                let (src1, src2) = if is_commutative(op) && cmp_value(src1, src2).is_gt() {
                    (src2.clone(), src1.clone())
                } else {
                    (src1.clone(), src2.clone())
                };
                Some(Self::Binary {
                    op: op.clone(),
                    src1,
                    src2,
                })
            }
            Instruction::Unary { op, src, .. } => Some(Self::Unary {
                op: op.clone(),
                src: src.clone(),
            }),
            _ => None,
        }
    }

    /// Returns `true` if `var` appears as an operand (or memory base) of this expression.
    pub fn mentions_var(&self, var: &str) -> bool {
        let has_name = |v: &Value| match v {
            Value::Var(n) | Value::Mem { name: n, .. } => n == var,
            Value::Imm(_, _) => false,
        };
        match self {
            Expression::Binary { src1: ls, src2: rs, .. } => has_name(ls) || has_name(rs),
            Expression::Unary { src, .. } => has_name(src),
        }
    }
}

/*impl PartialEq for Expression{
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (
                Expression::Unary { op: op1, src: s1},
                Expression::Unary { op: op2, src: s2},
            ) => op1 == op2 && s1 == s2,

            (
                Expression::Binary { op: op1, src1: a1, src2: b1},
                Expression::Binary { op: op2, src1: a2, src2: b2},
            ) => {
                if op1 != op2{
                    return false;
                }
                let direct = a1 == a2 && b1 == b2;
                let swapped = is_commutative(op1) && a1 == b2 && b1 == a2;
                direct || swapped
            }

            _ => false,
        }
    }
}*/

impl Analysis for AvailableExpressionsAnalysis {
    type Fact = HashSet<Expression>;

    // Must analysis -> Intersection
    fn combine(&self, facts: &[&Self::Fact]) -> Self::Fact { // A

        let mut result = match facts.first(){
            None => return HashSet::new(),
            Some(&f) => f.clone(),
        };

        for &fact in &facts[1..] {
            result.retain(|item| fact.contains(item));
        }
        result
    }
   
    fn flow(&self, in_fact: &Self::Fact, lab_instr: (usize, &wtac_ast::Instruction)) -> Self::Fact { // B
        let mut fact = in_fact.clone();
        let instr = lab_instr.1;
        
        // KILL at a call: the callee may write any global, so drop any
        // expression that depends on a global variable.
        if matches!(instr, Instruction::FCall { .. }) {
            fact.retain(|expr| !self.globals.iter().any(|g| expr.mentions_var(g)));
        }
    
        // KILL: drop any expression whose operand is redefined
        let def = crate::opt::liveness::def_of_instr(instr);
        if let Some(ref def_name) = def {
            fact.retain(|expr| !expr.mentions_var(def_name));
        }
    
        // GEN: only pure ops (Mem aliasing is handled in memory.rs)
        if let Some(expr) = Expression::from_instr(instr) {
            let is_pure = |v: &Value| matches!(v, Value::Var(_) | Value::Imm(_, _));
            let pure = match &expr {
                Expression::Binary { src1, src2, .. } => is_pure(src1) && is_pure(src2),
                Expression::Unary { src, .. } => is_pure(src),
            };
            // skip self-updates like x = x + 1 (operand changed in place)
            let self_killed = def.as_deref().is_some_and(|d| expr.mentions_var(d));
            if pure && !self_killed {
                insert_exp(&mut fact, expr);
            }
        }

        fact
    }

    fn direction() -> super::solver::Direction {
        super::solver::Direction::Forwards
    }

    fn describe_fact(&self, fact: &Self::Fact) -> Vec<String> { // B
        fact.iter()
            .map(|expr| match expr {
                Expression::Binary { op, src1, src2 } => format!("{src1} {op} {src2}"),
                Expression::Unary { op, src } => format!("{op} {src}"),
            })
            .collect()
    }

    fn initial_fact(&self) -> Self::Fact { // A
        HashSet::new()
    }

    fn init_facts(&self, cfg: &Cfg) -> (HashMap<usize, Self::Fact>, HashMap<usize, Self::Fact>) { // C
        let mut in_facts = HashMap::new();
        let mut out_facts = HashMap::new();

        let all = all_exprs(cfg);

        for block_id in cfg.blocks.keys() {
            in_facts.insert(*block_id, self.initial_fact());
            let out = if *block_id == cfg.get_entry() {
                self.initial_fact()
            } else {
                all.clone()
            };
            out_facts.insert(*block_id, out);
        }

        (in_facts, out_facts)
    }
}

fn cmp_wtype(a: &WType, b: &WType) -> Ordering {
    match (a, b) {
        (WType::I32, WType::I32) | (WType::I64, WType::I64) => Ordering::Equal,
        (WType::I32, _) => Ordering::Less,
        (_, WType::I32) => Ordering::Greater,
        (WType::I64, _) => Ordering::Less,
        (_, WType::I64) => Ordering::Greater,
        (
            WType::FunType { param_type: p1, ret_type: r1 },
            WType::FunType { param_type: p2, ret_type: r2 },
        ) => {
            for (x, y) in p1.iter().zip(p2.iter()) {
                let ord = cmp_wtype(x, y);
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            p1.len().cmp(&p2.len()).then_with(|| match (r1, r2) {
                (None, None) => Ordering::Equal,
                (None, Some(_)) => Ordering::Less,
                (Some(_), None) => Ordering::Greater,
                (Some(x), Some(y)) => cmp_wtype(x, y),
            })
        }
    }
}

fn cmp_value(a: &Value, b: &Value) -> Ordering {
    match (a, b) {
        (Value::Var(n1), Value::Var(n2)) => n1.cmp(n2),
        (Value::Var(_), _) => Ordering::Less,
        (_, Value::Var(_)) => Ordering::Greater,
        (
            Value::Mem { name: n1, offset: o1, t: t1 },
            Value::Mem { name: n2, offset: o2, t: t2 },
        ) => n1
            .cmp(n2)
            .then_with(|| o1.cmp(o2))
            .then_with(|| cmp_wtype(t1, t2)),
        (Value::Mem { .. }, _) => Ordering::Less,
        (_, Value::Mem { .. }) => Ordering::Greater,
        (Value::Imm(v1, t1), Value::Imm(v2, t2)) => v1.cmp(v2).then_with(|| cmp_wtype(t1, t2)),
    }
}

fn all_exprs(cfg: &Cfg) -> HashSet<Expression> {
    let mut exprs = HashSet::new();
    for block in cfg.blocks.values() {
        for (_, instr) in &block.lab_instructions {
            if let Some(expr) = Expression::from_instr(instr) {
                insert_exp(&mut exprs, expr);
            }
        }
    }
    exprs
}

fn instr_dst_and_type(instr: &Instruction) -> Option<(&Value, &WType)> {
    match instr {
        Instruction::Binary { dst, t, .. } | Instruction::Unary { dst, t, .. } => Some((dst, t)),
        _ => None,
    }
}

fn with_dst(instr: &Instruction, new_dst: Value) -> Instruction {
    match instr {
        Instruction::Binary {
            op, src1, src2, t, ..
        } => Instruction::Binary {
            op: op.clone(),
            src1: src1.clone(),
            src2: src2.clone(),
            dst: new_dst,
            t: t.clone(),
        },
        Instruction::Unary { op, src, t, .. } => Instruction::Unary {
            op: op.clone(),
            src: src.clone(),
            dst: new_dst,
            t: t.clone(),
        },
        _ => instr.clone(),
    }
}

pub fn cse(cfg: &mut Cfg, res_ana: &AnalysisResults<AvailableExpressionsAnalysis>) -> bool { // C
    // Track all names already in scope so fresh temporaries never collide across fixpoint runs.
    let mut used_names: HashSet<String> = cfg
        .locals
        .iter()
        .map(|(name, _)| name.clone())
        .chain(cfg.params.iter().cloned())
        .chain(cfg.globals.keys().cloned())
        .collect();
    let mut next_tmp: usize = 0;

    // Find expressions that have at least one redundant evaluation and allocate a fresh temp for such expression
    let mut expr_temps: HashMap<Expression, String> = HashMap::new();
    let mut new_locals: Vec<(String, WType)> = Vec::new();

    for block_id in cfg.reverse_postorder() {
        let block = cfg.get_block(block_id);
        for (instr_id, instr) in &block.lab_instructions {
            let Some(expr) = Expression::from_instr(instr) else {
                continue;
            };
            if !res_ana.instr_in(block_id, *instr_id).contains(&expr) {
                continue;
            }
            if expr_temps.contains_key(&expr) {
                continue;
            }
            let Some((_, ty)) = instr_dst_and_type(instr) else {
                continue;
            };

            let tmp_name = loop {
                let candidate = format!("tmp.cse.{next_tmp}");
                next_tmp += 1;
                if used_names.insert(candidate.clone()) {
                    break candidate;
                }
            };
            new_locals.push((tmp_name.clone(), ty.clone()));
            expr_temps.insert(expr, tmp_name);
        }
    }

    if expr_temps.is_empty() {
        return false;
    }

    cfg.locals.extend(new_locals);

    // Rewrite redundant evaluations to copies from their temporary, and split
    // producer evaluations into `tmp = expr; dst = tmp`.
    let mut changed = false;

    for (&block_id, block) in cfg.blocks.iter_mut() {
        let mut new_instrs: Vec<Instruction> = Vec::with_capacity(block.lab_instructions.len());
        let mut block_changed = false;

        for (old_instr_id, instr) in &block.lab_instructions {
            let Some(expr) = Expression::from_instr(instr) else {
                new_instrs.push(instr.clone());
                continue;
            };
            let Some(tmp_name) = expr_temps.get(&expr) else {
                new_instrs.push(instr.clone());
                continue;
            };
            let Some((orig_dst, ty)) = instr_dst_and_type(instr) else {
                new_instrs.push(instr.clone());
                continue;
            };

            let is_available = res_ana.instr_in(block_id, *old_instr_id).contains(&expr);
            if is_available {
                // Redundant site: replace computation with a copy from the temporary.
                new_instrs.push(Instruction::Copy {
                    src: Value::Var(tmp_name.clone()),
                    dst: orig_dst.clone(),
                    t: ty.clone(),
                });
                block_changed = true;
            } else {
                // Producer site: skip self-overwriting instructions like `a = a + b`,
                // since the expression is immediately killed afterwards anyway.
                let overwrites_operand = matches!(orig_dst, Value::Var(d) if expr.mentions_var(d));
                if overwrites_operand {
                    new_instrs.push(instr.clone());
                } else {
                    let tmp_val = Value::Var(tmp_name.clone());
                    new_instrs.push(with_dst(instr, tmp_val.clone()));
                    new_instrs.push(Instruction::Copy {
                        src: tmp_val,
                        dst: orig_dst.clone(),
                        t: ty.clone(),
                    });
                    block_changed = true;
                }
            }
        }

        if block_changed {
            block.lab_instructions = new_instrs
                .into_iter()
                .enumerate()
                .map(|(idx, instr)| (get_instr_id(block_id, idx), instr))
                .collect();
            changed = true;
        }
    }

    changed
}
