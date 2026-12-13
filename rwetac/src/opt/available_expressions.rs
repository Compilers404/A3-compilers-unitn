use crate::ast::BinOp;
use crate::opt::solver::AnalysisResults;
use crate::opt::cfg::Cfg;
use crate::opt::solver::Analysis;
use crate::wtac::wtac_ast::{self, Instruction, Value};
use std::collections::HashMap;
use crate::wtac::wtac_ast::BinaryOp;
use crate::wtac::wtac_ast::WType;
use crate::wtac::wtac_ast::UnaryOp;
use std::collections::HashSet;

/// Forward must analysis: computes the set of available expressions at each program point.
#[derive(Debug, Clone)]
pub struct AvailableExpressionsAnalysis {
}


impl AvailableExpressionsAnalysis {
    
    pub fn new(cfg : & Cfg) -> Self {
        AvailableExpressionsAnalysis {  }
    }
}

#[derive(Debug, Clone, Eq, Hash)]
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
    Copy { 
        src: Value, 
        dst: Value, 
        //t: WType Do we need it
    },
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

impl PartialEq for Expression{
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
}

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
   
    fn flow(&self, out_fact: &Self::Fact, lab_instr: (usize, &wtac_ast::Instruction)) -> Self::Fact { // B
        todo!()
    }

    fn direction() -> super::solver::Direction {
        super::solver::Direction::Forwards
    }

    /// The live variables by name.
    fn describe_fact(&self, fact: &Self::Fact) -> Vec<String> { // B
        todo!()
    }

    fn initial_fact(&self) -> Self::Fact { // A
        HashSet::new()
    }

    fn init_facts(&self, cfg: &Cfg) -> (HashMap<usize, Self::Fact>, HashMap<usize, Self::Fact>) { // C
       todo!()
    }
}

pub fn cse(cfg: &mut Cfg, res_ana: &AnalysisResults<AvailableExpressionsAnalysis>) -> bool { // C

    // We can initialize maap that shows us which variable stores the "original" expressions
    let mut expr_map: HashMap<Expression, String> = HashMap::new();
    
    todo!()
}
