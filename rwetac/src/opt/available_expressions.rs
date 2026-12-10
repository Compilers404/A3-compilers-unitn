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
        todo!()
    }

    fn init_facts(&self, cfg: &Cfg) -> (HashMap<usize, Self::Fact>, HashMap<usize, Self::Fact>) { // C
       todo!()
    }
}

pub fn cse(cfg: &mut Cfg, res_ana: &AnalysisResults<AvailableExpressionsAnalysis>) -> bool { // C
    todo!()
}
