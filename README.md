# **Assignment 3**: Available expressions and CSE

**Authors:** Group 404 : Francesco Bertaiola, Serena Federici, Maria Eduarda Tosetti Guerra

## Solution

We implemented Available Expressions analysis and Common Subexpression Elimination and integrated them as a new `Pass::Cse` pass in the compiler's optimization pipeline.

We implemented an Expression representation (with operand canonicalization for commutative binary operators and Eq/Hash derives on IR operators): non-entry blocks are initialized to the universe of all CFG expressions, join points take set intersection, and the transfer function kills expressions whose operands are redefined while generating non-self-overwriting unary/binary expressions. Using these analysis results, CSE allocates one fresh temporary local (`tmp.cse.*`) per expression that has at least one redundant evaluation, and allows CSE to work across if/else joins, loops, and overwritten destinations while letting subsequent copy propagation and DCE clean up the extra copies.

In order to preserve correspondence between the original code and the optimized code, we decide to implement CSE only on binary and unary expressions, avoiding functions call and memory operations that could contain side effects. For the same reason, when we encounter a function call (which could modify globals), we discard any available expression that contains a global.

## Files changed

* `src/opt/available_expression.rs`: New file. The *AvailableExpressionAnalysis* struct is defined and implements the *Analysis* trait. The *cse* function is also implemented in this file
* `src/setting.rs`: Added a new variant called *Cse* to the enum *Pass*.
* `src/opt/optimizer.rs`: We added a new match arm for a match for *Pass::Cse*
* `src/wtac/wtac_ast.rs`: Added *Ord*, *PartialOrd* traits for *WType* and *Value*, to implement the commutative operand ordering and avoid storing duplicated expressions.
* `src/opt/cfg.rs`: Added a new locals field for the struct *Cfg*.
* `src/opt/mod.rs`: To add the new *available_expression* module

## Lessons learnt

* Let other optimization passes clean useless instructions: we decided to split productions into `tmp = expr; dst = tmp;`. It adds temporary variables when an expression is found for the first time. However, the useless ones are cleared by DCE, keeping CSE easy.
* We chose to introduce fresh temporary variables instead of tracking destinations, to handle overwritten destinations and branches with different targets without CFG backtracking.
* We introduced a new `Expression` type that holds the `Instruction` content without the destination, and has commutative operand ordering, in order to avoid creating problems with `Instruction` equality and hashing.