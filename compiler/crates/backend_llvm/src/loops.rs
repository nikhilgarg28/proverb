//! Which functions run a loop.
use proverb_erase::{Program, Stmt, Value};

/// For every function of `program`, whether it is one of `emitted` that
/// contains a loop, or that calls such a function, directly or not.
///
/// A loop is told by its `Continue`: a `Loop` that nothing continues only
/// joins paths, as after an `if`. A call through a function pointer does not
/// count, because LLVM cannot see what it runs.
pub(crate) fn reach_loops(program: &Program, emitted: &[usize]) -> Vec<bool> {
    let mut reach = vec![false; program.functions.len()];
    let mut callers = vec![vec![]; program.functions.len()];
    let mut found = vec![];
    for &id in emitted {
        for statement in &program.functions[id].statements {
            match statement {
                Stmt::Continue(_) if !reach[id] => {
                    reach[id] = true;
                    found.push(id);
                }
                Stmt::Assign(_, Value::Call(callee, _)) => callers[*callee].push(id),
                _ => {}
            }
        }
    }
    while let Some(id) = found.pop() {
        for &caller in &callers[id] {
            if !reach[caller] {
                reach[caller] = true;
                found.push(caller);
            }
        }
    }
    reach
}
