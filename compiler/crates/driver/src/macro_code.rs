//! Running the code of macros (RFC 0016, `macro.fn.code`): the program
//! elaboration hands over is checked, compiled for its exact types and run
//! by the compiler's evaluator (`proverb_eval`).

use proverb_core::chapter13 as c;
use proverb_elab::from_source::{Failed, MacroCode, Rejected, Value};
use proverb_erase::chapter13::{Checked13, Specialization, erase_with};
use proverb_eval::{Bound, Budget, Host, Stop, Val, run_with};
use proverb_store::terms::Store;
use proverb_target::Target;
use std::collections::HashSet;

/// The macros' own code, compiled once for a build.
pub struct MacroRun<'a> {
    /// the library's functions, whose bodies are checked already
    library: &'a HashSet<String>,
    /// the library's logical declarations, admitted once for every check
    /// after it
    kernel: Option<&'a c::kernel::LibraryKernel>,
    /// the package's target: macro code sees its sizes and `usize`
    target: Target,
    threads: usize,
    program: Option<proverb_erase::Program>,
}

impl<'a> MacroRun<'a> {
    pub fn new(
        library: &'a HashSet<String>,
        kernel: Option<&'a c::kernel::LibraryKernel>,
        target: Target,
        threads: usize,
    ) -> Self {
        MacroRun {
            library,
            kernel,
            target,
            threads,
            program: None,
        }
    }
}

/// What the run is given for a function with no body: such a function
/// stands for a template, and a call of it yields a value that records it
/// and its arguments. Functions are numbered as the program has them, and
/// the arguments of the use follow.
struct Templates {
    names: Vec<String>,
}

impl Host for Templates {
    fn call(&mut self, name: &str, args: Vec<Val>) -> Option<Result<Val, String>> {
        let at = self.names.iter().position(|n| n == name)?;
        // The numbers of made values are one space: a function's index for
        // a template, and past the last function, an argument of the use
        // (`MacroRun::run`). Whatever else comes to make values takes
        // numbers from the same place.
        Some(Ok(Val::Made(at as u32, args)))
    }
}

impl MacroCode for MacroRun<'_> {
    fn load(&mut self, st: &mut Store, mut program: c::Program) -> Result<(), Rejected> {
        let checked = Checked13::filling_after(
            st,
            &mut program,
            &|n| self.library.contains(n),
            &proverb_elab::from_typed::FactSearch,
            self.kernel,
        )
        .map_err(|e| Rejected {
            why: format!("the code of a macro is rejected: {e}"),
            unproved: e.rule == c::error::Rule::ElabHole,
            at: (!e.decl.is_empty()).then(|| (e.decl.clone(), e.path.clone())),
        })?;
        // code for exact types only: the evaluator's values are trees, and
        // shared code reads bytes
        let erased = erase_with(
            &checked,
            self.target,
            Specialization::AlwaysSpecialize,
            self.threads,
        )
        .map_err(|e| Rejected {
            why: format!("the code of a macro cannot be compiled yet: {}", e.message),
            at: None,
            unproved: false,
        })?;
        self.program = Some(erased);
        Ok(())
    }

    fn run(&mut self, function: &str, args: Vec<Value>) -> Result<Value, Failed> {
        let cannot = |why: String| Failed::Cannot(why);
        let Some(program) = &self.program else {
            return Err(cannot("the code of a macro was not compiled".into()));
        };
        let Some(index) = program.functions.iter().position(|f| f.name == function) else {
            return Err(cannot(format!("the code of `{function}` was not compiled")));
        };
        let names: Vec<String> = program.functions.iter().map(|f| f.name.clone()).collect();
        let count = names.len() as u32;
        let given = args
            .into_iter()
            .map(|a| match a {
                // past the functions: arguments at even places, type
                // arguments at odd ones
                Value::Argument(i) => Ok(Val::Made(count + 2 * i, Vec::new())),
                Value::TypeArgument(i) => Ok(Val::Made(count + 2 * i + 1, Vec::new())),
                Value::Int(v) => Ok(Val::Int(v)),
                Value::Bool(b) => Ok(Val::Bool(b)),
                Value::Char(ch) => Ok(Val::Char(ch)),
                Value::Template(..) => {
                    Err(cannot("a template given to the code of a macro".into()))
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut host = Templates { names };
        let (result, _) = run_with(program, index, given, Budget::default(), &mut host);
        let names = host.names;
        fn value(names: &[String], v: Val) -> Result<Value, String> {
            Ok(match v {
                Val::Made(at, parts) => match names.get(at as usize) {
                    Some(name) => Value::Template(
                        name.clone(),
                        parts
                            .into_iter()
                            .map(|p| value(names, p))
                            .collect::<Result<_, _>>()?,
                    ),
                    None => {
                        let past = at - names.len() as u32;
                        if past.is_multiple_of(2) {
                            Value::Argument(past / 2)
                        } else {
                            Value::TypeArgument(past / 2)
                        }
                    }
                },
                Val::Int(v) => Value::Int(v),
                Val::Bool(b) => Value::Bool(b),
                Val::Char(ch) => Value::Char(ch),
                _ => return Err("a value that is neither code nor a literal".into()),
            })
        }
        match result {
            Ok(v) => value(&names, v)
                .map_err(|why| cannot(format!("the code of `{function}` yields {why}"))),
            Err(Stop::Abort) => Err(Failed::Stopped("aborts".into())),
            Err(Stop::Stuck(why)) => Err(cannot(format!(
                "the code of `{function}` cannot be run: {why}"
            ))),
            Err(Stop::Over(bound)) => Err(Failed::Stopped(
                match bound {
                    Bound::Steps => "takes more than ten million steps",
                    Bound::Bytes => "holds more than 256 MiB in its calls in progress",
                    Bound::Depth => "nests more than 512 calls",
                }
                .into(),
            )),
        }
    }
}
