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
    /// the functions the compiler supplies, by path
    supplied: Vec<(String, Supplied)>,
    /// the requirements the last run stated (`macro.require`)
    required: Vec<(String, u32)>,
}

/// A function the compiler supplies while macro code runs
/// (`macro.value.array`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Supplied {
    /// `ConstArray::len`
    Len,
    /// `ConstArray::get`
    Get,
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
            supplied: Vec::new(),
            required: Vec::new(),
        }
    }
}

/// What the run is given for a function with no body: one the compiler
/// supplies is computed, and any other stands for a template, a call of
/// which yields a value that records it and its arguments.
///
/// The numbers of made values are one space: a function's index for a
/// template, and past the last function, by their remainder by
/// [`KINDS`]: an argument of the use, a type argument of the use, a
/// `ConstArray` whose entries are its parts, and the type of a field of
/// the subject (`Made::kind`).
struct Templates<'a> {
    names: Vec<String>,
    supplied: &'a [(String, Supplied)],
    /// each `require` call made, and the field it was given
    required: Vec<(String, u32)>,
}

/// How many kinds of made values follow the functions.
const KINDS: u32 = 4;

/// The kinds of made values past the functions, each with its place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Made {
    Argument(u32),
    TypeArgument(u32),
    Array,
    FieldType(u32),
}

impl Made {
    fn number(self, functions: u32) -> u32 {
        functions
            + match self {
                Made::Argument(i) => KINDS * i,
                Made::TypeArgument(i) => KINDS * i + 1,
                Made::Array => 2,
                Made::FieldType(i) => KINDS * i + 3,
            }
    }

    fn kind(number: u32, functions: u32) -> Option<Made> {
        let past = number.checked_sub(functions)?;
        let i = past / KINDS;
        Some(match past % KINDS {
            0 => Made::Argument(i),
            1 => Made::TypeArgument(i),
            2 => Made::Array,
            _ => Made::FieldType(i),
        })
    }
}

impl Host for Templates<'_> {
    fn call(&mut self, name: &str, args: Vec<Val>) -> Option<Result<Val, String>> {
        // a supplied function is generic: the run calls an instance of it,
        // named by its path and its type arguments
        let path = name.split_once('<').map_or(name, |(path, _)| path);
        if let Some((_, what)) = self.supplied.iter().find(|(p, _)| p == path) {
            let functions = self.names.len() as u32;
            let entries = match args.first() {
                Some(Val::Made(at, parts)) if Made::kind(*at, functions) == Some(Made::Array) => {
                    parts
                }
                _ => return Some(Err(format!("{path} of a value it does not know"))),
            };
            return Some(Ok(match (what, args.get(1)) {
                (Supplied::Len, _) => Val::Int(entries.len() as u128),
                // `Option`'s `Some` is its first variant, `None` its second
                (Supplied::Get, Some(Val::Int(i))) => match entries.get(*i as usize) {
                    Some(entry) => Val::Enum(0, vec![entry.clone()]),
                    None => Val::Enum(1, Vec::new()),
                },
                (Supplied::Get, _) => return Some(Err(format!("{path} with no index"))),
            }));
        }
        // a `require` call gives back the field, and records it
        // (`macro.require`)
        if proverb_typed::Macro::require_of(name).is_some() {
            let functions = self.names.len() as u32;
            return Some(match args.as_slice() {
                [Val::Struct(parts)] => match parts.as_slice() {
                    [Val::Made(at, inner)] if inner.is_empty() => {
                        match Made::kind(*at, functions) {
                            Some(Made::FieldType(k)) => {
                                self.required.push((name.to_string(), k));
                                Ok(args[0].clone())
                            }
                            _ => Err(format!("{name} of a value it does not know")),
                        }
                    }
                    _ => Err(format!("{name} of a value it does not know")),
                },
                _ => Err(format!("{name} of a value it does not know")),
            });
        }
        let at = self.names.iter().position(|n| n == name)?;
        Some(Ok(Val::Made(at as u32, args)))
    }
}

impl MacroCode for MacroRun<'_> {
    fn load(
        &mut self,
        st: &mut Store,
        mut program: c::Program,
        supplied: &[(String, String)],
    ) -> Result<(), Rejected> {
        self.supplied = supplied
            .iter()
            .filter_map(|(lang, path)| {
                let what = match lang.as_str() {
                    "macros.const_array.len" => Supplied::Len,
                    "macros.const_array.get" => Supplied::Get,
                    _ => return None,
                };
                Some((path.clone(), what))
            })
            .collect();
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
        let made = |m: Made, parts: Vec<Val>| Val::Made(m.number(count), parts);
        let given = args
            .into_iter()
            .map(|a| match a {
                Value::Argument(i) => Ok(made(Made::Argument(i), Vec::new())),
                Value::TypeArgument(i) => Ok(made(Made::TypeArgument(i), Vec::new())),
                // `Struct<S> { fields }`, each `Field<S> { ty }`
                Value::Subject { fields } => Ok(Val::Struct(vec![made(
                    Made::Array,
                    (0..fields)
                        .map(|k| Val::Struct(vec![made(Made::FieldType(k), Vec::new())]))
                        .collect(),
                )])),
                Value::FieldType(k) => Ok(made(Made::FieldType(k), Vec::new())),
                Value::Field(k) => Ok(Val::Struct(vec![made(Made::FieldType(k), Vec::new())])),
                Value::Int(v) => Ok(Val::Int(v)),
                Value::Bool(b) => Ok(Val::Bool(b)),
                Value::Char(ch) => Ok(Val::Char(ch)),
                Value::Template(..) => {
                    Err(cannot("a template given to the code of a macro".into()))
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut host = Templates {
            names,
            supplied: &self.supplied,
            required: Vec::new(),
        };
        let (result, _) = run_with(program, index, given, Budget::default(), &mut host);
        self.required = host.required;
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
                    None => match Made::kind(at, names.len() as u32) {
                        Some(Made::Argument(i)) => Value::Argument(i),
                        Some(Made::TypeArgument(i)) => Value::TypeArgument(i),
                        Some(Made::FieldType(i)) => Value::FieldType(i),
                        Some(Made::Array) | None => {
                            return Err("an array of the compiler's".into());
                        }
                    },
                },
                Val::Int(v) => Value::Int(v),
                Val::Bool(b) => Value::Bool(b),
                Val::Char(ch) => Value::Char(ch),
                // a `Field<S>`: its type, which says which field it is
                Val::Struct(parts) => match parts.as_slice() {
                    [Val::Made(at, inner)] if inner.is_empty() => {
                        match Made::kind(*at, names.len() as u32) {
                            Some(Made::FieldType(k)) => Value::Field(k),
                            _ => return Err("a value that is neither code nor a literal".into()),
                        }
                    }
                    _ => return Err("a value that is neither code nor a literal".into()),
                },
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

    fn required(&mut self) -> Vec<(String, u32)> {
        std::mem::take(&mut self.required)
    }
}
