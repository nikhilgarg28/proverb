//! Running the ordinary code of macros (`macro.fn.code`).
//!
//! [`Comptime`] is the runner expansion asks for a use of a macro whose
//! body is ordinary code. It checks the code package (the package's ready
//! items, its macros as plain functions; see `proverb_macros::code`) through
//! every stage, the core checker included, and evaluates a macro's function
//! in the compile-time evaluator. The evaluator's host supplies the
//! functions of the code package's `macros` declarations: a template call
//! makes a [`Code`] value, kept in a table and held by the program as a
//! handle.

mod eligible;

use proverb_core::{Program, Ty};
use proverb_eval::int::Int;
use proverb_eval::{Host, Limit, Limits, Outcome, Prepared, Val};
use proverb_macros::code::{Arg, Code, Failure, Hole, Runner};
use proverb_macros::def::Category;
use proverb_resolve::{PackageSource, Resolved};
use proverb_syntax::shown::GENERATED;
use proverb_syntax::{Diagnostic, Parsed};

/// Resolve packages, running the ordinary code of their macros.
pub fn resolve(sources: Vec<PackageSource>) -> Resolved {
    deep(move || proverb_resolve::resolve_with(sources, &mut Comptime::new()))
}

/// Resolve packages whose files `proverb_resolve::parse_all` has parsed,
/// running the ordinary code of their macros.
pub fn resolve_parsed(
    sources: Vec<PackageSource>,
    parsed: Vec<Parsed>,
    threads: usize,
) -> Resolved {
    deep(move || {
        proverb_resolve::resolve_parsed_with(sources, parsed, threads, &mut Comptime::new())
    })
}

/// Run `f` on a thread whose stack is deep enough for the evaluator, which
/// recurses with the evaluated program's calls (512 at most). Evaluation
/// then runs where expansion asks for it, with no handing over between
/// threads for each use.
fn deep<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn_scoped(scope, f)
            .expect("a thread for expansion")
            .join()
            .unwrap_or_else(|p| std::panic::resume_unwind(p))
    })
}

/// The runner of macros' ordinary code. It evaluates on the thread that
/// expands, so it is made only on a thread [`deep`] made.
pub struct Comptime {
    checked: Option<(Program, Prepared)>,
    limits: Limits,
}

impl Comptime {
    fn new() -> Comptime {
        Comptime {
            checked: None,
            limits: Limits::default(),
        }
    }
}

impl Runner for Comptime {
    fn runs(&self) -> bool {
        true
    }

    fn prepare(&mut self, package: &str, files: &[(String, String)]) -> Vec<(usize, Diagnostic)> {
        self.checked = None;
        let resolved = proverb_resolve::resolve(vec![PackageSource {
            name: package.to_string(),
            standard: false,
            shown_under: String::new(),
            files: files.to_vec(),
        }]);
        let index = |path: &str| files.iter().position(|(p, _)| p == path);
        let mut found = Vec::new();
        for (names, file) in resolved.files.iter().zip(&resolved.world.files) {
            if let Some(i) = index(&file.path) {
                found.extend(names.diags.iter().map(|d| (i, d.clone())));
            }
        }
        if !found.is_empty() {
            return found;
        }
        let checked = proverb_types::check_with_locals(&resolved, 1);
        for (types, file) in checked.files.iter().zip(&resolved.world.files) {
            if let Some(i) = index(&file.path) {
                found.extend(types.diags.iter().map(|d| (i, d.clone())));
            }
        }
        if !found.is_empty() {
            return found;
        }
        let elaborated = proverb_elab::elaborate(&resolved, &checked, 0);
        for (file, d) in &elaborated.diags {
            if let Some(i) = index(&resolved.world.file(*file).path) {
                found.push((i, d.clone()));
            }
        }
        if !found.is_empty() {
            return found;
        }
        if let Some((file, d)) = proverb_elab::check_core(&resolved, &elaborated) {
            if let Some(i) = index(&resolved.world.file(file).path) {
                found.push((i, d));
            }
            return found;
        }
        let mut prepared = Prepared::new(&elaborated.program);
        prepared.trusted = false;
        self.checked = Some((elaborated.program, prepared));
        found
    }

    fn eligible(&mut self, function: &str) -> Result<(), Failure> {
        let Some((program, _)) = &self.checked else {
            return Ok(());
        };
        match eligible::check(program, function) {
            None => Ok(()),
            Some((chain, why)) => Err(Failure {
                message: format!("`{function}` cannot run while the program is compiled: {why}"),
                label: "its code calls what may not run then".into(),
                notes: vec![
                    format!("the calls: {}", chain.join(" → ")),
                    "macro code, and every function it calls, performs no input or output, calls no `trusted` or foreign function, takes or gives no permission and reads no mutable static".into(),
                ],
            }),
        }
    }

    fn call(&mut self, function: &str, generics: usize, args: &[Arg]) -> Result<Code, Failure> {
        let Some((program, prepared)) = &mut self.checked else {
            return Err(failure(format!(
                "`{function}` cannot run: its code is not checked"
            )));
        };
        let mut host = Values::default();
        let vals: Vec<Val> = args.iter().map(|a| host.arg(a)).collect();
        let limits = self.limits;
        let run = if generics == 0 {
            prepared.call(program, function, vals, limits, &mut host)
        } else {
            // a type that is none of the program's, for each parameter
            let any = program
                .structs
                .iter()
                .find(|d| last(&d.name) == ANY)
                .map(|d| Ty::Named(d.name.clone()))
                .unwrap_or(Ty::Unit);
            let types = vec![any; generics];
            prepared.call_generic(program, function, types, vals, limits, &mut host)
        };
        let chain = || {
            let mut calls = run.calls.clone();
            calls.dedup();
            format!("the calls when it stopped: {}", calls.join(" → "))
        };
        match &run.outcome {
            Outcome::Returned(v) => host
                .code(v)
                .ok_or_else(|| failure(format!("`{function}` gave a value that is not code"))),
            Outcome::Aborted => {
                let mut f = failure(format!("evaluating `{function}` panicked"));
                f.notes.push(chain());
                Err(f)
            }
            Outcome::Exhausted(limit) => {
                let what = match limit {
                    Limit::Steps => format!("{} steps", limits.steps),
                    Limit::Memory => format!("{} MiB of values", limits.memory >> 20),
                    Limit::Depth => format!("{} nested calls", limits.depth),
                };
                let mut f = failure(format!(
                    "evaluating `{function}` exceeded the limit of {what}"
                ));
                f.notes.push(chain());
                f.notes
                    .push("the limits are fixed so that every build gives the same result".into());
                Err(f)
            }
            Outcome::Forbidden(f) => {
                let mut fail = failure(format!(
                    "evaluating `{function}` called `{f}`, which is trusted and cannot run while the program is compiled"
                ));
                fail.notes.push(chain());
                Err(fail)
            }
            Outcome::Stuck(why) => Err(failure(format!(
                "evaluating `{function}` went wrong in the compiler: {why}"
            ))),
        }
    }
}

fn failure(message: String) -> Failure {
    Failure {
        message,
        label: "evaluated for this use".into(),
        notes: Vec::new(),
    }
}

/// The values of the `macros` declarations, by handle.
#[derive(Default)]
struct Values {
    table: Vec<Entry>,
}

enum Entry {
    Code(Code),
    /// a `ConstArray`'s elements
    Array(Vec<Val>),
}

const HANDLE: &str = "\u{A78F}h";
const ANY: &str = "\u{A78F}Any";

impl Values {
    fn push(&mut self, e: Entry) -> Val {
        self.table.push(e);
        let h = (self.table.len() - 1) as i128;
        Val::Struct(vec![(HANDLE.into(), Val::Int(Int::S(h)))])
    }

    fn handle(&mut self, c: Code) -> Val {
        self.push(Entry::Code(c))
    }

    fn arg(&mut self, a: &Arg) -> Val {
        match a {
            Arg::Code(i) => self.handle(Code::Arg(*i)),
            Arg::Int(n) => Val::Int(Int::parse(n).unwrap_or(Int::S(0))),
            Arg::Bool(b) => Val::Bool(*b),
            Arg::Array(xs) => {
                let vs = xs.iter().map(|x| self.arg(x)).collect();
                self.push(Entry::Array(vs))
            }
        }
    }

    fn entry(&self, v: &Val) -> Option<&Entry> {
        match v {
            Val::Struct(fs) => match fs.iter().find(|(f, _)| f == HANDLE) {
                Some((_, Val::Int(Int::S(h)))) => self.table.get(*h as usize),
                _ => None,
            },
            _ => None,
        }
    }

    fn code(&self, v: &Val) -> Option<Code> {
        match self.entry(v)? {
            Entry::Code(c) => Some(c.clone()),
            Entry::Array(_) => None,
        }
    }
}

/// The last segment of a declaration's name.
fn last(name: &str) -> &str {
    name.rsplit([':', '.']).next().unwrap_or(name)
}

/// The category of code a type of `macros` is, if it is one.
fn category(ty: &Ty) -> Option<Category> {
    let name = match ty {
        Ty::Apply(n, ..) | Ty::Named(n) => last(n),
        _ => return None,
    };
    Some(match name {
        "Expr" => Category::Expr,
        "Pat" => Category::Pat,
        "Type" => Category::Type,
        "Prop" => Category::Prop,
        "Var" | "Stmts" | "Items" | "Fields" | "Inits" | "Variants" | "Arms" | "Elems"
        | "Params" | "Args" => Category::Item,
        _ => return None,
    })
}

/// A constant as the literal that builds it.
fn literal(ty: &Ty, v: &Val) -> Option<String> {
    Some(match (ty, v) {
        (Ty::Bool, Val::Bool(b)) => b.to_string(),
        (Ty::Int(w), Val::Int(n)) => format!("{n}u{w}"),
        (Ty::SInt(w), Val::Int(n)) => format!("{n}i{w}"),
        (Ty::TargetInt(_, signed), Val::Int(n)) => {
            format!("{n}{}", if *signed { "isize" } else { "usize" })
        }
        _ => return None,
    })
}

impl Host for Values {
    fn claims(&self, f: &str) -> bool {
        f.strip_prefix(GENERATED).is_some_and(|rest| {
            matches!(rest, "var" | "len" | "get" | "append")
                || rest
                    .strip_prefix('t')
                    .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        })
    }

    fn call(&mut self, f: &str, types: &[Ty], args: &[Val]) -> Result<Val, String> {
        let op = f.strip_prefix(GENERATED).unwrap_or(f);
        match (op, args) {
            ("len", [a]) => {
                return match self.entry(a) {
                    Some(Entry::Array(vs)) => Ok(Val::Int(Int::S(vs.len() as i128))),
                    _ => Err("the length of a value that is not a ConstArray".into()),
                };
            }
            ("get", [a, Val::Int(Int::S(i))]) => {
                return match self.entry(a) {
                    Some(Entry::Array(vs)) => vs
                        .get(*i as usize)
                        .cloned()
                        .ok_or_else(|| "an index outside a ConstArray".into()),
                    _ => Err("an element of a value that is not a ConstArray".into()),
                };
            }
            ("append", [a, b]) => {
                let (Some(x), Some(y)) = (self.code(a), self.code(b)) else {
                    return Err("appending what is not code".into());
                };
                let mut parts = Vec::new();
                for c in [x, y] {
                    match c {
                        Code::Seq(cs) => parts.extend(cs),
                        c => parts.push(c),
                    }
                }
                return Ok(self.handle(Code::Seq(parts)));
            }
            _ => {}
        }
        let id = match args.first() {
            Some(Val::Int(Int::S(id))) => *id as usize,
            _ => return Err(format!("{f}: no index")),
        };
        if f.ends_with("var") {
            return Ok(self.handle(Code::Var(id)));
        }
        let category = types
            .first()
            .and_then(category)
            .ok_or_else(|| "a template whose type is not code".to_string())?;
        let mut holes = Vec::new();
        for (ty, v) in types.iter().skip(1).zip(&args[1..]) {
            holes.push(if category_of_value(ty) {
                Hole::Code(self.code(v).ok_or("a code value without a handle")?)
            } else {
                Hole::Lit(literal(ty, v).ok_or_else(|| {
                    format!("a value of type {ty:?} cannot be placed in a template")
                })?)
            });
        }
        Ok(self.handle(Code::Template {
            id,
            category,
            holes,
        }))
    }
}

fn category_of_value(ty: &Ty) -> bool {
    category(ty).is_some()
}
