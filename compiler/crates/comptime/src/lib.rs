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
use proverb_macros::code::{Arg, Code, CodePackage, Failure, Hole, Ran, Requirement, Runner};
use proverb_macros::decl::{Decl, Part};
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

/// `proverb_resolve::resolve_organized`, with macro code run by the
/// evaluator.
pub fn resolve_organized(
    sources: Vec<PackageSource>,
    parsed: Vec<Parsed>,
    organization: Vec<Option<proverb_resolve::organization::ModuleInput>>,
    edges: Vec<proverb_resolve::CrateEdges>,
    threads: usize,
) -> Resolved {
    deep(move || {
        proverb_resolve::resolve_organized_with(
            sources,
            parsed,
            organization,
            edges,
            threads,
            &mut Comptime::new(),
        )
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
    /// the code package, whose templates a generated declaration is read from
    package: Option<std::rc::Rc<CodePackage>>,
    /// the text of each literal of the code package, by its static
    texts: std::collections::HashMap<String, String>,
    /// the code package's structs and enums, by name, for placing their
    /// values as literals (`macro.literal`)
    shapes: std::rc::Rc<Shapes>,
    limits: Limits,
}

/// The fields of each struct and the variants of each enum and generic
/// enum, by name.
#[derive(Default)]
struct Shapes {
    structs: std::collections::HashMap<String, Vec<(String, Ty)>>,
    enums: std::collections::HashMap<String, Vec<(String, Vec<Ty>)>>,
}

impl Comptime {
    fn new() -> Comptime {
        Comptime {
            checked: None,
            package: None,
            texts: Default::default(),
            shapes: Default::default(),
            limits: Limits::default(),
        }
    }
}

impl Runner for Comptime {
    fn runs(&self) -> bool {
        true
    }

    fn prepare(&mut self, package: &str, code: &CodePackage) -> Vec<(usize, Diagnostic)> {
        self.package = Some(std::rc::Rc::new(code.clone()));
        let files = &code.files;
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
        let elaborated = proverb_elab::elaborate_macro_code(&resolved, &checked, 0);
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
        let program = &elaborated.program;
        self.shapes = std::rc::Rc::new(Shapes {
            structs: program
                .structs
                .iter()
                .map(|d| (d.name.clone(), d.fields.clone()))
                .chain(
                    program
                        .generics
                        .structs
                        .iter()
                        .map(|d| (d.definition.name.clone(), d.definition.fields.clone())),
                )
                .collect(),
            enums: program
                .enums
                .iter()
                .map(|d| (d.name.clone(), d.variants.clone()))
                .chain(
                    program
                        .generics
                        .enums
                        .iter()
                        .map(|d| (d.definition.name.clone(), d.definition.variants.clone())),
                )
                .collect(),
        });
        self.texts = elaborated
            .program
            .statics
            .iter()
            .filter_map(|s| match &s.init {
                proverb_core::Term::Bytes(t) => Some((s.name.clone(), t.clone())),
                _ => None,
            })
            .collect();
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

    fn call(&mut self, function: &str, generics: usize, args: &[Arg]) -> Result<Ran, Failure> {
        let Some((program, prepared)) = &mut self.checked else {
            return Err(failure(format!(
                "`{function}` cannot run: its code is not checked"
            )));
        };
        let mut host = Values {
            texts: self.texts.clone(),
            shapes: self.shapes.clone(),
            package: self.package.clone(),
            subject: args.iter().find_map(|a| match a {
                Arg::Decl(d) => Some(d.name.clone()),
                _ => None,
            }),
            ..Values::default()
        };
        let vals: Vec<Val> = args.iter().map(|a| host.arg(a)).collect();
        // the program names a function by its path in the package: the
        // macro's, whose module the caller does not say
        let names = program.fns.iter().map(|f| &f.name).chain(
            program
                .generics
                .functions
                .iter()
                .map(|f| &f.definition.name),
        );
        let tail = format!("::{function}");
        let mut matching: Vec<&String> = names
            .filter(|n| *n == function || n.ends_with(&tail))
            .collect();
        matching.dedup();
        let shown = function;
        let function: &str = match matching.as_slice() {
            [one] => one.as_str(),
            [] => function,
            _ => {
                return Err(failure(format!(
                    "`{function}` names more than one macro of the package; this compiler cannot tell them apart yet"
                )));
            }
        };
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
        // messages name the macro as it is written
        let function = shown
            .strip_prefix(GENERATED)
            .map_or(shown, |m| m.strip_prefix("mut").unwrap_or(m));
        let chain = || {
            let mut calls = run.calls.clone();
            calls.dedup();
            format!("the calls when it stopped: {}", calls.join(" → "))
        };
        match &run.outcome {
            // a function a macro took by `&mut` comes back whole: what it
            // gives is the body
            Outcome::Returned(v) => match host.code(v).or_else(|| match v {
                Val::Struct(fs) => fs
                    .iter()
                    .find(|(f, _)| f == "body")
                    .and_then(|(_, b)| host.code(b)),
                _ => None,
            }) {
                Some(code) => Ok(Ran {
                    code,
                    requires: std::mem::take(&mut host.requires),
                }),
                None => Err(failure(format!(
                    "`{function}` gave a value that is not code"
                ))),
            },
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
            // what the macro asked of a value that it cannot do
            Outcome::Stuck(why) if why.starts_with(MISUSE) => {
                Err(failure(format!("`{function}`: {}", &why[MISUSE.len()..])))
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
    /// the program's text literals, by the name of their statics
    texts: std::collections::HashMap<String, String>,
    package: Option<std::rc::Rc<CodePackage>>,
    /// what the run required (`macro.require`)
    requires: Vec<Requirement>,
    /// the name of the declaration the macro is used on, if any
    subject: Option<String>,
    /// how many variants were bound, for fresh names
    binds: usize,
    shapes: std::rc::Rc<Shapes>,
}

enum Entry {
    Code(Code),
    /// a `ConstArray`'s elements
    Array(Vec<Val>),
    /// a type, as written, and where, when it is a part's
    Text(String),
    Type(String, Option<proverb_syntax::Span>),
    /// a name: an identifier where a name is expected, a string elsewhere
    Name(String),
    /// the `#[attr(v)]` values of a part: each type and value as written
    Attrs(Vec<(String, String)>),
    /// a declaration a template made, with the implementations attached
    /// to it (`macro.value.generated`)
    Generated(Code, Vec<Code>),
    /// a function's signature: its name, what follows it, and its
    /// parameters as arguments (`macro.value.sig`)
    Sig(String, String, String),
    /// the type of an expression: the use's argument of this index, or
    /// `None` for code the macro made, whose type cannot be named yet
    TypeOf(Option<usize>),
    /// the source of code a macro made, which has none written
    Unwritten,
}

const HANDLE: &str = "\u{A78F}h";
/// How the host says that macro code used a value as the rule for it does
/// not allow, as opposed to the compiler failing.
const MISUSE: &str = "\u{A78F}misuse ";
const ANY: &str = "\u{A78F}Any";
const STR: &str = "\u{A78F}Str";
const OF: &str = "\u{A78F}of";
/// A field's struct (`macro.value.identity`): its package, file and name,
/// or empty
const OWNER: &str = "\u{A78F}owner";

impl Values {
    fn push(&mut self, e: Entry) -> Val {
        self.table.push(e);
        let h = (self.table.len() - 1) as i128;
        Val::Struct(vec![(HANDLE.into(), Val::Int(Int::S(h)))])
    }

    fn handle(&mut self, c: Code) -> Val {
        self.push(Entry::Code(c))
    }

    /// An `Expr`: its code, by a handle, its type and its source.
    fn expr(&mut self, c: Code, ty: Val, source: Val) -> Val {
        let Val::Struct(mut fs) = self.handle(c) else {
            unreachable!("a handle is a struct")
        };
        fs.push(("ty".into(), ty));
        fs.push(("source".into(), source));
        Val::Struct(fs)
    }

    /// The source of code a macro made, which is not written anywhere.
    fn unwritten(&mut self) -> Val {
        self.push(Entry::Unwritten)
    }

    fn arg(&mut self, a: &Arg) -> Val {
        match a {
            Arg::Code(i) => self.handle(Code::Arg(*i)),
            Arg::Expr(i, source) => {
                let ty = self.push(Entry::TypeOf(Some(*i)));
                let source = self.push(Entry::Name(source.clone()));
                self.expr(Code::Arg(*i), ty, source)
            }
            Arg::Int(n) => Val::Int(Int::parse(n).unwrap_or(Int::S(0))),
            Arg::Bool(b) => Val::Bool(*b),
            Arg::Str(t) => self.push(Entry::Name(t.clone())),
            Arg::Unit => Val::Unit,
            Arg::Fields(fs) => {
                Val::Struct(fs.iter().map(|(n, a)| (n.clone(), self.arg(a))).collect())
            }
            Arg::Variant(v, xs) => Val::Enum(v.clone(), xs.iter().map(|x| self.arg(x)).collect()),
            Arg::Array(xs) => {
                let vs = xs.iter().map(|x| self.arg(x)).collect();
                self.push(Entry::Array(vs))
            }
            Arg::Decl(d) => self.decl(d),
        }
    }

    /// A declaration value, as the code package's `macros` declares it:
    /// a struct of names, types, attributes and arrays of parts.
    fn decl(&mut self, d: &Decl) -> Val {
        if let Some(sig) = &d.sig {
            return self.function(d, sig);
        }
        let name = self.push(Entry::Name(d.name.clone()));
        // a generic item's type is applied to its parameters
        let ty = if d.generics.is_empty() {
            d.name.clone()
        } else {
            let ps: Vec<&str> = d.generics.iter().map(|(g, _)| g.as_str()).collect();
            format!("{}<{}>", d.name, ps.join(", "))
        };
        let ty = self.push(Entry::Text(ty));
        let generics = self.generics(d);
        let attrs = self.attrs(&d.attrs);
        let parts: Vec<Val> = d
            .parts
            .iter()
            .map(|p| {
                let v = self.part(p, d.kind == "Enum", Some(&d.owner));
                // a variant knows its enum, to be bound (`Variant::bind`)
                match v {
                    Val::Struct(mut fs) if d.kind == "Enum" => {
                        let of = self.push(Entry::Name(d.name.clone()));
                        fs.push((OF.into(), of));
                        Val::Struct(fs)
                    }
                    v => v,
                }
            })
            .collect();
        let parts = self.push(Entry::Array(parts));
        let list = if d.kind == "Enum" {
            "variants"
        } else {
            "fields"
        };
        Val::Struct(vec![
            ("name".into(), name),
            ("ty".into(), ty),
            (list.into(), parts),
            ("attrs".into(), attrs),
            ("generics".into(), generics),
            (HANDLE.into(), Val::Int(Int::S(i128::from(u64::MAX)))),
        ])
    }

    /// An item's type parameters, each a type.
    fn generics(&mut self, d: &Decl) -> Val {
        let gs: Vec<Val> = d
            .generics
            .iter()
            .map(|(g, at)| self.push(Entry::Type(g.clone(), Some(*at))))
            .collect();
        self.push(Entry::Array(gs))
    }

    /// The declaration value of a template that declares an item: read
    /// from its text, holding the code by a handle.
    fn generated(&mut self, code: Code) -> Result<Val, String> {
        let package = self.package.clone().ok_or("no code package")?;
        let params: Vec<String> = (0..64).map(|i| format!("{GENERATED}a{i}")).collect();
        let flat = proverb_macros::code::flatten(&code, &params, &package, Category::Item)?;
        let text = proverb_macros::code::unmark(&flat.text, &flat.members);
        let parsed = proverb_syntax::parse(&text);
        let d = parsed
            .tree
            .root()
            .children()
            .find_map(|item| proverb_macros::decl::of_item(item, &text))
            .ok_or("a template of a declaration that declares no struct or enum")?;
        let start = self.table.len();
        let v = self.decl(&d);
        // its parts are written in the generated text, not in a file
        for e in &mut self.table[start..] {
            if let Entry::Type(_, at) = e {
                *at = None;
            }
        }
        self.table.push(Entry::Generated(code, Vec::new()));
        let h = (self.table.len() - 1) as i128;
        let Val::Struct(mut fs) = v else {
            unreachable!("a declaration value is a struct")
        };
        for (f, x) in &mut fs {
            if f == HANDLE {
                *x = Val::Int(Int::S(h));
            }
        }
        Ok(Val::Struct(fs))
    }

    /// A function's declaration value: its parameters, signature and body.
    fn function(&mut self, d: &Decl, sig: &proverb_macros::decl::Sig) -> Val {
        let name = self.push(Entry::Name(d.name.clone()));
        let attrs = self.attrs(&d.attrs);
        let params: Vec<Val> = d.parts.iter().map(|p| self.part(p, false, None)).collect();
        let params = self.push(Entry::Array(params));
        let s = self.push(Entry::Sig(
            d.name.clone(),
            sig.rest.clone(),
            sig.args.clone(),
        ));
        let body = self.handle(Code::Body);
        let generics = self.generics(d);
        Val::Struct(vec![
            ("name".into(), name),
            ("params".into(), params),
            ("attrs".into(), attrs),
            ("generics".into(), generics),
            ("sig".into(), s),
            ("body".into(), body),
            (HANDLE.into(), Val::Int(Int::S(i128::from(u64::MAX)))),
        ])
    }

    /// A field, variant or parameter. A field has an `owner`: its struct, or
    /// empty for a variant's.
    fn part(&mut self, p: &Part, variant: bool, owner: Option<&str>) -> Val {
        let name = self.push(Entry::Name(p.name.clone()));
        let attrs = self.attrs(&p.attrs);
        if variant {
            // a variant's fields are no struct's
            let fields: Vec<Val> = p
                .parts
                .iter()
                .map(|f| self.part(f, false, Some("")))
                .collect();
            let fields = self.push(Entry::Array(fields));
            Val::Struct(vec![
                ("name".into(), name),
                ("fields".into(), fields),
                ("attrs".into(), attrs),
            ])
        } else {
            let ty = self.push(Entry::Type(p.ty.clone(), Some(p.ty_span)));
            let mut fs = vec![
                ("name".into(), name),
                ("ty".into(), ty),
                ("attrs".into(), attrs),
            ];
            if let Some(owner) = owner {
                fs.push((OWNER.into(), self.push(Entry::Text(owner.to_string()))));
            }
            Val::Struct(fs)
        }
    }

    fn attrs(&mut self, a: &[proverb_macros::decl::Attr]) -> Val {
        let list = a.iter().map(|a| (a.ty.clone(), a.value.clone())).collect();
        self.push(Entry::Attrs(list))
    }

    /// A field of a struct placed as a member, `e.$f` (`macro.value.identity`):
    /// its name and its struct.
    fn member(&self, v: &Val, template: usize, k: usize) -> Option<(String, String)> {
        let Val::Struct(fs) = v else {
            return None;
        };
        let owner = fs
            .iter()
            .find(|(f, _)| f == OWNER)
            .and_then(|(_, o)| self.text(o))?;
        let before = self
            .package
            .as_ref()?
            .templates
            .get(template)?
            .pieces
            .get(k)?;
        let before = before.trim_end();
        if owner.is_empty() || !before.ends_with('.') || before.ends_with("..") {
            return None;
        }
        Some((self.text(v)?, owner))
    }

    /// The text a value is placed as, when it is not code: a name or a
    /// type as written, or a part or declaration by its name.
    fn text(&self, v: &Val) -> Option<String> {
        match self.entry(v) {
            Some(Entry::Text(t) | Entry::Name(t) | Entry::Type(t, _)) => return Some(t.clone()),
            Some(_) => return None,
            None => {}
        }
        match v {
            Val::Struct(fs) => fs
                .iter()
                .find(|(f, _)| f == "name")
                .and_then(|(_, n)| self.text(n)),
            _ => None,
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
            Entry::Sig(name, rest, _) => Some(Code::Named(format!("{name}{rest}"))),
            Entry::TypeOf(Some(i)) => Some(Code::TypeOf(*i)),
            Entry::Generated(c, impls) => {
                let mut all = vec![c.clone()];
                all.extend(impls.iter().cloned());
                Some(Code::Seq(all))
            }
            _ => None,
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
        | "Generics" | "Params" | "Args" | "Impl" | "TraitImpl" | "Struct" | "Enum" | "Fn"
        | "Trait" | "Static" | "Decl" => Category::Item,
        _ => return None,
    })
}

impl Values {
    /// The type an implementation a template made is for, when the
    /// template says it plainly: `impl T {` or `impl X for T {`, `T` written
    /// or placed.
    fn implemented(&self, c: &Code) -> Option<String> {
        let Code::Template { id, holes, .. } = c else {
            return None;
        };
        let pieces = &self.package.as_ref()?.templates.get(*id)?.pieces;
        // the text of the head, splices placed as their text
        let mut head = String::new();
        for (k, p) in pieces.iter().enumerate() {
            if k > 0 {
                match holes.get(k - 1)? {
                    Hole::Lit(t) | Hole::Name(t) | Hole::Member(t, _) => head.push_str(t),
                    _ => return None,
                }
            }
            match p.find('{') {
                Some(b) => {
                    head.push_str(&p[..b]);
                    break;
                }
                None => head.push_str(p),
            }
        }
        let head = head.trim().strip_prefix("impl")?.trim();
        if head.starts_with('<') {
            return None;
        }
        let ty = head.rsplit(" for ").next()?.trim();
        let name = ty.split('<').next()?.trim();
        crate::is_name(name).then(|| name.to_string())
    }

    /// A value of a `Literal` type as the literal that builds it.
    fn literal(&self, ty: &Ty, v: &Val) -> Option<String> {
        if let Some(t) = literal(ty, v) {
            return Some(t);
        }
        match (ty, v) {
            (Ty::Unit, Val::Unit) => Some("()".into()),
            // a `str` of macro code is held by the host
            (Ty::Named(n), _) if last(n) == STR => Some(format!("{:?}", self.text(v)?)),
            (Ty::Named(n), Val::Struct(fs)) => {
                let fields = self.shapes.structs.get(n)?;
                let mut parts = Vec::new();
                for (f, t) in fields {
                    let (_, x) = fs.iter().find(|(g, _)| g == f)?;
                    parts.push(format!("{f}: {}", self.literal(t, x)?));
                }
                Some(format!("{} {{ {} }}", last(n), parts.join(", ")))
            }
            (Ty::Named(n), Val::Enum(v, xs)) => {
                let (_, ts) = self.shapes.enums.get(n)?.iter().find(|(w, _)| w == v)?;
                self.variant(&format!("{}::{v}", last(n)), ts, xs)
            }
            // `Option<T>`, whose variants are named alone and whose one
            // field is its argument
            (Ty::Apply(n, args, _), Val::Enum(v, xs))
                if last(n) == "Option" && self.shapes.enums.contains_key(n) =>
            {
                let [t] = args.as_slice() else {
                    return None;
                };
                self.variant(v, &vec![t.clone(); xs.len()], xs)
            }
            _ => None,
        }
    }

    fn variant(&self, head: &str, ts: &[Ty], xs: &[Val]) -> Option<String> {
        if xs.is_empty() {
            return Some(head.to_string());
        }
        let parts: Option<Vec<String>> =
            ts.iter().zip(xs).map(|(t, x)| self.literal(t, x)).collect();
        Some(format!("{head}({})", parts?.join(", ")))
    }
}

/// A constant of a type with no fields as the literal that builds it.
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
        method(f).is_some()
            || last(f).strip_prefix(GENERATED).is_some_and(|rest| {
                matches!(
                    rest,
                    "var"
                        | "len"
                        | "get"
                        | "append"
                        | "strlit"
                        | "concat"
                        | "streq"
                        | "require"
                        | "named"
                ) || rest
                    .strip_prefix('t')
                    .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
            })
    }

    fn call(&mut self, f: &str, types: &[Ty], args: &[Val]) -> Result<Val, String> {
        if let Some(m) = method(f) {
            return self.method(m, types, args);
        }
        let op = last(f).strip_prefix(GENERATED).unwrap_or(f);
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
            ("strlit", [Val::Int(Int::S(file)), Val::Int(Int::S(number))]) => {
                let text = self
                    .texts
                    .get(&format!("#text:{file}:{number}"))
                    .cloned()
                    .ok_or("a text literal the program does not hold")?;
                return Ok(self.push(Entry::Name(text)));
            }
            ("concat", [a, b]) => {
                let (Some(x), Some(y)) = (self.text(a), self.text(b)) else {
                    return Err("joining what is not text".into());
                };
                return Ok(self.push(Entry::Name(x + &y)));
            }
            ("streq", [a, b]) => {
                return Ok(Val::Bool(self.text(a) == self.text(b)));
            }
            ("named", [n]) => {
                let name = self.text(n).ok_or("a variable named by what is not text")?;
                return Ok(self.handle(Code::Named(name)));
            }
            ("require", [t, Val::Int(Int::S(id)), m]) => {
                let tr = self
                    .package
                    .as_ref()
                    .and_then(|p| p.traits.get(*id as usize).cloned())
                    .ok_or("a requirement of no trait")?;
                let (ty, at, of_arg) = match self.entry(t) {
                    Some(Entry::Type(t, at)) => (t.clone(), *at, None),
                    Some(Entry::Text(t)) => (t.clone(), None, None),
                    Some(Entry::TypeOf(Some(i))) => (String::new(), None, Some(*i)),
                    Some(Entry::TypeOf(None)) => {
                        return Err(format!(
                            "{MISUSE}the type of code a macro made cannot be named yet"
                        ));
                    }
                    _ => return Err("a requirement on what is not a type".into()),
                };
                let message = self.text(m).filter(|m| !m.is_empty());
                self.requires.push(Requirement {
                    ty,
                    at,
                    tr,
                    message,
                    of_arg,
                });
                return Ok(Val::Unit);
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
        for (k, (ty, v)) in types.iter().skip(1).zip(&args[1..]).enumerate() {
            // a signature declares a function: it is placed after `fn`
            // (`macro.value.sig`)
            if let Some(Entry::Sig(..)) = self.entry(v) {
                let after_fn = self
                    .package
                    .as_ref()
                    .and_then(|p| p.templates.get(id))
                    .and_then(|t| t.pieces.get(k))
                    .is_some_and(|piece| {
                        piece.trim_end().strip_suffix("fn").is_some_and(|before| {
                            before.is_empty()
                                || before.ends_with(|c: char| !c.is_alphanumeric() && c != '_')
                        })
                    });
                if !after_fn {
                    return Err(format!("{MISUSE}a Signature can be placed only after fn"));
                }
            }
            if let Some(Entry::TypeOf(None)) = self.entry(v) {
                return Err(format!(
                    "{MISUSE}the type of code a macro made cannot be named yet"
                ));
            }
            // whether the value may be placed where the splice is
            if let Some(pieces) = self
                .package
                .as_ref()
                .and_then(|p| p.templates.get(id))
                .map(|t| t.pieces.clone())
            {
                let kind = value_kind(ty).unwrap_or("");
                let name = match self.entry(v) {
                    Some(Entry::Name(n)) => Some(n.clone()),
                    _ => None,
                };
                if let Some(why) =
                    proverb_macros::place::misplaced(&pieces, k, kind, name.as_deref())
                {
                    return Err(format!("{MISUSE}{why}"));
                }
                // a variable declared as a parameter has the parameter's type
                if let (Some(Code::Var(x)), proverb_macros::place::Position::Binder(Some(decl))) =
                    (self.code(v), proverb_macros::place::position(&pieces, k))
                    && let Some(t) = var_type(ty)
                {
                    let decl = decl
                        .trim_start_matches("&mut ")
                        .trim_start_matches('&')
                        .trim();
                    let decl = match (&self.subject, decl) {
                        (Some(s), "Self") => s.clone(),
                        _ => decl.to_string(),
                    };
                    if !decl.contains(GENERATED) && decl != t {
                        let n = self
                            .package
                            .as_ref()
                            .and_then(|p| p.vars.get(x).cloned())
                            .unwrap_or_default();
                        return Err(format!(
                            "{MISUSE}`{n}` has type `{t}` and is declared as `{decl}`"
                        ));
                    }
                }
            }
            holes.push(if let Some(c) = self.code(v) {
                Hole::Code(c)
            } else if let Some(Entry::Name(n)) = self.entry(v) {
                Hole::Name(n.clone())
            } else if let Some((n, owner)) = self.member(v, id, k) {
                Hole::Member(n, owner)
            } else if let Some(t) = self.text(v) {
                Hole::Lit(t)
            } else if category_of_value(ty) {
                return Err("a code value without a handle".into());
            } else {
                Hole::Lit(self.literal(ty, v).ok_or_else(|| {
                    format!("a value of type {ty:?} cannot be placed in a template")
                })?)
            });
        }
        let made = Code::Template {
            id,
            category,
            holes,
        };
        if let Some(Ty::Apply(n, ..) | Ty::Named(n)) = types.first()
            && matches!(last(n), "Struct" | "Enum")
        {
            return self.generated(made);
        }
        if category == Category::Expr {
            let ty = self.push(Entry::TypeOf(None));
            let source = self.unwritten();
            return Ok(self.expr(made, ty, source));
        }
        Ok(self.handle(made))
    }
}

fn is_name(t: &str) -> bool {
    !t.is_empty() && t.chars().all(|c| c.is_alphanumeric() || c == '_')
}

/// The last name of a value's type, through a reference: `Type`,
/// `Fields`, `Expr` ..
fn value_kind(ty: &Ty) -> Option<&str> {
    match ty {
        Ty::Ref(_, _, t) => value_kind(t),
        Ty::Apply(n, ..) | Ty::Named(n) => Some(last(n)),
        _ => None,
    }
}

/// The type a `Var<T>` declares, as written, when it is one this compiler
/// can name: not a type parameter or `Any`.
fn var_type(ty: &Ty) -> Option<String> {
    match ty {
        Ty::Ref(_, _, t) => var_type(t),
        Ty::Apply(n, args, _) if last(n) == "Var" => match args.as_slice() {
            [t] => type_text(t),
            _ => None,
        },
        _ => None,
    }
}

/// A type as a program writes it, for the types a message names.
fn type_text(t: &Ty) -> Option<String> {
    Some(match t {
        Ty::Int(w) => format!("u{w}"),
        Ty::SInt(w) => format!("i{w}"),
        Ty::TargetInt(_, signed) => (if *signed { "isize" } else { "usize" }).into(),
        Ty::Bool => "bool".into(),
        Ty::Char => "char".into(),
        Ty::Unit => "()".into(),
        Ty::Float(w) => format!("f{w}"),
        Ty::Named(n) if last(n) != ANY && !last(n).starts_with(GENERATED) => last(n).into(),
        _ => return None,
    })
}

/// The methods of the `macros` declarations the host supplies, by the
/// core name of the method: its type and name.
const METHODS: &[&str] = &[
    "Attrs::has",
    "Attrs::get",
    "ConstArray::len",
    "ConstArray::is_empty",
    "Struct::add_impl",
    "Enum::add_impl",
    "Sig::named",
    "Sig::args",
    "Variant::bind",
    "ConstArray::new",
    "ConstArray::concat",
];

fn method(f: &str) -> Option<&'static str> {
    METHODS
        .iter()
        .find(|m| f == **m || f.ends_with(&format!("::{m}")))
        .copied()
}

impl Values {
    fn method(&mut self, m: &str, types: &[Ty], args: &[Val]) -> Result<Val, String> {
        let this = args.first().and_then(|a| self.entry(a));
        match (m, this) {
            ("Struct::add_impl" | "Enum::add_impl", _) => {
                let i = args
                    .get(1)
                    .and_then(|i| self.code(i))
                    .ok_or("attaching what is not code")?;
                // an implementation attached to a declaration is for it
                // (`macro.value.generated`)
                let decl = match &args[0] {
                    Val::Struct(fs) => fs
                        .iter()
                        .find(|(f, _)| f == "name")
                        .and_then(|(_, n)| self.text(n)),
                    _ => None,
                };
                if let (Some(decl), Some(of)) = (decl, self.implemented(&i))
                    && of != decl
                {
                    return Err(format!(
                        "{MISUSE}add_impl takes an implementation for `{decl}`, not one for `{of}`"
                    ));
                }
                let h = match &args[0] {
                    Val::Struct(fs) => match fs.iter().find(|(f, _)| f == HANDLE) {
                        Some((_, Val::Int(Int::S(h)))) => *h as usize,
                        _ => usize::MAX,
                    },
                    _ => usize::MAX,
                };
                match self.table.get_mut(h) {
                    Some(Entry::Generated(_, impls)) => {
                        impls.push(i);
                        Ok(Val::Unit)
                    }
                    _ => Err("`add_impl` on a declaration the macro did not generate".into()),
                }
            }
            // a pattern for the variant, binding each field to a fresh
            // variable, and the variables as expressions (`macro.value.decl`)
            ("Variant::bind", _) => {
                let Some(Val::Struct(fs)) = args.first() else {
                    return Err("binding what is not a variant".into());
                };
                let field = |f: &str| fs.iter().find(|(n, _)| n == f).map(|(_, v)| v.clone());
                let name = field("name")
                    .and_then(|v| self.text(&v))
                    .ok_or("a variant with no name")?;
                let of = field(OF)
                    .and_then(|v| self.text(&v))
                    .ok_or("a variant of no enum")?;
                let parts: Vec<String> = match field("fields").and_then(|v| match self.entry(&v) {
                    Some(Entry::Array(xs)) => Some(xs.clone()),
                    _ => None,
                }) {
                    Some(xs) => xs
                        .iter()
                        .map(|x| match x {
                            Val::Struct(gs) => gs
                                .iter()
                                .find(|(n, _)| n == "name")
                                .and_then(|(_, v)| self.text(v))
                                .unwrap_or_default(),
                            _ => String::new(),
                        })
                        .collect(),
                    _ => Vec::new(),
                };
                self.binds += 1;
                let b = self.binds;
                let vars: Vec<String> = (0..parts.len())
                    .map(|k| format!("b{k}{GENERATED}{b}"))
                    .collect();
                let positional = parts.iter().all(|p| p.chars().all(|c| c.is_ascii_digit()));
                let pat = if parts.is_empty() {
                    format!("{of}::{name}")
                } else if positional {
                    format!("{of}::{name}({})", vars.join(", "))
                } else {
                    let fs: Vec<String> = parts
                        .iter()
                        .zip(&vars)
                        .map(|(p, v)| format!("{p}: {v}"))
                        .collect();
                    format!("{of}::{name} {{ {} }}", fs.join(", "))
                };
                let pat = self.handle(Code::Named(pat));
                let mut exprs = Vec::new();
                for v in vars {
                    let ty = self.push(Entry::TypeOf(None));
                    let source = self.push(Entry::Name(v.clone()));
                    exprs.push(self.expr(Code::Named(v), ty, source));
                }
                let fields = self.push(Entry::Array(exprs));
                Ok(Val::Struct(vec![
                    ("pat".into(), pat),
                    ("fields".into(), fields),
                ]))
            }
            ("Sig::named", Some(Entry::Sig(_, rest, args_))) => {
                let (rest, args_) = (rest.clone(), args_.clone());
                let name = args
                    .get(1)
                    .and_then(|n| self.text(n))
                    .ok_or("a signature named by what is not text")?;
                Ok(self.push(Entry::Sig(name, rest, args_)))
            }
            ("Sig::args", Some(Entry::Sig(_, _, a))) => {
                let a = a.clone();
                Ok(self.handle(Code::Named(a)))
            }
            ("ConstArray::new", _) => Ok(self.push(Entry::Array(Vec::new()))),
            ("ConstArray::concat", Some(Entry::Array(xs))) => {
                let mut all = xs.clone();
                match args.get(1).and_then(|b| self.entry(b)) {
                    Some(Entry::Array(ys)) => all.extend(ys.iter().cloned()),
                    _ => return Err("concatenating what is not an array".into()),
                }
                Ok(self.push(Entry::Array(all)))
            }
            ("ConstArray::len", Some(Entry::Array(vs))) => Ok(Val::Int(Int::S(vs.len() as i128))),
            ("ConstArray::is_empty", Some(Entry::Array(vs))) => Ok(Val::Bool(vs.is_empty())),
            ("Attrs::has" | "Attrs::get", Some(Entry::Attrs(list))) => {
                let want = match types.first() {
                    Some(Ty::Named(n) | Ty::Apply(n, ..)) => last(n).to_string(),
                    _ => return Err(format!("{m}: the attribute's type is not a declared type")),
                };
                let found = list.iter().find(|(ty, _)| last(ty) == want);
                if m == "Attrs::has" {
                    return Ok(Val::Bool(found.is_some()));
                }
                let Some((_, value)) = found else {
                    return Err(format!("no attribute of type {want}"));
                };
                attr_value(value).ok_or_else(|| {
                    format!("the attribute `{value}` is not a literal this compiler reads yet")
                })
            }
            _ => Err(format!("{m} of a value that is not one")),
        }
    }
}

/// The value of an attribute as written: a struct with no fields, or with
/// fields given integer or `bool` literals.
fn attr_value(text: &str) -> Option<Val> {
    let (head, rest) = match text.find('{') {
        Some(i) => (&text[..i], Some(&text[i + 1..])),
        None => (text, None),
    };
    let _ = head;
    let mut fields = Vec::new();
    if let Some(rest) = rest {
        let inner = rest.trim_end().strip_suffix('}')?;
        for f in inner.split(',').map(str::trim).filter(|f| !f.is_empty()) {
            let (name, value) = f.split_once(':')?;
            let value = value.trim();
            let v = match value {
                "true" => Val::Bool(true),
                "false" => Val::Bool(false),
                _ => {
                    let digits: String = value
                        .chars()
                        .take_while(|c| c.is_ascii_digit() || *c == '-')
                        .collect();
                    Val::Int(Int::parse(&digits)?)
                }
            };
            fields.push((name.trim().to_string(), v));
        }
    }
    Some(Val::Struct(fields))
}

fn category_of_value(ty: &Ty) -> bool {
    category(ty).is_some()
}
