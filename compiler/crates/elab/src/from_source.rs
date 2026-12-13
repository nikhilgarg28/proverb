//! A checked source package taken to one chapter 13 program: the typed trees
//! of the package and of the standard library, then elaboration of the whole
//! program. The driver's chapter 13 path and `cargo xtask pipeline` both
//! start here.

use proverb_core::chapter13 as c;
use proverb_resolve::Resolved;
use proverb_store::terms::Store;
use proverb_typed as t;
use proverb_types::typed_out;

use crate::from_typed::{
    Env, FnOrigins, elaborate, elaborate_program_after, elaborate_program_with_origins,
};

/// Where a program stops before it is one chapter 13 program, and why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stop {
    /// `"typed trees"` or `"elaboration"`; in the standard library's
    /// check also `"the chapter 13 checker"`, or `"uses"`: it uses one
    /// that stops.
    pub stage: &'static str,
    pub why: String,
    /// A proof of a logic fn's `needs` the search does not find, where the
    /// call stands (file, node): a user error, not a form left for later.
    pub unproved: Option<(u32, proverb_typed::NodeId, String)>,
    /// Each use of a macro whose code ended without a result: user
    /// errors too (`macro.fn.code`).
    pub stopped: Vec<MacroStopped>,
    /// A compiler bug, not a form left for later (P0907).
    pub internal: bool,
}

/// A use of a macro whose code ended without a result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MacroStopped {
    /// the use: its file and node
    pub file: u32,
    pub node: proverb_typed::NodeId,
    /// the macro's path
    pub name: String,
    /// how its code ended, to follow "its code": `aborts`
    pub how: String,
}

/// The chapter 13 program of a resolved, type-checked package (checked with
/// local types), for a target whose pointers are `pointer_width` bits, with
/// where each function's statements come from in the source.
///
/// Every declaration of the package must have a typed tree and elaborate.
/// The standard library is checked as a package of its own, once, by
/// [`std_declarations`]: each of its declarations has a tree, elaborates
/// and passes the chapter 13 checker, or is listed by
/// [`std_coverage`](crate::std_coverage) with why. A build leaves the
/// listed ones out; a listed declaration's users are listed too. The
/// program's terms are in `st`, a store over the prelude's
/// ([`c::new_store`]).
pub fn chapter13_program(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    pointer_width: u32,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    let mut decls = vec![];
    for (_, tree) in typed_out::emit_all(resolved, checked) {
        match tree {
            Ok(d) => decls.push(d),
            Err(why) => {
                return Err(Stop {
                    stage: "typed trees",
                    why: why.what,
                    unproved: None,
                    stopped: Vec::new(),
                    internal: false,
                });
            }
        }
    }
    // The list is the standard library's check, made once by its test
    // (`std_declarations`); a build takes it as given and elaborates the
    // standard library only as part of the program.
    for (_, path, tree) in typed_out::emit_std_named(resolved, checked) {
        if crate::std_coverage::listed(&path).is_some() {
            continue;
        }
        match tree {
            Ok(d) => decls.push(d),
            Err(why) => {
                return Err(Stop {
                    stage: "typed trees",
                    why: format!("the standard library's `{path}`: {}", why.what),
                    unproved: None,
                    stopped: Vec::new(),
                    internal: false,
                });
            }
        }
    }
    let env = Env::of(st, pointer_width, &decls);
    elaborate_program_with_origins(st, &env, &decls).map_err(|e| Stop {
        stage: "elaboration",
        why: e.to_string(),
        unproved: e.unproved.as_ref().map(|u| (u.file, e.node, u.help())),
        stopped: Vec::new(),
        internal: e.internal,
    })
}

/// What runs the code of macros (`macro.fn.code`). Compiling a program
/// and running it is past elaboration, so the build supplies it.
pub trait MacroCode {
    /// Take the program to run: the macros' own code and what it calls,
    /// after the library, its terms in `st`. Called once, before the
    /// first `run`.
    /// `supplied` names the functions with no body that the compiler
    /// supplies (`macro.value.array`): each language item, and the path
    /// of its function in `program`.
    fn load(
        &mut self,
        st: &mut Store,
        program: c::Program,
        supplied: &[(String, String)],
    ) -> Result<(), Rejected>;
    /// Call a function of that program by name, and give its result. A
    /// call in it of a function with no body yields
    /// [`Value::Template`] of that function's name and its arguments.
    fn run(&mut self, function: &str, args: Vec<Value>) -> Result<Value, Failed>;
    /// The requirements the last `run` stated (`macro.require`): each
    /// `require` call it made, by the path of the function that stands for
    /// it, and the field of the subject it was given.
    fn required(&mut self) -> Vec<(String, u32)> {
        Vec::new()
    }
}

/// Why the macros' own code is not a program to run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rejected {
    pub why: String,
    /// the function and the statement in it the checker names, when it
    /// names one
    pub at: Option<(String, Vec<u32>)>,
    /// what is missing is a proof the code needs and no fact in scope
    /// gives: the user's to supply
    pub unproved: bool,
}

/// Why a run of a macro's code gave no value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Failed {
    /// The code ended without a result: how, to follow "its code"
    /// (`aborts`). The user's to fix.
    Stopped(String),
    /// The run is not built for this code.
    Cannot(String),
}

/// A value passed to a macro's code or yielded by it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    /// what a template yields: the name of the function that stands for
    /// it, and what its splices place
    Template(String, Vec<Value>),
    /// the code of this argument of the use, which the run cannot look
    /// into
    Argument(u32),
    /// this type argument of the use, which the run cannot look into
    TypeArgument(u32),
    /// the subject of a derive (`macro.value.decl`): a struct with this
    /// many fields, a `Struct<S>` whose `fields` the run reads
    Subject {
        fields: u32,
    },
    /// the type of the subject's field at this place, which the run
    /// cannot look into
    FieldType(u32),
    /// the subject's field at this place (`Field<S>`)
    Field(u32),
    /// an integer, extended to 128 bits as its type extends it
    Int(u128),
    Bool(bool),
    Char(u32),
}

/// No code of a macro is run: a use of a macro that has some stops.
pub struct NoMacroCode;

impl MacroCode for NoMacroCode {
    fn load(
        &mut self,
        _: &mut Store,
        _: c::Program,
        _: &[(String, String)],
    ) -> Result<(), Rejected> {
        Err(Rejected {
            why: "a macro that runs code of its own, where nothing can run it".into(),
            at: None,
            unproved: false,
        })
    }

    fn run(&mut self, _: &str, _: Vec<Value>) -> Result<Value, Failed> {
        Err(Failed::Cannot(
            "a macro that runs code of its own, where nothing can run it".into(),
        ))
    }
}

/// The declarations among `own` that `roots` reach by the paths they
/// name, and what those reach.
fn reached(roots: &[t::TypedDecl], own: &[t::TypedDecl]) -> Vec<t::TypedDecl> {
    // a type and its inherent `impl` share a path
    let mut by_path: std::collections::HashMap<&str, Vec<usize>> = Default::default();
    for (i, d) in own.iter().enumerate() {
        by_path.entry(d.path_of(d.path)).or_default().push(i);
    }
    let mut taken = vec![false; own.len()];
    let mut work: Vec<&str> = roots
        .iter()
        .flat_map(|d| d.paths.iter().map(String::as_str))
        .collect();
    while let Some(path) = work.pop() {
        for &i in by_path.get(path).into_iter().flatten() {
            if !std::mem::replace(&mut taken[i], true) {
                work.extend(own[i].paths.iter().map(String::as_str));
            }
        }
    }
    own.iter()
        .zip(taken)
        .filter(|(_, taken)| *taken)
        .map(|(d, _)| d.clone())
        .collect()
}

/// The type of an integer, as the run has its values.
fn signed(ty: &t::Ty) -> Option<bool> {
    use t::IntTy as I;
    match ty {
        t::Ty::Int(I::I8 | I::I16 | I::I32 | I::I64 | I::I128 | I::Isize) => Some(true),
        t::Ty::Int(_) => Some(false),
        _ => None,
    }
}

/// A constant argument as the run takes it: a literal of the parameter's
/// type.
fn constant(lit: &t::Lit, ty: &t::Ty) -> Result<Value, String> {
    match (lit, signed(ty)) {
        (t::Lit::Int(digits), Some(true)) => {
            digits.parse::<i128>().map(|v| Value::Int(v as u128)).ok()
        }
        (t::Lit::Int(digits), Some(false)) => digits.parse::<u128>().map(Value::Int).ok(),
        (t::Lit::Bool(b), _) => Some(Value::Bool(*b)),
        (t::Lit::Char(c), _) => Some(Value::Char(*c)),
        _ => None,
    }
    .ok_or_else(|| {
        "a constant argument of a macro that is not an integer, a `bool` or a `char`".to_string()
    })
}

/// A type a run of the macro `m` passed to a template: a type argument of
/// the use, or a type that a function which builds code wrote with its
/// own type parameters.
fn made_type(m: &t::Macro, v: Value) -> Result<t::Made, String> {
    match v {
        Value::TypeArgument(i) => Ok(t::Made::TypeArgument(i)),
        Value::Template(shape, parts) if shape.contains("::type#") => Ok(t::Made::Type {
            parts: parts
                .into_iter()
                .map(|p| made_type(m, p))
                .collect::<Result<_, _>>()?,
            shape,
        }),
        Value::FieldType(_) | Value::Field(_) => Err(format!(
            "the code of `{}` passes a field to a template of code, which is not built yet",
            m.path
        )),
        _ => Err(format!(
            "the code of `{}` passes code where a template takes a type",
            m.path
        )),
    }
}

/// What a run of the macro `m` yielded, as placement takes it. A value a
/// template places is the literal of the type the template has there.
fn made(macros: &typed_out::Macros, m: &t::Macro, v: Value) -> Result<t::Made, String> {
    match v {
        Value::Argument(i) => Ok(t::Made::Argument(i)),
        Value::TypeArgument(_) => Err(format!("the code of `{}` yields a type, not code", m.path)),
        Value::Template(name, _) if name.contains("::type#") => {
            Err(format!("the code of `{}` yields a type, not code", m.path))
        }
        // a filler that places nothing, and one that repeats its body
        // what `$for` placed so far and one more body: one sequence
        Value::Template(name, parts) if t::Macro::is_nothing(&name) || t::Macro::is_seq(&name) => {
            let mut seq = Vec::new();
            for p in parts {
                match made(macros, m, p)? {
                    t::Made::Seq(items) => seq.extend(items),
                    item => seq.push(item),
                }
            }
            Ok(t::Made::Seq(seq))
        }
        Value::Template(name, parts) => {
            // the macro's own template, or one of a function that builds
            // code which its code called
            let owner = match macros.get(t::Macro::owner_of(&name)) {
                _ if t::Macro::owner_of(&name) == m.path => Some(m),
                Some(Ok(h)) if h.helper => Some(h),
                _ => None,
            };
            let Some((template, params, fills)) = owner.and_then(|o| o.parts_of(&name)) else {
                return Err(format!(
                    "the code of `{}` yields a template of another macro",
                    m.path
                ));
            };
            let owner = owner.expect("found above");
            // a template, not a filler's body, is given the values that
            // stand for its owner's type parameters first
            let body = owner.bodies.iter().any(|b| b.path == name);
            let mut parts = parts;
            let given: Vec<Value> = if body {
                Vec::new()
            } else {
                let n = (owner.type_params as usize).min(parts.len());
                parts.drain(..n).collect()
            };
            let types = given
                .into_iter()
                .map(|v| made_type(m, v))
                .collect::<Result<Vec<_>, _>>()?;
            if params.len() + fills as usize != parts.len() {
                return Err("a template built with a different number of parts".into());
            }
            let parts = parts
                .into_iter()
                .enumerate()
                .map(|(i, part)| {
                    let signed = params.get(i).map(|p| signed(template.ty(p.ty)));
                    Ok(match (part, signed) {
                        (Value::Int(v), Some(Some(true))) => {
                            t::Made::Lit(t::Lit::Int((v as i128).to_string()))
                        }
                        (Value::Int(v), Some(Some(false))) => {
                            t::Made::Lit(t::Lit::Int(v.to_string()))
                        }
                        (Value::Int(_), _) => {
                            return Err("an integer placed where the template has none".to_string());
                        }
                        (Value::Bool(b), _) => t::Made::Lit(t::Lit::Bool(b)),
                        (Value::Char(c), _) => t::Made::Lit(t::Lit::Char(c)),
                        (code, _) => made(macros, m, code)?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            if body {
                return Ok(t::Made::Body { body: name, parts });
            }
            Ok(t::Made::Template {
                template: name,
                parts,
                types,
            })
        }
        Value::Int(_) | Value::Bool(_) | Value::Char(_) | Value::Subject { .. } => {
            Err(format!("the code of `{}` yields a value, not code", m.path))
        }
        Value::FieldType(_) => Err(format!("the code of `{}` yields a type, not code", m.path)),
        Value::Field(_) => Err(format!("the code of `{}` yields a field, not code", m.path)),
    }
}

/// Elaborate the macros' own code and what it reaches, after `library`,
/// and hand it to `code`, which checks and compiles it. A proof the code
/// lacks is the user's to give: where it is needed goes to `unproved`.
/// Whether a macro's code must be loaded: it yields what running it
/// makes. One the compiler supplies has no code to load: only a macro that
/// runs reaches it.
fn needs_run(m: &t::Macro) -> bool {
    m.fixed.is_none() && m.supplied.is_none()
}

fn load_macro_code(
    st: &mut Store,
    macros: &typed_out::Macros,
    before: &[t::TypedDecl],
    std_env: &Env,
    library: Option<&c::Program>,
    code: &mut dyn MacroCode,
    unproved: &mut Option<(u32, t::NodeId, String)>,
) -> Result<(), String> {
    let Some(library) = library else {
        return Err("a macro that runs code of its own, where nothing can run it".into());
    };
    if let Some(why) = macros
        .values()
        .filter_map(|m| m.as_ref().ok())
        .find_map(|m| m.unrunnable.clone())
    {
        return Err(format!("the code of a macro: {why}"));
    }
    let roots: Vec<t::TypedDecl> = macros
        .values()
        .filter_map(|m| m.as_ref().ok())
        .flat_map(|m| m.run.iter().cloned())
        .collect();
    let mut program: Vec<(u32, String, Result<t::TypedDecl, typed_out::Unsupported>)> = roots
        .iter()
        .cloned()
        .chain(reached(&roots, before))
        .map(|d| (d.file, String::new(), Ok(d)))
        .collect();
    // a macro used in that code is placed there if it is one template;
    // one that must itself be run is not ordered before the code yet
    // (`macro.fn.tier`)
    typed_out::place_macros(macros, &mut program, &mut |m, _| {
        Err(format!(
            "code of a macro that uses `{}`, a macro that runs code of its own",
            m.path
        ))
    });
    let program: Vec<t::TypedDecl> = program
        .into_iter()
        .map(|(_, _, d)| d.map_err(|why| why.what))
        .collect::<Result<_, _>>()?;
    let env = std_env.clone().with(st, &program);
    let (program, origins) = elaborate_program_after(st, &env, &program, library)
        .map_err(|e| format!("the code of a macro: {e}"))?;
    let supplied: Vec<(String, String)> = macros
        .values()
        .filter_map(|m| m.as_ref().ok())
        .filter_map(|m| Some((m.supplied.clone()?, m.path.clone())))
        .collect();
    code.load(st, program, &supplied).map_err(|rejected| {
        if rejected.unproved
            && let Some((name, path)) = &rejected.at
            && let Some(f) = origins.iter().find(|o| o.name == *name)
        {
            let node = f.origins.node_at(path).unwrap_or(f.decl);
            *unproved = Some((
                f.file,
                node,
                "Establish the fact with an `if` around it, or write its proof: \
                 a macro's own code is checked as any other."
                    .to_string(),
            ));
        }
        rejected.why
    })
}

/// The typed trees of the standard library's covered declarations
/// (`std_not_covered.txt` lists those left out).
fn std_trees(
    resolved: &Resolved,
    checked: &proverb_types::Checked,
) -> Result<Vec<proverb_typed::TypedDecl>, Stop> {
    let mut std = vec![];
    for (_, path, tree) in typed_out::emit_std_named(resolved, checked) {
        if crate::std_coverage::listed(&path).is_some() {
            continue;
        }
        std.push(tree.map_err(|why| Stop {
            stage: "typed trees",
            why: format!("the standard library's `{path}`: {}", why.what),
            unproved: None,
            stopped: Vec::new(),
            internal: false,
        })?);
    }
    Ok(std)
}

/// What elaboration knows of the standard library's covered declarations,
/// built once with the library ([`std_library`]): a build extends it
/// with its own declarations ([`Env::with`]) instead of building it again.
/// Its terms are in `st`, the store a build's program shares.
pub fn std_env(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    pointer_width: u32,
) -> Result<Env, String> {
    let std = std_trees(resolved, checked).map_err(|s| s.why)?;
    Ok(Env::of(st, pointer_width, &std))
}

/// The paths of the macros a package's `#[derive(..)]` lists use: their
/// code is loaded with the declaring closure, before the rest
/// (`macro.fn.tier`).
fn declaring_macros(
    resolved: &Resolved,
    checked: &proverb_types::Checked,
) -> std::collections::BTreeSet<String> {
    checked
        .declaring
        .iter()
        .flat_map(|d| &d.uses)
        .map(|u| typed_out::fn_path(resolved, &checked.sigs, u.r#macro))
        .collect()
}

/// Check the code of a package's declaring macros and what it reaches,
/// the declaring closure, hand it to `code`, and run each use
/// (`macro.fn.tier`, steps 2 and 3): `checked` is the closure's check
/// ([`proverb_types::check_declaring`]), with the rest of the package
/// still to check. What each use generates is the template its run
/// yields, for [`proverb_types::finish_declaring`] to enter. Nothing is
/// done for a package with no uses of declaring macros.
pub fn run_declaring(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    std_env: &Env,
    library: &c::Program,
    code: &mut dyn MacroCode,
) -> Result<Vec<proverb_types::Run>, Stop> {
    let used = declaring_macros(resolved, checked);
    let Some(declaring) = checked.declaring.as_ref().filter(|_| !used.is_empty()) else {
        return Ok(Vec::new());
    };
    let mut macros = typed_out::macros(resolved, checked);
    // the declaring macros, and the functions that build code or that the
    // compiler supplies, which their code may call; one whose body is not
    // checked yet is not reached from them
    macros.retain(|path, m| used.contains(path) || m.as_ref().is_ok_and(|m| m.helper));
    // the closure's declarations: the rest have no checked body yet
    let before: Vec<t::TypedDecl> = typed_out::emit_unplaced(resolved, checked)
        .into_iter()
        .filter_map(|(_, _, d)| d.ok())
        .collect();
    let stop = |why: String, unproved, stopped| Stop {
        stage: "typed trees",
        why,
        unproved,
        stopped,
        internal: false,
    };
    // the code is loaded only when a use must run it: a macro that is one
    // template yields it without running
    let runs = macros.values().any(|m| m.as_ref().is_ok_and(needs_run));
    if runs {
        let mut unproved = None;
        load_macro_code(
            st,
            &macros,
            &before,
            std_env,
            Some(library),
            code,
            &mut unproved,
        )
        .map_err(|why| stop(why, unproved, Vec::new()))?;
    }
    let mut out = Vec::new();
    let mut stopped = Vec::new();
    for (i, u) in declaring.uses.iter().enumerate() {
        let path = typed_out::fn_path(resolved, &checked.sigs, u.r#macro);
        let m = match macros.get(&path) {
            Some(Ok(m)) => m,
            Some(Err(why)) => return Err(stop(why.what.clone(), None, Vec::new())),
            None => continue,
        };
        let mut placed = Vec::new();
        let mut required = Vec::new();
        let yielded = match &m.fixed {
            Some(t::Made::Template { template, .. }) => template.clone(),
            Some(_) => {
                return Err(stop(
                    format!("`{path}` yields no template"),
                    None,
                    Vec::new(),
                ));
            }
            None => {
                if let Some(why) = &m.unrunnable {
                    return Err(stop(
                        format!("a use of `{path}`, a macro with {why}"),
                        None,
                        Vec::new(),
                    ));
                }
                // its type parameters, then the subject
                let mut args: Vec<Value> = (0..m.type_params).map(Value::TypeArgument).collect();
                let fields = checked
                    .sigs
                    .adts
                    .get(&u.subject)
                    .map_or(0, |a| a.fields.len() as u32);
                args.push(Value::Subject { fields });
                let result = code.run(&m.path, args);
                // the requirements the run stated: each `require` call by
                // the function whose body makes it (`macro.require`)
                for (function, field) in code.required() {
                    let Some((owner, call)) = t::Macro::require_of(&function) else {
                        continue;
                    };
                    let Some(owner) = (0..checked.sigs.fns.len() as u32)
                        .map(proverb_types::FnId)
                        .find(|&f| typed_out::fn_path(resolved, &checked.sigs, f) == owner)
                    else {
                        continue;
                    };
                    required.push(proverb_types::Required {
                        owner,
                        call: call as u32,
                        field,
                    });
                }
                match result {
                    Ok(Value::Template(name, parts)) => {
                        let identity = parts
                            .iter()
                            .take(m.type_params as usize)
                            .enumerate()
                            .all(|(k, p)| *p == Value::TypeArgument(k as u32));
                        // what each splice places: a field of the
                        // subject, or its type
                        let fields = parts
                            .iter()
                            .skip(m.type_params as usize)
                            .map(|p| match p {
                                Value::FieldType(k) => Some(proverb_types::Placed::FieldType(*k)),
                                Value::Field(k) => Some(proverb_types::Placed::Field(*k)),
                                _ => None,
                            })
                            .collect::<Option<Vec<_>>>();
                        if let Some(fields) = fields {
                            placed = fields;
                        }
                        if !identity
                            || parts.len() < m.type_params as usize
                            || placed.len() != parts.len() - m.type_params as usize
                        {
                            return Err(stop(
                                format!(
                                    "a use of `{path}` whose template is given other types or parts"
                                ),
                                None,
                                Vec::new(),
                            ));
                        }
                        name
                    }
                    Ok(_) => {
                        return Err(stop(
                            format!("the code of `{path}` yields no template"),
                            None,
                            Vec::new(),
                        ));
                    }
                    Err(Failed::Cannot(why)) => return Err(stop(why, None, Vec::new())),
                    Err(Failed::Stopped(how)) => {
                        stopped.push(MacroStopped {
                            file: u.file.0,
                            node: t::NodeId(u.node),
                            name: path.clone(),
                            how,
                        });
                        continue;
                    }
                }
            }
        };
        let template = yielded
            .strip_prefix(&format!("{path}::template#"))
            .and_then(|k| k.parse::<u32>().ok());
        let Some(template) = template else {
            return Err(stop(
                format!("the code of `{path}` yields a template of another macro"),
                None,
                Vec::new(),
            ));
        };
        out.push(proverb_types::Run {
            use_index: i as u32,
            template,
            parts: placed,
            requires: std::mem::take(&mut required),
        });
    }
    if !stopped.is_empty() {
        return Err(stop(
            "a use whose macro's code ends without a result".into(),
            None,
            stopped,
        ));
    }
    Ok(out)
}

/// The typed trees of a program's own declarations, each use of a macro
/// placed.
///
/// A macro that has code of its own is run by `code`, once for each list
/// of constant arguments its uses give: what it yields depends on nothing
/// else, since its code cannot look into an argument that is code. The
/// program run is the macros' own code and the declarations it reaches,
/// elaborated after `library` in the view `std_env` of the standard
/// library, the first time a use needs a run; a program whose macros are
/// each one template runs nothing.
fn own_trees(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    std_env: Option<&Env>,
    library: Option<&c::Program>,
    code: &mut dyn MacroCode,
) -> Result<Vec<t::TypedDecl>, Stop> {
    let mut macros = typed_out::macros(resolved, checked);
    // the code of declaring macros was loaded and run before the rest of
    // the package was checked ([`load_declaring`])
    let declaring = declaring_macros(resolved, checked);
    macros.retain(|path, _| !declaring.contains(path));
    let mut named = typed_out::emit_unplaced(resolved, checked);
    // the declarations the macros' code may reach, as they are before
    // placement; none where no macro has code to run
    let runs = macros.values().any(|m| m.as_ref().is_ok_and(needs_run));
    let before: Vec<t::TypedDecl> = if runs {
        named
            .iter()
            .filter_map(|(_, _, d)| d.as_ref().ok())
            .cloned()
            .collect()
    } else {
        vec![]
    };
    // Loading the macros' code checks it: it happens at the first use
    // that needs a run, or after placement if none does, so that the code
    // of a macro is checked whether or not it is used.
    let mut tried: Option<Result<(), String>> = None;
    // what the user is to fix, kept apart from what is not built: a proof
    // the macros' code lacks, and the runs that ended without a result
    let mut unproved: Option<(u32, t::NodeId, String)> = None;
    let mut stopped: Vec<(String, String, String)> = Vec::new();
    let mut load = |code: &mut dyn MacroCode,
                    unproved: &mut Option<(u32, t::NodeId, String)>|
     -> Result<(), String> {
        if let Some(done) = &tried {
            return done.clone();
        }
        let Some(std_env) = std_env else {
            return Err("a macro that runs code of its own, where nothing can run it".into());
        };
        let result = load_macro_code(st, &macros, &before, std_env, library, code, unproved);
        tried = Some(result.clone());
        result
    };
    let mut yielded: std::collections::HashMap<(String, Vec<t::Lit>), Result<t::Made, String>> =
        Default::default();
    let mut run = |m: &t::Macro, constants: &[t::Lit]| -> Result<t::Made, String> {
        let key = (m.path.clone(), constants.to_vec());
        if let Some(known) = yielded.get(&key) {
            return known.clone();
        }
        let mut one = || -> Result<t::Made, String> {
            if library.is_none() {
                return Err(format!(
                    "a use of `{}`, a macro that runs code of its own, where nothing can run it",
                    m.path
                ));
            }
            load(&mut *code, &mut unproved)?;
            if let Some(why) = &m.unrunnable {
                return Err(format!("a use of `{}`, a macro with {why}", m.path));
            }
            let Some(t::DeclKind::Fn(f)) = m.run.first().map(|d| &d.kind) else {
                return Err(format!("`{}` has no code to run", m.path));
            };
            let mut constants = constants.iter();
            // a value that stands for each type argument, then the others
            let types = m.type_params as usize;
            let mut args: Vec<Value> = (0..m.type_params).map(Value::TypeArgument).collect();
            for (i, (p, is_code)) in f.params.iter().skip(types).zip(&m.code).enumerate() {
                args.push(if *is_code {
                    Value::Argument(i as u32)
                } else {
                    let Some(lit) = constants.next() else {
                        return Err("a use with a different number of constant arguments".into());
                    };
                    constant(lit, m.run[0].ty(p.ty))?
                });
            }
            match code.run(&m.path, args) {
                Ok(value) => made(&macros, m, value),
                Err(Failed::Cannot(why)) => Err(why),
                Err(Failed::Stopped(how)) => {
                    let why = format!("a use of `{}`, whose code {how}", m.path);
                    stopped.push((why.clone(), m.path.clone(), how));
                    Err(why)
                }
            }
        };
        let result = one();
        yielded.insert(key, result.clone());
        result
    };
    let failed = typed_out::place_macros(&macros, &mut named, &mut run);
    // every use whose macro's code ended without a result, by its file
    let stopped_uses: Vec<MacroStopped> = failed
        .iter()
        .filter_map(|(file, why)| {
            let (_, name, how) = stopped.iter().find(|(what, _, _)| *what == why.what)?;
            Some(MacroStopped {
                file: *file,
                node: t::NodeId(why.node),
                name: name.clone(),
                how: how.clone(),
            })
        })
        .collect();
    let mut own = vec![];
    for (_, _, tree) in named {
        own.push(tree.map_err(|why| Stop {
            stage: "typed trees",
            stopped: stopped_uses.clone(),
            unproved: unproved.clone(),
            why: why.what,
            internal: false,
        })?);
    }
    // the code of macros no use ran is checked too
    if runs
        && library.is_some()
        && let Err(why) = load(&mut *code, &mut unproved)
    {
        return Err(Stop {
            stage: "typed trees",
            why,
            unproved,
            stopped: Vec::new(),
            internal: false,
        });
    }
    Ok(own)
}

fn elaboration_stop(e: crate::from_typed::Unsupported) -> Stop {
    Stop {
        stage: "elaboration",
        why: e.to_string(),
        unproved: e.unproved.as_ref().map(|u| (u.file, e.node, u.help())),
        stopped: Vec::new(),
        internal: e.internal,
    }
}

/// The standard library's covered declarations as one checked program,
/// after the prelude, every proof the checker found written in: what the
/// compiler is built with, so that no build checks it again
/// (`core.syntax.decls`). An error is a rejection that no one declaration
/// owns, as for [`std_declarations`].
pub fn std_library(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    pointer_width: u32,
) -> Result<c::Program, String> {
    let std = std_trees(resolved, checked).map_err(|s| s.why)?;
    let env = Env::of(st, pointer_width, &std);
    let (program, _) = elaborate_program_with_origins(st, &env, &std)
        .map_err(|e| format!("the standard library does not elaborate: {e}"))?;
    let program = program.after(c::prelude());
    let fills = c::check::check_program_with(st, &program, Some(&crate::from_typed::FactSearch))
        .map_err(|e| format!("the standard library does not check: {e}"))?;
    Ok(program.filled(st, &fills))
}

/// [`chapter13_program`] against `library`, the standard library as
/// [`std_library`] made it, and `std_env`, its view as [`std_env`] made
/// it: only the program's own declarations are elaborated, and they
/// follow the library. Check the result with
/// [`c::check::check_program_after`], naming the library's functions.
pub fn chapter13_program_after(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    std_env: &Env,
    library: &c::Program,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    chapter13_program_running(st, resolved, checked, std_env, library, &mut NoMacroCode)
}

/// [`chapter13_program_after`], with what runs the code of the program's
/// macros (`macro.fn.code`).
pub fn chapter13_program_running(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    std_env: &Env,
    library: &c::Program,
    code: &mut dyn MacroCode,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    let own = own_trees(st, resolved, checked, Some(std_env), Some(library), code)?;
    let env = std_env.clone().with(st, &own);
    elaborate_program_after(st, &env, &own, library).map_err(elaboration_stop)
}

/// Each declaration of the standard library by its kind and canonical
/// path (see [`typed_out::emit_std_named`]), with
/// its typed tree when it has one, elaborates in the environment of the
/// others that do and passes the chapter 13 checker with them, or the
/// stage it stops at and why. An error is a rejection of the covered
/// standard library that no one declaration owns.
pub fn std_declarations(
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    pointer_width: u32,
) -> Result<Vec<(String, Covered)>, String> {
    let named = typed_out::emit_std_named(resolved, checked);
    let supers = supertrait_impls(&named);
    let trees: Vec<_> = named
        .iter()
        .filter_map(|(_, _, t)| t.as_ref().ok())
        .cloned()
        .collect();
    let st = &mut c::new_store();
    let env = Env::of(st, pointer_width, &trees);
    let mut items = vec![];
    let mut out: Vec<_> = named
        .into_iter()
        .map(|(_, path, tree)| {
            let outcome = match tree {
                Err(why) => Err(("typed trees", why.what)),
                Ok(d) => match elaborate(st, &env, &d) {
                    Ok(e) => {
                        items.push(e);
                        Ok(d)
                    }
                    Err(e) => Err(("elaboration", e.to_string())),
                },
            };
            (path, outcome)
        })
        .collect();
    // A logic fn whose proofs the search does not find is not covered.
    for (name, why) in crate::from_typed::unfilled(st, &env, items) {
        if let Some((_, o)) = out.iter_mut().find(|(k, _)| *k == format!("fn {name}")) {
            *o = Err(("elaboration", why));
        }
    }
    uses_only_covered(&mut out, &supers);
    core_checks_covered(&mut out, &supers, pointer_width)?;
    Ok(out)
}

/// The covered declarations reach the chapter 13 checker as one program
/// with the prelude, filled by elaboration's search as a build fills it.
/// A declaration the checker rejects stops, with `"the chapter 13
/// checker"` as its stage, and so does every one that uses it; the rest
/// are checked again until the checker takes them all. A pass reports
/// every rejected body (`check_program_each`), so this runs about twice.
/// A rejection no declaration owns is the error.
fn core_checks_covered(
    decls: &mut [(String, Covered)],
    supers: &std::collections::BTreeMap<String, Vec<String>>,
    pointer_width: u32,
) -> Result<(), String> {
    loop {
        let trees: Vec<_> = decls
            .iter()
            .filter_map(|(_, o)| o.as_ref().ok())
            .cloned()
            .collect();
        let st = &mut c::new_store();
        let env = Env::of(st, pointer_width, &trees);
        let (program, origins) = elaborate_program_with_origins(st, &env, &trees)
            .map_err(|e| format!("the covered declarations do not elaborate together: {e}"))?;
        let joined = program.after(c::prelude());
        // Every rejected body in one pass; a rejection outside a body ends
        // the pass at that declaration.
        let rejected =
            match c::check::check_program_each(st, &joined, Some(&crate::from_typed::FactSearch)) {
                Ok((_, failed)) if failed.is_empty() => return Ok(()),
                Ok((_, failed)) => failed,
                Err(e) => vec![e],
            };
        for e in rejected {
            let by_origin = origins.iter().find(|o| o.name == e.decl).and_then(|o| {
                decls.iter().position(|(_, d)| {
                    d.as_ref()
                        .is_ok_and(|d| d.file == o.file && d.node == o.decl)
                })
            });
            let by_path = || {
                decls.iter().position(|(k, d)| {
                    d.is_ok()
                        && ["fn ", "type ", "trait ", "prop "]
                            .iter()
                            .any(|p| k.strip_prefix(p) == Some(e.decl.as_str()))
                })
            };
            let Some(i) = by_origin.or_else(by_path) else {
                return Err(format!("the chapter 13 checker rejects them: {e}"));
            };
            decls[i].1 = Err(("the chapter 13 checker", e.detail.clone()));
        }
        uses_only_covered(decls, supers);
    }
}

/// For each implementation, by its key, the implementations of its trait's
/// supertraits for the same type that the standard library declares, by
/// theirs: Core checks an implementation only with them
/// (`core.check.trait`). Types are told apart by their head: the
/// declaration a struct or enum type names, or the type itself.
fn supertrait_impls<E>(
    named: &[(u32, String, Result<proverb_typed::TypedDecl, E>)],
) -> std::collections::BTreeMap<String, Vec<String>> {
    use proverb_typed as t;
    let mut traits: std::collections::BTreeMap<String, Vec<String>> = Default::default();
    let mut impls: Vec<(String, String, String)> = vec![];
    for (_, key, tree) in named {
        let Ok(d) = tree else { continue };
        match &d.kind {
            t::DeclKind::Trait(tr) => {
                traits.insert(
                    d.path_of(d.path).to_string(),
                    tr.supertraits
                        .iter()
                        .map(|s| d.path_of(s.r#trait).to_string())
                        .collect(),
                );
            }
            t::DeclKind::Impl(i) => {
                let Some(tr) = &i.r#trait else { continue };
                let head = match d.ty(i.self_ty) {
                    t::Ty::Adt { path, .. } => d.path_of(*path).to_string(),
                    other => format!("{other:?}"),
                };
                impls.push((key.clone(), d.path_of(tr.r#trait).to_string(), head));
            }
            _ => {}
        }
    }
    impls
        .iter()
        .map(|(key, tr, head)| {
            let needed = traits.get(tr).map_or(&[][..], |v| &v[..]);
            let by = impls
                .iter()
                .filter(|(_, s, h)| h == head && needed.contains(s))
                .map(|(k, _, _)| k.clone())
                .collect();
            (key.clone(), by)
        })
        .collect()
}

/// A declaration's typed tree, or why it is not covered.
pub type Covered = Result<proverb_typed::TypedDecl, (&'static str, String)>;

/// The standard library reaches the core as one program, so a declaration
/// is covered only when everything it uses is: an implementation whose
/// member stops, or a function that calls one that stops, stops too, with
/// the first such use as why. Uses are the paths a typed tree names.
/// Functions, types and traits are what a use can name; an inherent
/// implementation is not a declaration of the core, and shares its type's
/// path.
fn uses_only_covered(
    decls: &mut [(String, Covered)],
    supers: &std::collections::BTreeMap<String, Vec<String>>,
) {
    // What a key's declaration is named by where it is used: a trait
    // implementation (`impl#n`) by the calls its members answer; an
    // inherent one is keyed by its type, which other uses name, so not
    // that.
    let target = |key: &str| {
        ["fn ", "type ", "trait ", "prop "]
            .iter()
            .find_map(|k| key.strip_prefix(k))
            .or_else(|| {
                key.strip_prefix("impl ").filter(|p| {
                    p.rsplit("::")
                        .next()
                        .is_some_and(|l| l.starts_with("impl#"))
                })
            })
            .map(str::to_string)
    };
    let mut stopped: std::collections::BTreeSet<String> = decls
        .iter()
        .filter(|(_, o)| o.is_err())
        .filter_map(|(k, _)| target(k))
        .collect();
    let mut stopped_impls: std::collections::BTreeSet<String> = decls
        .iter()
        .filter(|(k, o)| o.is_err() && k.starts_with("impl "))
        .map(|(k, _)| k.clone())
        .collect();
    loop {
        let mut changed = false;
        for (key, outcome) in decls.iter_mut() {
            let Ok(d) = outcome else { continue };
            let own = d.paths.get(d.path.0 as usize).cloned();
            let used = d
                .paths
                .iter()
                // `ModelOf<T>` names the built-in `Model` trait, whose
                // projection elaboration reads itself (`core.check.trait`)
                .filter(|p| p.as_str() != crate::from_typed::MODEL)
                .find(|p| Some(*p) != own.as_ref() && stopped.contains(*p))
                .cloned();
            let needed = supers
                .get(key.as_str())
                .and_then(|by| by.iter().find(|k| stopped_impls.contains(*k)));
            let why = match (used, needed) {
                (Some(used), _) => format!("it uses `{used}`, which is not covered"),
                (None, Some(k)) => format!(
                    "it needs `{}`, its type's implementation of a supertrait, which is not covered",
                    k.trim_start_matches("impl ")
                ),
                (None, None) => continue,
            };
            *outcome = Err(("uses", why));
            if let Some(t) = target(key) {
                stopped.insert(t);
            }
            if key.starts_with("impl ") {
                stopped_impls.insert(key.clone());
            }
            changed = true;
        }
        if !changed {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A library's view extended with a program's declarations is the view
    /// of both together.
    #[test]
    fn the_library_view_extended_is_the_whole_view() {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../testkit/tests/source-runs/");
        for name in [
            "size-int-impls.prvb",
            "where-bound-call.prvb",
            "where-bounds.prvb",
            "member-models.prvb",
        ] {
            let text = std::fs::read_to_string(format!("{dir}{name}")).expect("the program reads");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let st = &mut c::new_store();
            let own = own_trees(st, &resolved, &checked, None, None, &mut NoMacroCode)
                .expect("typed trees");
            let std = std_trees(&resolved, &checked).expect("typed trees");
            let all: Vec<_> = std.iter().chain(&own).cloned().collect();
            let extended = Env::of(st, 64, &std).with(st, &own);
            assert!(
                extended == Env::of(st, 64, &all),
                "{name}: the extended view differs"
            );
        }
    }
}
