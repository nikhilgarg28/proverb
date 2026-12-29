//! The program's host entry (`fn.entry.roots`, RFC 0080 D7).
//!
//! The roots are `std::perm`'s sealed structs, and `std`'s trusted `start`
//! grants them once, to the entry. When `main` takes roots, the host calls
//! a function of its own instead, `$entry`: it calls `start`, passes `main`
//! each root it takes, by value (`fn.entry.roots`), and returns
//! what `main` returns. A user cannot write the name, so it never clashes
//! with a declaration, and `main` keeps its own name for diagnostics.
//!
//! `main` may also have a logical parameter `t: ThreadId` and the entry
//! `&Current<t>`, for the thread that the host calls it on
//! (`thread.current`). `$entry` makes that `Current`, which only std's own
//! module can, lends it to `main`, and ends it when `main` has returned.

use proverb_core::chapter13::{self as c, List, terms::mk};
use proverb_core::intern::FxMap;
use proverb_store::terms::Store;

/// The name of the host entry, when a program has one.
pub const HOST_ENTRY: &str = "$entry";

/// What the name of a test's host entry adds to the name of the function it
/// calls. A test that takes roots has an entry of its own.
pub const TEST_ENTRY: &str = "$host";

/// A function that no source declares.
pub type Entry = (String, c::FnSig, c::Stmt);

/// The host refused to make an entry, and will reject the program.
pub struct Refused;

/// Makes the entry that the host calls in place of a function of this name,
/// if it calls that function and not through its own name. The answer depends
/// on the function's signature alone.
pub type Host<'a> = dyn FnMut(&Functions<'_>, &str) -> Result<Option<Entry>, Refused> + 'a;

/// The entries in place of the functions of these names, each with the name
/// of its function.
pub(crate) fn entries<'a>(
    functions: &Functions<'_>,
    names: impl Iterator<Item = &'a str>,
    host: &mut Host<'_>,
) -> Result<Vec<(String, Entry)>, Refused> {
    let entry = |name: &str| Ok(host(functions, name)?.map(|entry| (name.to_owned(), entry)));
    names.map(entry).filter_map(Result::transpose).collect()
}

/// Add the entries that the host calls to a program, after its own functions.
/// Gives the name of each, by that of its function, unless the host refuses
/// one.
pub fn add(
    program: &mut c::Program,
    library: usize,
    host: &mut Host<'_>,
) -> Result<FxMap<String, String>, Refused> {
    let names = program.fns.names().skip(library).map(String::as_str);
    let all = entries(&Functions::of(program), names, host)?;
    let add = |(function, (name, sig, body)): (String, Entry)| {
        program.fns.push((name.clone(), sig));
        program.bodies.push((name.clone(), body));
        (function, name)
    };
    Ok(all.into_iter().map(add).collect())
}

/// The position of the function with this name.
type Position<'a> = dyn Fn(&str) -> Option<usize> + 'a;

/// The functions of a program, by name.
pub struct Functions<'a> {
    program: &'a c::Program,
    /// Where a session keeps each of the program's own.
    kept: Option<&'a Position<'a>>,
    all: std::cell::OnceCell<FxMap<&'a str, usize>>,
}

impl<'a> Functions<'a> {
    pub fn of(program: &'a c::Program) -> Self {
        Self {
            program,
            kept: None,
            all: Default::default(),
        }
    }

    pub(crate) fn kept(program: &'a c::Program, at: &'a Position<'a>) -> Self {
        Self {
            kept: Some(at),
            ..Self::of(program)
        }
    }

    pub fn signature(&self, name: &str) -> Option<&'a c::FnSig> {
        let fns = &self.program.fns;
        let row = match self.kept {
            Some(at) => match at(name) {
                Some(i) => fns.get(i),
                None => fns.named(name),
            },
            None => {
                let index = || fns.names().map(String::as_str).zip(0..).collect();
                fns.get(*self.all.get_or_init(index).get(name)?)
            }
        };
        row.map(|(_, sig)| sig)
    }
}

/// What std declares for the start of a program, by the names in Core.
#[derive(Clone, Debug)]
pub struct Start {
    /// The trusted function that grants the roots.
    grant: String,
    /// `ThreadId`, `Current` and the module that seals it.
    thread: Option<[String; 3]>,
}

impl Start {
    pub fn new(resolved: &proverb_resolve::Resolved, sigs: &proverb_types::Sigs) -> Option<Self> {
        use proverb_types::typed_out::{fn_path, item_path};
        let world = &resolved.world;
        let grant = sigs.fn_of_item.get(&world.lang_item("start")?)?;
        let thread = || {
            let (id, current) = (world.lang_item("thread_id")?, world.lang_item("current")?);
            let module = world.module(world.item(current).module).path.join("::");
            let path = |item| item_path(resolved, sigs, item);
            Some([path(id), path(current), module])
        };
        Some(Self {
            grant: fn_path(resolved, sigs, *grant),
            thread: thread(),
        })
    }

    /// What an entry can hand out, with its terms in the program's store.
    pub fn grants(&self, st: &mut Store) -> Grants<'_> {
        let thread = self.thread.as_ref().map(|[id, current, module]| {
            // Code can't tell one `ThreadId` from another, so any will do.
            let (make, number) = (mk::c(st, &format!("{id}.mk"), &[]), mk::nat(st, 0));
            Thread {
                id: mk::c(st, id, &[]),
                value: mk::app(st, make, number),
                current,
                module,
            }
        });
        Grants {
            start: &self.grant,
            thread,
        }
    }
}

/// What the host entry of a program can give to `main`.
pub struct Grants<'a> {
    start: &'a str,
    thread: Option<Thread<'a>>,
}

/// The thread that the host calls the entry on.
struct Thread<'a> {
    /// The type `ThreadId`, and its value for this thread.
    id: c::Tm,
    value: c::Tm,
    current: &'a str,
    module: &'a str,
}

/// How an entry's `needs` breaks `fn.entry.roots`: it may hold roots, by
/// value, each at most once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Roots {
    /// A root is borrowed.
    ByValue,
    /// A root is listed twice.
    Once,
}

impl Roots {
    /// The message for `entry`, such as "test `check`".
    pub fn message(self, entry: &str) -> String {
        match self {
            Roots::ByValue => format!("{entry} takes its roots by value"),
            Roots::Once => format!("{entry} may list each root once"),
        }
    }
}

/// The local of `$entry` that holds the roots, the thread's `Current`, and
/// what `main` returns.
const ROOTS: &str = "roots";
const CURRENT: &str = "current";
const OUT: &str = "out";

fn local(x: &str) -> c::Place {
    c::Place::Loc { x: x.into() }
}

/// The host entry for `main`, a Core name: `None` when `main` takes nothing,
/// or takes a parameter that the host can't give, which entry selection then
/// reports on `main` itself. With `any_result`, `main` can return any Copy
/// value, as a test's report bridge does; the checker rejects a result that
/// is not Copy.
pub fn host_entry(
    functions: &Functions<'_>,
    main: &str,
    grants: &Grants<'_>,
    any_result: bool,
) -> Result<Option<(c::FnSig, c::Stmt)>, Roots> {
    let main_sig = functions.signature(main);
    let Some(main_sig) = main_sig.filter(|sig| !sig.params.is_empty()) else {
        return Ok(None);
    };
    let Some(grant) = functions.signature(grants.start) else {
        return Ok(None);
    };
    let c::FnResult::Owned {
        ty: c::Ty::Tuple { elems: roots, .. },
    } = &grant.ret
    else {
        return Ok(None);
    };
    let mut taken = vec![false; roots.len()];
    let mut thread = None;
    let mut args = Vec::with_capacity(main_sig.params.len());
    for (_, (mode, ty)) in &main_sig.params {
        if let c::Ty::Named { name, .. } = ty
            && let Some(own) = grants.thread.as_ref().filter(|own| own.current == name)
        {
            if *mode != c::Mode::Shr || thread.replace(own).is_some() {
                return Ok(None);
            }
            args.push(c::Arg::Shr { p: local(CURRENT) });
            continue;
        }
        let Some(i) = roots.iter().position(|root| root == ty) else {
            return Ok(None);
        };
        if *mode != c::Mode::Val {
            return Err(Roots::ByValue);
        }
        if std::mem::replace(&mut taken[i], true) {
            return Err(Roots::Once);
        }
        args.push(c::Arg::Val {
            o: c::Operand::Move {
                p: c::Place::Field {
                    p: Box::new(local(ROOTS)),
                    f: i.to_string(),
                },
            },
        });
    }
    // Of the logical parameters, the host knows only the thread it runs on.
    let indices = match (&main_sig.generic[..], thread) {
        ([], None) => vec![],
        ([(_, c::LogicalTy::Ty { r#type })], Some(own)) if *r#type == own.id => vec![own.value],
        _ => return Ok(None),
    };
    let current = match thread {
        Some(own) => match own.current(functions.program) {
            Some(current) => Some((own, current)),
            None => return Ok(None),
        },
        None => None,
    };
    let roots = taken.contains(&true).then_some((grants.start, &roots[..]));
    Ok(granting(
        main_sig, main, args, indices, roots, current, any_result,
    ))
}

impl Thread<'_> {
    /// The type of this thread's `Current`, and the types of its fields,
    /// which hold nothing and are Copy.
    fn current(&self, program: &c::Program) -> Option<Fields> {
        let declared = |name: &str| program.structs.iter().find(|s| s.name == name);
        let fields = &declared(self.current)?.fields;
        let empty = |ty: &c::Ty| match ty {
            c::Ty::Named { name, .. } => {
                declared(name).is_some_and(|s| s.copy && s.fields.is_empty())
            }
            _ => false,
        };
        let ty = c::Ty::Named {
            name: self.current.into(),
            args: List::new(),
            indices: vec![self.value].into(),
            evidence: Default::default(),
        };
        (fields.iter().all(|(_, ty)| empty(ty))).then(|| (ty, fields.clone()))
    }
}

fn call(g: &str, indices: Vec<c::Tm>, args: Vec<c::Arg>) -> c::RVal {
    c::RVal::Call {
        f: c::Target {
            callee: c::Callee::Fn { g: g.into() },
            types: List::new(),
            indices: indices.into(),
            evidence: List::new(),
        },
        args,
        largs: vec![],
        binds: vec![],
        apart: vec![],
    }
}

/// `let x: ty = r; rest`
fn bind(x: &str, ty: c::Ty, r: c::RVal, rest: c::Stmt) -> c::Stmt {
    c::Stmt::Var {
        x: x.into(),
        ty,
        rest: Box::new(c::Stmt::Assign {
            p: local(x),
            r,
            rest: Box::new(rest),
        }),
    }
}

/// A struct type, and the name and type of each of its fields.
type Fields = (c::Ty, Vec<(String, c::Ty)>);

/// The host entry that gives `main` these arguments: the `roots` that this
/// function grants, and the `current` of the thread that it runs on.
fn granting(
    main_sig: &c::FnSig,
    main: &str,
    args: Vec<c::Arg>,
    indices: Vec<c::Tm>,
    roots: Option<(&str, &[c::Ty])>,
    current: Option<(&Thread<'_>, Fields)>,
    any_result: bool,
) -> Option<(c::FnSig, c::Stmt)> {
    // an executable's `main` returns the unit or a `u32`, both Copy;
    // entry selection reports any other result on `main` itself
    let c::FnResult::Owned { ty: out } = &main_sig.ret else {
        return None;
    };
    let unit_or_int = match out {
        c::Ty::Int { .. } => true,
        c::Ty::Tuple { elems, .. } => elems.is_empty(),
        _ => false,
    };
    if !any_result && !unit_or_int {
        return None;
    }
    let mut body = c::Stmt::Ret {
        o: c::Operand::Copy { p: local(OUT) },
        gives: vec![],
    };
    if current.is_some() {
        body = c::Stmt::Destruct {
            p: local(CURRENT),
            rest: Box::new(body),
        };
    }
    body = bind(OUT, out.clone(), call(main, indices, args), body);
    let module = current.as_ref().map(|(own, _)| own.module.to_owned());
    if let Some((_, (ty, fields))) = current {
        let made = |ty: &c::Ty, fields| c::RVal::Struct {
            ty: ty.clone(),
            fields,
            logical: vec![],
        };
        // No source name has a `$`.
        let part = |name: &str| format!("${name}");
        let parts = fields.iter().map(|(name, _)| {
            let p = local(&part(name));
            (name.clone(), c::Operand::Copy { p })
        });
        body = bind(CURRENT, ty.clone(), made(&ty, parts.collect()), body);
        for (name, ty) in fields.iter().rev() {
            body = bind(&part(name), ty.clone(), made(ty, vec![]), body);
        }
    }
    if let Some((start, roots)) = roots {
        // each root moved to `main` is a part of the granted tuple:
        // open it first (`core.check.unpack`)
        let open = c::Stmt::Unpack {
            p: local(ROOTS),
            rest: Box::new(body),
        };
        let granted = c::Ty::tuple(roots.to_vec());
        body = bind(ROOTS, granted, call(start, vec![], vec![]), open);
    }
    let entry = c::FnSig {
        type_params: vec![],
        generic: vec![],
        params: vec![],
        needs: vec![],
        ret: main_sig.ret.clone(),
        result: main_sig.result.clone(),
        gives: vec![],
        results: 0,
        c_abi: false,
        drop_def: false,
        erased: false,
        intrinsic: None,
        closed: vec![],
        module,
    };
    Some((entry, body))
}
