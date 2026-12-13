//! Erasure of chapter 13 Core to the runtime IR (`core.dyn.erasure`).
//!
//! What runs is the program with its logic taken out: logical terms and
//! types, `let`, `take`, `put`, `unpack`, `destruct`, `pack`, `select` and
//! `release`, the proofs in places, the logical parameters and arguments of
//! calls, joins and loops, and every call of an erased function (RFC 0023)
//! have no run-time effect. The rest maps to the IR form by form:
//!
//! | Core | IR |
//! |---|---|
//! | `var x: T` | a local of `T`'s runtime type |
//! | `p := r` | `Assign`; a call of an erased function gives its result type's one value |
//! | `case o of` on `bool` / an enum | `If` / `Case` binding the runtime payload |
//! | `case M p of` | `If` on the place / `CasePlace`; arms read `p@V` |
//! | `join J = s1 in s2` | `Block[Loop(J, s2), s1]`; `jump J` is `Break(J)` |
//! | `loop L { s1 }; s2` | `Block[Loop(L, s1), s2]` |
//! | `hold x = M p` | `x` names the place `p`, its indices evaluated at the hold |
//! | `hold x = f(..)` | a call returning one pointer per yielded place |
//! | `return places (p..)` | return their addresses |
//! | `enter v := f(&x)` | a call |
//! | `end x` | `End` |
//!
//! A parameter or hold of tuple type taken by `&` or `&mut` is one pointer
//! per runtime component (`core.place-tuple.runtime`, RFC 0024).
//!
//! Generic functions are specialized: every function with no type
//! parameters is a root, and each call, function address or trait member
//! call at closed type arguments asks for an instance. Instances are
//! lowered one per work item, in rounds, and linked in the order they were
//! first asked for, so the output does not depend on the thread count.

mod body;
mod link;
mod ty;

use proverb_core::chapter13 as c;
use proverb_core::intern::FxMap;

use crate::{Error, ErrorKind, Program, Result};

pub(crate) fn unsupported(what: &str) -> Error {
    Error {
        kind: ErrorKind::Unsupported,
        function: None,
        message: format!("the compiler does not support {what} yet"),
        path: vec![],
    }
}

/// A chapter 13 program the chapter 13 checker accepted. The constructor is
/// the checking boundary: erasure reads only checked programs.
pub struct Checked13<'p> {
    st: &'p proverb_store::terms::Store,
    program: &'p c::Program,
}

impl<'p> Checked13<'p> {
    pub fn new(st: &'p mut proverb_store::terms::Store, program: &'p c::Program) -> Result<Self> {
        c::check::check_program(st, program).map_err(|e| Error {
            kind: ErrorKind::Rejected,
            function: (!e.decl.is_empty()).then(|| e.decl.clone()),
            message: e.to_string(),
            path: e.path.clone(),
        })?;
        Ok(Checked13 { st, program })
    }

    /// Check a program whose holes elaboration's `search` fills, in one
    /// pass, and write what each resolved to in (`elab.hole`): the program
    /// left is the one that pass checked.
    pub fn filling(
        st: &'p mut proverb_store::terms::Store,
        program: &'p mut c::Program,
        search: &dyn c::check::Search,
    ) -> std::result::Result<Self, c::error::CoreError> {
        let fills = c::check::check_program_with(st, program, Some(search))?;
        *program = std::mem::take(program).filled(st, &fills);
        Ok(Checked13 { st, program })
    }

    /// [`Checked13::filling`] on a program after a library checked
    /// already: the bodies in the validated library prefix are not
    /// checked again (`core.syntax.decls`), and the library's logical
    /// declarations come from its admitted environment when given.
    pub fn filling_after(
        st: &'p mut proverb_store::terms::Store,
        program: &'p mut c::Program,
        search: &dyn c::check::Search,
        library: Option<&c::kernel::LibraryKernel>,
    ) -> std::result::Result<Self, c::error::CoreError> {
        let fills = match library {
            Some(l) => c::check::check_program_over(st, program, Some(search), l)?,
            None => c::check::check_program_with(st, program, Some(search))?,
        };
        *program = std::mem::take(program).filled(st, &fills);
        Ok(Checked13 { st, program })
    }

    pub fn program(&self) -> &'p c::Program {
        self.program
    }

    /// The store the program's terms are in.
    pub fn store(&self) -> &'p proverb_store::terms::Store {
        self.st
    }
}

/// The declarations of a program, by name: the frozen input every work item
/// reads.
pub(crate) struct Cx<'p> {
    pub(crate) p: &'p c::Program,
    /// The store of the program's terms, read only: erasure makes no term
    /// (indices are erased), and only prints types that mention one.
    pub(crate) st: &'p proverb_store::terms::Store,
    pub(crate) structs: FxMap<&'p str, &'p c::StructDecl>,
    pub(crate) enums: FxMap<&'p str, &'p c::EnumDecl>,
    /// The runtime functions: those of `fns` not marked erased.
    pub(crate) fns: FxMap<&'p str, &'p c::FnSig>,
    pub(crate) bodies: FxMap<&'p str, &'p c::Stmt>,
    /// The runtime statics, in declaration order: an IR static's index is
    /// its position here.
    pub(crate) statics: Vec<RuntimeStatic<'p>>,
    pub(crate) static_ids: FxMap<&'p str, usize>,
    /// The generic functions compiled once per argument whatever the
    /// policy: a shared body could not make a member table one of their
    /// calls needs ([`body::forced_specialize`]).
    pub(crate) forced: std::collections::HashSet<String>,
    /// The target the program is erased for: its pointer width sizes
    /// pointers, `usize` and every size and offset.
    pub(crate) target: proverb_target::Target,
}

/// A static that has a runtime value, and the type of its storage.
pub(crate) struct RuntimeStatic<'p> {
    pub(crate) decl: &'p c::StaticDecl,
    /// For a `str`, the bytes of its text: `[u8; n]`.
    pub(crate) storage: ty::RTy,
}

impl<'p> Cx<'p> {
    /// `usize` of the target: the type of sizes, offsets and indexes.
    pub(crate) fn usize_rty(&self) -> ty::RTy {
        ty::RTy::Size {
            bits: self.target.pointer_width.bits(),
            signed: false,
        }
    }

    /// The `usize` constant `n` (a `u32` one on a 32-bit target, as every
    /// `u32` constant is).
    pub(crate) fn usize_const(&self, n: u64) -> crate::Operand {
        match self.target.pointer_width.bits() {
            32 => crate::Operand::U32(u32::try_from(n).expect("a size within the target's usize")),
            bits => crate::Operand::Integer {
                bits,
                signed: false,
                value: crate::IntegerValue::Unsigned(u128::from(n)),
            },
        }
    }

    fn new(
        st: &'p proverb_store::terms::Store,
        p: &'p c::Program,
        target: proverb_target::Target,
    ) -> Result<Cx<'p>> {
        let mut cx = Cx {
            p,
            st,
            target,
            structs: p.structs.iter().map(|d| (d.name.as_str(), d)).collect(),
            enums: p.enums.iter().map(|d| (d.name.as_str(), d)).collect(),
            fns: p
                .fns
                .iter()
                .filter(|(_, s)| !s.erased)
                .map(|(n, s)| (n.as_str(), s))
                .collect(),
            bodies: p.bodies.iter().map(|(n, b)| (n.as_str(), b)).collect(),
            statics: vec![],
            static_ids: FxMap::default(),
            forced: Default::default(),
        };
        for decl in &p.statics {
            let storage = match &decl.init {
                c::Const::Str { value } => ty::RTy::Array(
                    Box::new(ty::RTy::Int {
                        bits: 8,
                        signed: false,
                    }),
                    value.len() as u64,
                ),
                _ => cx.rty(&decl.ty)?,
            };
            if storage.is_runtime() {
                cx.static_ids.insert(decl.name.as_str(), cx.statics.len());
                cx.statics.push(RuntimeStatic { decl, storage });
            }
        }
        cx.forced = body::forced_specialize(&cx);
        Ok(cx)
    }
}

impl<'p> Cx<'p> {
    /// A runtime function's signature: declared, or the built-in tuple
    /// scope's ([`tuple_scope_fn`], `Kernel.Program.fnSig`).
    pub(crate) fn sig(&self, g: &str) -> Option<std::borrow::Cow<'p, c::FnSig>> {
        match self.fns.get(g) {
            Some(s) => Some(std::borrow::Cow::Borrowed(*s)),
            None => tuple_scope_fn(self.p, g).map(|(s, _)| std::borrow::Cow::Owned(s)),
        }
    }

    /// A function's body: declared, or the built-in tuple scope's
    /// (`Kernel.Program.bodyOf`).
    pub(crate) fn body(&self, g: &str) -> Option<std::borrow::Cow<'p, c::Stmt>> {
        match self.bodies.get(g) {
            Some(b) => Some(std::borrow::Cow::Borrowed(*b)),
            None => tuple_scope_fn(self.p, g).map(|(_, b)| std::borrow::Cow::Owned(b)),
        }
    }
}

/// The name of the function that runs the member `m` (`enter` or `exit`)
/// of the built-in implementation of `Scope` for tuples of `n` scopes
/// (`gen.scope.tuple`, `Kernel.tupleScopeName`).
pub(crate) fn tuple_scope_name(n: usize, m: &str) -> String {
    format!("scope.tuple.{n}.{m}")
}

/// The function [`tuple_scope_name`] names, generic over the `n` component
/// types, each bounded by `Scope`: its signature is the trait's member at
/// the tuple, and its body calls the member of each component on its
/// component place, `enter` in order and `exit` in reverse
/// (`core.check.enter.tuple`, `Kernel.Program.tupleScopeFn`). The checker
/// checks the tuple's `enter` and `exit` where they are called, so only
/// erasure reads it, which ignores every index: the components' types are
/// written without theirs.
pub(crate) fn tuple_scope_fn(p: &c::Program, g: &str) -> Option<(c::FnSig, c::Stmt)> {
    use c::{Arg, Callee, Operand, Place, RVal, Stmt, Target, Ty};
    let i = p.scope_trait.as_deref()?;
    let ["scope", "tuple", n, m] = g.split('.').collect::<Vec<_>>()[..] else {
        return None;
    };
    let n: usize = n.parse().ok()?;
    if n < 2 || (m != "enter" && m != "exit") {
        return None;
    }
    let t = p.traits.iter().find(|t| t.name == i)?;
    let msig = c::kernel::lookup(&t.members, m)?;
    let names: Vec<String> = (0..n).map(|j| format!("A{j}")).collect();
    let tuple = Ty::Tuple {
        elems: names
            .iter()
            .map(|a| Ty::Param { name: a.clone() })
            .collect(),
    };
    let enter = m == "enter";
    // the component of `Inside` at each part, its index erased
    let part_ty = |j: usize| {
        if enter {
            Ty::Assoc {
                r#trait: i.to_string(),
                name: "Inside".to_string(),
                args: vec![Ty::Param {
                    name: names[j].clone(),
                }],
                indices: vec![],
            }
        } else {
            Ty::Tuple { elems: vec![] }
        }
    };
    let me = [("Self".to_string(), tuple)];
    let mut sig = msig.clone();
    sig.type_params = names
        .iter()
        .map(|a| c::TyParam {
            name: a.clone(),
            bounds: vec![c::Bound::new(i)],
            maybe_linear: false,
            copy: false,
        })
        .collect();
    sig.params = sig
        .params
        .iter()
        .map(|(x, (md, u))| (x.clone(), (*md, u.subst_types(&me))))
        .collect();
    let r = Ty::Tuple {
        elems: (0..n).map(part_ty).collect(),
    };
    sig.ret = c::FnResult::Owned {
        ty: if enter {
            r.clone()
        } else {
            Ty::Tuple { elems: vec![] }
        },
    };
    let this = sig.params.first()?.0.clone();
    let out = |j: usize| format!("part{j}");
    let done = if enter {
        Stmt::Var {
            x: "result".to_string(),
            ty: r,
            rest: Box::new(Stmt::Assign {
                p: Place::Loc {
                    x: "result".to_string(),
                },
                r: RVal::Tuple {
                    elems: (0..n)
                        .map(|j| Operand::Move {
                            p: Place::Loc { x: out(j) },
                        })
                        .collect(),
                },
                rest: Box::new(Stmt::Ret {
                    o: Operand::Move {
                        p: Place::Loc {
                            x: "result".to_string(),
                        },
                    },
                    gives: vec![],
                }),
            }),
        }
    } else {
        Stmt::Ret {
            o: Operand::Const { c: c::Const::Unit },
            gives: vec![],
        }
    };
    let order: Vec<usize> = if enter {
        (0..n).collect()
    } else {
        (0..n).rev().collect()
    };
    let body = order.into_iter().rev().fold(done, |rest, j| Stmt::Var {
        x: out(j),
        ty: part_ty(j),
        rest: Box::new(Stmt::Assign {
            p: Place::Loc { x: out(j) },
            r: RVal::Call {
                f: Target {
                    callee: Callee::Member {
                        r#trait: i.to_string(),
                        args: vec![Ty::Param {
                            name: names[j].clone(),
                        }],
                        m: m.to_string(),
                        indices: vec![],
                    },
                    types: vec![],
                    indices: vec![],
                },
                args: vec![Arg::Shr {
                    p: Place::Field {
                        p: Box::new(Place::Loc { x: this.clone() }),
                        f: j.to_string(),
                    },
                }],
                largs: vec![],
                binds: vec![],
                apart: vec![],
            },
            rest: Box::new(rest),
        }),
    });
    Some((sig, body))
}

/// A runtime function at closed type arguments.
#[derive(Debug, Clone)]
pub(crate) struct Instance {
    pub(crate) name: String,
    pub(crate) types: Vec<c::Ty>,
    /// The identity of the instance: its name and the runtime types of its
    /// arguments.
    pub(crate) key: (String, Vec<ty::RTy>),
    pub(crate) kind: Kind,
}

/// What an instance is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Kind {
    /// A function at its type arguments: the generic body specialized, or
    /// an adapter to the shared body, as the policy says.
    Instance,
    /// The shared body of a generic function (`name`, no types).
    Shared,
    /// The entry of the member table of `trait` at the concrete type
    /// `types[0]` for its `member`th runtime member: the member's
    /// implementation, called through the shared ABI.
    Thunk { r#trait: String, member: usize },
    /// The drop glue of the concrete type `types[0]`: a function of one
    /// `&mut` parameter that ends the value it points to
    /// (`core.ctx.drop`).
    Glue,
    /// The drop entry of the type record of the concrete type `types[0]`,
    /// `fn(record: *u8, value: *u8)`: its drop glue on the value; with no
    /// types, the entry of every type with no cleanup, which does nothing.
    RecordDrop,
    /// The shared glue of the constructor of the struct, enum or tuple type
    /// `types[0]`, its arguments type parameters: the drop entry of the
    /// records a shared body makes for its dynamic types
    /// (`body::shared::lower_shared_glue`).
    SharedGlue,
}

/// A static the lowered function refers to by the key the linker makes it
/// from: a trait's member table, or a type record, at a concrete type.
///
/// A member table is of a trait at its arguments (`Join<u32>` at `u32`): the
/// implementation its entries run is the one at the receiver and those
/// arguments (`core.check.trait`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Table {
    Members(c::Bound),
    Record,
}

/// The name of the drop entry of the records of types with no cleanup.
pub(crate) const RECORD_DROP_NONE: &str = "$drop.none";

/// The prefix of the name of a constructor's shared glue.
pub(crate) const SHARED_GLUE: &str = "$drop.shared";

/// The name of the drop entry of a concrete type's record.
pub(crate) const RECORD_DROP: &str = "$drop.record";

/// The name of every drop glue instance; `$` keeps it apart from source
/// names, and its type argument tells the instances apart.
pub(crate) const GLUE: &str = "$drop";

pub(crate) fn trait_decl<'p>(cx: &Cx<'p>, r#trait: &str) -> Result<&'p c::TraitDecl> {
    cx.p.traits
        .iter()
        .find(|d| d.name == r#trait)
        .ok_or_else(|| unsupported("a trait the program does not declare"))
}

/// The traits whose member tables a shared body takes for the type
/// parameter `p`: each bound and, transitively, its supertraits, first
/// occurrence first (`Kernel.Program.boundClosure`).
pub(crate) fn bound_tables(cx: &Cx<'_>, p: &c::TyParam) -> Vec<String> {
    bound_refs(cx, p).into_iter().map(|b| b.r#trait).collect()
}

/// The bounds whose member tables a shared body takes for the type
/// parameter `p`, as [`bound_tables`] lists them, each with its trait's
/// arguments over the declaration's type parameters, once per trait
/// (`Kernel.Program.broughtAt`).
pub(crate) fn bound_refs(cx: &Cx<'_>, p: &c::TyParam) -> Vec<c::Bound> {
    let impls = c::kernel::Impls {
        program: cx.p,
        scope: &[],
    };
    let me = c::Ty::Param {
        name: p.name.clone(),
    };
    let mut out: Vec<c::Bound> = vec![];
    for b in &p.bounds {
        for j in impls.closure_types(&me, b) {
            if !out.iter().any(|o| o.r#trait == j.r#trait) {
                out.push(j);
            }
        }
    }
    out
}

/// The bound `b` with the type parameters of `s` replaced in its arguments,
/// each normalized as [`Cx::close`] does.
pub(crate) fn bound_at(cx: &Cx<'_>, b: &c::Bound, s: &ty::Subst) -> c::Bound {
    c::Bound {
        r#trait: b.r#trait.clone(),
        args: b.args.iter().map(|t| cx.close(t, s)).collect(),
        indices: b.indices.clone(),
        bindings: b
            .bindings
            .iter()
            .map(|(n, t)| (n.clone(), cx.close(t, s)))
            .collect(),
    }
}

/// The runtime members of a trait, in declaration order: the first entries
/// of its member table. A size and an alignment per associated type follow
/// them.
pub(crate) fn runtime_members<'p>(
    cx: &Cx<'p>,
    r#trait: &str,
) -> Result<Vec<&'p (String, c::FnSig)>> {
    let decl = trait_decl(cx, r#trait)?;
    Ok(decl.members.iter().filter(|(_, s)| !s.erased).collect())
}

/// How one instance of a generic function is compiled
/// (issues/witness-table-dictionaries.md, plan step 9). Both give a function
/// of the instance's name and concrete signature, so callers, function
/// addresses and the backends never see which was chosen.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Compile {
    /// The generic body with the type arguments substituted.
    Specialized,
    /// An adapter that passes witnesses to the one shared body.
    Shared,
}

/// Which instances of generic functions are specialized and which go
/// through their function's shared body (issues/witness-table-dictionaries.md,
/// P1). The choice is made per generic function from the program alone, so
/// it is the same on every thread and for every thread count.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Specialization {
    /// Every instance is specialized.
    AlwaysSpecialize,
    /// Every instance goes through the shared body.
    AlwaysShare,
    /// An instance is specialized when its generic function's body has at
    /// most this many statements ([`statement_count`]), and goes through
    /// the shared body otherwise.
    Threshold(usize),
}

impl Specialization {
    /// How an instance of the generic function `name` is compiled.
    /// A function in [`Cx::forced`] is compiled once per argument whatever
    /// the policy.
    pub(crate) fn compile(self, cx: &Cx<'_>, name: &str) -> Compile {
        if cx.forced.contains(name) {
            return Compile::Specialized;
        }
        match self {
            Specialization::AlwaysSpecialize => Compile::Specialized,
            Specialization::AlwaysShare => Compile::Shared,
            Specialization::Threshold(n) => match cx.body(name) {
                Some(body) if statement_count(&body) > n => Compile::Shared,
                _ => Compile::Specialized,
            },
        }
    }
}

/// The number of statements in a body: every statement form counts one,
/// with the statements nested in it.
pub fn statement_count(s: &c::Stmt) -> usize {
    use c::Stmt as S;
    1 + match s {
        S::Var { rest, .. }
        | S::Assign { rest, .. }
        | S::LetE { rest, .. }
        | S::Take { rest, .. }
        | S::Put { rest, .. }
        | S::Unpack { rest, .. }
        | S::Destruct { rest, .. }
        | S::Pack { rest, .. }
        | S::Select { rest, .. }
        | S::SelectVal { rest, .. }
        | S::EndE { rest, .. }
        | S::Clear { rest, .. }
        | S::Hold { rest, .. }
        | S::HoldCall { rest, .. }
        | S::Release { rest, .. }
        | S::Enter { rest, .. }
        | S::OpenAny { body: rest, .. }
        | S::AnyHold { rest, .. } => statement_count(rest),
        S::Case { arms, .. } => arms.iter().map(|(_, (_, b))| statement_count(b)).sum(),
        S::CasePlace { arms, .. } => arms.iter().map(|(_, b)| statement_count(b)).sum(),
        S::Join { body, rest, .. } | S::Loop { body, rest, .. } => {
            statement_count(body) + statement_count(rest)
        }
        S::Jump { .. }
        | S::Continue { .. }
        | S::Break { .. }
        | S::Ret { .. }
        | S::RetPlaces { .. }
        | S::Abort { .. }
        | S::Absurd { .. } => 0,
    }
}

/// Erase a checked chapter 13 program for `target`, specializing every
/// generic function.
pub fn erase(
    checked: &Checked13<'_>,
    target: proverb_target::Target,
    threads: usize,
) -> Result<Program> {
    erase_with(checked, target, Specialization::AlwaysSpecialize, threads)
}

/// Erase a checked chapter 13 program for `target`, compiling each instance
/// of a generic
/// function as `policy` says, and lowering functions on `threads` threads
/// (0: as many as the machine has). The output is the same for every thread
/// count.
pub fn erase_with(
    checked: &Checked13<'_>,
    target: proverb_target::Target,
    policy: Specialization,
    threads: usize,
) -> Result<Program> {
    if checked
        .program
        .pointer_width
        .is_some_and(|w| w != target.pointer_width.bits())
    {
        return Err(unsupported(
            "a program checked for a different pointer width",
        ));
    }
    let cx = Cx::new(checked.st, checked.program, target)?;
    link::link(&cx, policy, threads)
}

#[cfg(test)]
mod tests;
