//! The executable checker of chapter 13: a port of the model's
//! `CoreSpec.Exec`, function for function, over the kernel instance of
//! [`super::kernel`]. Each function is named after the relation of
//! `CoreSpec.Rules` it decides, and rejects with the model's message, so the
//! two are compared message for message on the corpus in `litmus-chapter13/`.
//!
//! Where the relation chooses something the syntax does not write, the
//! checker computes it as the model's does:
//!
//! - a fresh variable is the next unused name `%n`;
//! - the locals that merge as unavailable at a join point are those that
//!   differ at some jump to it, and for a loop head the least set that is
//!   stable under checking the body;
//! - the holds an accessor passes to its caller are released innermost first.

use super::asm;
use super::context::{
    Access, Content, Hold, HoldKind, JoinSig, Joins, Local, RPlace, RProj, Root, Sep, Shared, State,
};
use super::erase;
use super::fill::{found_index, found_param};
use super::snaps::SnapDecl;
use super::terms::{Terms, View, mk};
use crate::layered::LayeredVec;
use proverb_store::terms::Store;
use std::borrow::Cow;
type TT = super::TmTree;
use super::kernel::{EnumAt, Inst, Kernel, covers, field_name, final_name, lookup};
use super::{
    AddrSum, Arg, Const, FnResult, FnSig, LArg, Listed, LogicalTy, MemAddr, Mode, Operand,
    OperandForm, Place, Program, RVal, Register, Stmt, Target, Tm, Ty, TyParam,
};
use crate::proof_kernel::{AdmissionReuse, CheckedLogicEnv};

use super::error::{Cause, FieldIndex};
pub use super::error::{CoreError, Rule, Why};
use super::functions::{Body, Functions, Slot};

/// A rejection, with the rule that rejects.
pub type Chk<T> = Result<T, CoreError>;

macro_rules! need {
    ($b:expr, $r:expr, $($m:tt)+) => {
        if !$b {
            fail!($r, $($m)+);
        }
    };
}

macro_rules! fail {
    ($r:expr, $cause:path, $($m:tt)+) => {
        return Err(CoreError::new($r, format!($($m)+)).because($cause))
    };
    ($r:expr, $($m:tt)+) => {
        return Err(CoreError::new($r, format!($($m)+)))
    };
}

/// The message of `core.any.type`.
const ANY_TYPE: &str = "a binder names a trait twice or out of declaration order, or the body holds a hidden type inline";

/// The open trait value places in a content, outermost first, other than
/// those opened with owned access (`core.any.exit`).
fn any_opens(c: &Content, p: Place, out: &mut Vec<Place>) {
    match c {
        Content::Opened(fs, _) => {
            for e in fs {
                let p = Place::Field {
                    p: Box::new(p.clone()),
                    f: e.0.clone(),
                };
                any_opens(&e.2, p, out);
            }
        }
        Content::AnyOpen(m, _, _, c) => {
            if *m != Mode::Val {
                out.push(p.clone());
            }
            any_opens(c, Place::AnyPayload { p: Box::new(p) }, out);
        }
        _ => {}
    }
}

fn mode_of(exclusive: bool) -> Mode {
    if exclusive { Mode::Mut } else { Mode::Shr }
}

fn var(st: &mut Store, x: &str) -> Tm {
    mk::var(st, x)
}

fn erase_dups(xs: Vec<String>) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    for x in xs {
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

fn unit() -> Ty {
    Ty::unit()
}

fn elem_ty(t: &Ty) -> Option<&Ty> {
    match t {
        Ty::Array { elem, .. } | Ty::Slice { elem } => Some(elem),
        _ => None,
    }
}

const U64: Ty = Ty::Int {
    width: 64,
    signed: false,
    size: false,
};

/// The width of an unsigned integer type, which an index has
/// (`core.check.element`).
fn unsigned_width(t: &Ty) -> Option<u32> {
    match t {
        Ty::Int {
            width,
            signed: false,
            ..
        } => Some(*width),
        _ => None,
    }
}

/// Recover the operand obligation only for a proved arithmetic intrinsic.
fn proof_argument_error(fs: &FnSig, err: CoreError) -> CoreError {
    if let Some(super::Intrinsic::Arith {
        op,
        mode: super::OpMode::Proved,
    }) = fs.intrinsic
        && let FnResult::Owned {
            ty:
                Ty::Int {
                    width,
                    signed,
                    size,
                },
        } = fs.ret
    {
        return err.because(Cause::ArithmeticProof {
            op,
            width,
            signed,
            size,
        });
    }
    err
}

fn is_move(o: &Operand) -> bool {
    matches!(o, Operand::Move { .. })
}

/// `ConstOk`: the type of a constant.
fn const_ty(c: &Const) -> Chk<Ty> {
    match c {
        Const::Int {
            value,
            width,
            signed,
            size,
        } => {
            need!(
                value.fits(*width, *signed),
                Rule::CheckLiteral,
                "the integer is out of range"
            );
            Ok(Ty::Int {
                width: *width,
                signed: *signed,
                size: *size,
            })
        }
        Const::Bool { .. } => Ok(Ty::Bool),
        Const::Char { scalar } => {
            let c = *scalar;
            need!(
                c < 0xD800 || (0xDFFF < c && c < 0x110000),
                Rule::CheckLiteral,
                "not a Unicode scalar value"
            );
            Ok(Ty::Char)
        }
        Const::Unit => Ok(unit()),
        Const::Str { .. } => Ok(Ty::Str),
    }
}

/// The parameters of a function pointer type, named by position.
fn pointer_params(modes: &[Mode], types: &[Ty]) -> Vec<(String, (Mode, Ty))> {
    modes
        .iter()
        .zip(types)
        .enumerate()
        .map(|(i, (m, t))| (i.to_string(), (*m, t.clone())))
        .collect()
}

/// `xs` without its `i`th element.
fn without<T: Clone>(xs: &[T], i: usize) -> Vec<T> {
    xs.iter()
        .enumerate()
        .filter(|(j, _)| *j != i)
        .map(|(_, x)| x.clone())
        .collect()
}

/// The names an arm gives its payload's components (`payloadNames`).
fn payload_names(h: &str, n: usize) -> Vec<String> {
    (0..n).map(|i| format!("{h}.{i}")).collect()
}

/// How a place passed by `&mut` is written after the call (the model's
/// `Lent`, `core.check.call.part`).
struct Lent {
    /// The place that gets the fresh content, and its type.
    place: RPlace,
    ty: Ty,
    /// For an argument that is a range covering the array at `place`: the
    /// models of its bounds, and the proof that the upper one fits `usize`.
    whole: Option<[Tm; 3]>,
}

/// What an arm of a `case` knows (`armFacts`): each payload component as a
/// new logical variable, and `h : @(t === V(y..))`.
/// What a jump to a join point found: the locals that differ from the
/// join point's, and the locals moved-out at it.
#[derive(Debug, Clone)]
struct Jump {
    differ: Vec<String>,
    moved: Vec<String>,
    /// The partly moved locals among `differ`, with their contents.
    partly: Vec<(String, Content)>,
    /// Where the join point leaves its common facts to elaboration
    /// (`elab.join.common`): what this jump knew.
    edge: Option<Edge>,
}

/// One arrival at a join point whose common facts elaboration finds: the
/// hole the jump leaves for their proofs, the facts in scope there, and
/// each listed place's content with the variable naming it at the join.
#[derive(Debug, Clone)]
struct Edge {
    hole: u32,
    logic: Shared<(String, LogicalTy)>,
    contents: Vec<(Tm, String)>,
}

fn arm_facts(
    k: &Kernel<'_>,
    st: &mut Store,
    e: EnumAt,
    t: &Tm,
    h: &str,
    v: &str,
    us: &[Ty],
) -> Vec<(String, LogicalTy)> {
    let ys = payload_names(h, us.len());
    let mut facts: Vec<(String, LogicalTy)> = ys
        .iter()
        .zip(us)
        .map(|(y, u)| (y.clone(), k.snap(st, u)))
        .collect();
    let vs = ys.iter().map(|y| var(st, y)).collect();
    facts.push((h.into(), k.variant_eq(st, e, t, v, vs)));
    facts
}

/// The parameters that must be whole at a return, each with the name of its
/// final content.
fn mut_params(sig: &FnSig) -> Vec<Listed> {
    let params = if sig.drop_def {
        sig.params.get(1..).unwrap_or(&[])
    } else {
        &sig.params[..]
    };
    params
        .iter()
        .filter(|q| q.1.0 == Mode::Mut)
        .map(|q| Listed::from((q.0.clone(), final_name(&q.0))))
        .collect()
}

type Uses = Vec<(RPlace, Mode)>;
type Writes = Vec<(RPlace, Tm)>;
/// A join's listed places and parameters.
type JoinShape = (Vec<Listed>, Vec<(String, LogicalTy)>);

/// The checker of one function: the kernel instance, the next fresh name,
/// and for each join point being checked the locals found to differ at a
/// jump to it (newest first).
pub struct Checker<'k, 'p, 'x> {
    k: &'k Kernel<'p>,
    /// The store the function's terms are in, which the checker adds to.
    st: &'x mut Store,
    next: usize,
    /// For each jump to a join point being checked: the locals that differ
    /// from the join point's, and the locals moved-out there.
    diffs: Vec<(String, Jump)>,
    /// Filling (`elab.hole`): holes and current values are resolved where
    /// they stand, each hole by elaboration's search and the proof it
    /// returns checked there, and what each resolved to is listed by id.
    /// With no search a program holding one is rejected.
    search: Option<&'k dyn Search>,
    fills: Vec<(u32, Tm)>,
    /// The common facts found for each join point that leaves them to
    /// elaboration, and their proofs at each jump (`elab.join.common`).
    splices: Vec<(u32, Vec<Tm>)>,
    /// The values found for the listed variables of each such join point,
    /// by the hole of its placeholder.
    defines: Vec<(u32, Vec<(String, Tm)>)>,
    reads: BodyReads,
    /// The module of the function being checked, for sealing
    /// (`perm.struct`).
    module: Option<String>,
}

#[derive(Default)]
struct BodyReads {
    // Positions stay local to a checked environment. Reordering or
    // renaming any static invalidates the entire snapshot.
    statics: Vec<usize>,
    signatures: Vec<usize>,
    /// The definitions whose bodies the proof strategies of this body ran
    /// (`logic.strategy.crate`). Everything else reads an opaque definition
    /// by its type.
    ran: std::collections::BTreeSet<String>,
}

impl BodyReads {
    fn is_empty(&self) -> bool {
        self.statics.is_empty() && self.signatures.is_empty() && self.ran.is_empty()
    }

    fn lookup<'p>(&mut self, k: &Kernel<'p>, name: &str) -> Option<&'p super::StaticDecl> {
        // Even a lookup which misses is covered by the declaration
        // environment: changing the set of names invalidates all bodies.
        let index = k.immutable_position(name)?;
        let decl = &k.program.statics[index];
        if !self.statics.contains(&index) {
            self.statics.push(index);
        }
        Some(decl)
    }
}

/// The logic and recorded data available at a proof hole. Changes to the
/// admitted logic already invalidate the enclosing declaration environment.
/// Initializers can change independently, so record each lookup by name.
pub struct SearchContext<'a, 'p> {
    /// The elaborator's opaque identifier for a single hole. For a
    /// compound term, `complete` can inspect the holes in the term.
    pub hole: Option<u32>,
    /// The hole as written, applied to its request, where it has one
    /// (`logic.prove.strategy`). The checker does not look at a request.
    pub request: Option<Tm>,
    pub kernel: &'a Kernel<'p>,
    reads: &'a mut BodyReads,
}

impl<'p> SearchContext<'_, 'p> {
    pub fn static_decl(&mut self, name: &str) -> Option<&'p super::StaticDecl> {
        self.reads.lookup(self.kernel, name)
    }
}

type Dependencies = crate::intern::FxMap<String, BodyReads>;

struct BodyResult {
    fills: BodyFills,
    reads: BodyReads,
}

/// What filling found in one body (`elab.hole`): a term for each hole and
/// current value, and what is written where a join point leaves what its
/// arrivals share (`elab.join.common`): the facts for the parameter's hole,
/// at each jump's hole their proofs there, and by the parameter's hole the
/// values that define listed variables.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct BodyFills {
    pub terms: Vec<(u32, Tm)>,
    pub splices: Vec<(u32, Vec<Tm>)>,
    pub defines: Vec<(u32, Vec<(String, Tm)>)>,
}

impl BodyFills {
    fn apply(&self, st: &mut Store, snaps: &LayeredVec<SnapDecl>, body: &mut Stmt) {
        body.fill(st, snaps, &self.terms);
        body.splice(st, &self.splices, &self.defines);
    }

    fn is_empty(&self) -> bool {
        self.terms.is_empty() && self.splices.is_empty() && self.defines.is_empty()
    }

    fn terms_mut(&mut self) -> impl Iterator<Item = &mut Tm> {
        self.terms
            .iter_mut()
            .map(|e| &mut e.1)
            .chain(self.splices.iter_mut().flat_map(|e| e.1.iter_mut()))
            .chain(
                self.defines
                    .iter_mut()
                    .flat_map(|e| e.1.iter_mut().map(|d| &mut d.1)),
            )
    }
}

/// A join point whose common facts elaboration finds (`elab.join.common`):
/// the names in scope after it, and what each arrival at it knew.
pub struct CommonJoin<'a> {
    /// The placeholder's name: what is found becomes the parameters
    /// [`super::fill::found_name`] of it, in order.
    pub name: &'a str,
    /// Whether a name is in scope in the join's body: declared before the
    /// join statement, one of its listed variables, or another parameter.
    pub visible: &'a dyn Fn(&str) -> bool,
    /// For a loop's exit, the names of what the loop's listed places hold at
    /// the top of an iteration.
    pub iteration: &'a [&'a str],
    /// Each listed variable, with the snapshot type of its place.
    pub listed: Vec<(String, LogicalTy)>,
    pub edges: Vec<CommonEdge<'a>>,
}

/// One arrival: its facts (`logic`, of which those from `fresh` on are not
/// in scope at the join statement) and the content of each listed place
/// there, with the variable that names it in the join's body.
pub struct CommonEdge<'a> {
    pub logic: &'a [(String, LogicalTy)],
    pub fresh: Vec<usize>,
    pub contents: &'a [(Tm, String)],
}

/// Elaboration's search for the proofs it leaves as holes (`elab.hole`):
/// asked where a hole stands, with the facts in scope there and the
/// proposition to prove. The checker checks the proof it returns as it
/// checks a written one, so a search can make a program fail, never pass
/// wrongly.
pub trait Search: Sync {
    fn solve(
        &self,
        context: SearchContext<'_, '_>,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        a: &LogicalTy,
    ) -> Option<Tm>;

    /// `solve`, or why it found nothing, when the search can say
    /// (`logic.hole.linear.fail`). The reason is for the diagnostic only:
    /// it changes no verdict.
    fn solve_or_why(
        &self,
        context: SearchContext<'_, '_>,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        a: &LogicalTy,
    ) -> Result<Tm, Option<Why>> {
        self.solve(context, st, l, a).ok_or(None)
    }

    /// A term for each hole of `t`, a term with holes in it written where
    /// a term of type `a` is wanted (`elab.hole`), or why there is none.
    fn complete(
        &self,
        _context: SearchContext<'_, '_>,
        _st: &mut Store,
        _l: &[(String, LogicalTy)],
        _t: &Tm,
        _a: &LogicalTy,
    ) -> Result<Vec<(u32, Tm)>, Option<Why>> {
        Err(None)
    }

    /// The proposition of a `let` that elaboration leaves a hole for, read
    /// from `value`, the term it binds, and the proofs of the holes of
    /// `value` found on the way.
    fn stated(
        &self,
        _context: SearchContext<'_, '_>,
        _st: &mut Store,
        _l: &[(String, LogicalTy)],
        _value: &Tm,
    ) -> Option<(Tm, Vec<(u32, Tm)>)> {
        None
    }

    /// What every arrival at a join point knows (`elab.join.common`).
    fn common(
        &self,
        _context: SearchContext<'_, '_>,
        _st: &mut Store,
        _join: &CommonJoin<'_>,
    ) -> Common {
        Common::default()
    }
}

/// What every arrival at a join point knows (`elab.join.common`): the
/// propositions, each with its proof at each arrival in the order of the
/// join's edges, and the listed variables every arrival leaves one value,
/// each with that value. Where a proposition names a value made on the way
/// to the join, the value is found too, before it: its type, with the
/// value at each arrival. The checker checks each proof at its jump, that
/// each proposition and value names only what is in scope at the join or
/// was found before it, and that each arrival's content converts to the
/// value.
#[derive(Debug, Clone, Default)]
pub struct Common {
    pub facts: Vec<(Tm, Vec<Tm>)>,
    pub defined: Vec<(String, Tm)>,
}

impl<'k, 'p, 'x> Checker<'k, 'p, 'x> {
    pub fn new(k: &'k Kernel<'p>, st: &'x mut Store) -> Self {
        Checker {
            k,
            st,
            next: 0,
            diffs: vec![],
            search: None,
            fills: vec![],
            splices: vec![],
            defines: vec![],
            reads: BodyReads::default(),
            module: None,
        }
    }

    /// `perm.struct`: a struct with a field not visible everywhere is
    /// built, unpacked and destructed only by the bodies of the module
    /// that sees every field and of its descendants (`mod.vis.default`).
    fn unsealed(&self, t: &Ty, what: &str) -> Chk<()> {
        need!(
            self.k.destructible(t, self.module.as_deref()),
            Rule::PermStruct,
            "{}",
            what
        );
        Ok(())
    }

    // -- Holes and current values (`elab.hole`) ------------------------------

    /// The current values the holes `hs` name, read where they stand: each
    /// `now i x` is the content of `x`, which must be whole
    /// (`logic.capture`). They are listed by id.
    fn nows_here(&mut self, s: &State, hs: Vec<(u32, Option<String>)>) -> Chk<Vec<(u32, Tm)>> {
        need!(
            hs.is_empty() || self.search.is_some(),
            Rule::SyntaxTerms,
            "a proof or a value is left for elaboration to fill in"
        );
        let mut vs = vec![];
        for (i, x) in hs {
            let Some(x) = x else { continue };
            let local = s.lookup(&x);
            let whole = match local.map(|l| (&l.content, &l.access)) {
                Some((Content::Whole(t), _)) => Some(*t),
                // The places an accessor yields together are the tuple of
                // them while each is whole.
                Some((content, Access::Yielded(_))) => Self::yielded_whole(content)
                    .ok()
                    .zip(local)
                    .map(|(ts, l)| self.result_term(&l.ty, ts)),
                _ => None,
            };
            match (whole, local.map(|l| &l.content)) {
                (Some(t), _) => {
                    need!(
                        self.can_read(s, &RPlace::root(Root::Loc(x.clone()))),
                        Rule::CheckHold,
                        "{x} is held by &mut where its value is read"
                    );
                    vs.push((i, t));
                }
                (None, content) => {
                    // The source read a value that is moved or partly moved
                    // here: the same causes as an operand's (`core.check.move`).
                    // An opening the compiler made, or a name not in
                    // scope, has no source cause: a compiler bug.
                    let e = CoreError::new(
                        Rule::SyntaxTerms,
                        format!("{x} is not whole where its value is read"),
                    );
                    return Err(match content {
                        Some(Content::Moved) => e.because(Cause::UnavailableMove),
                        Some(c) if c.partly_moved() => e.because(Cause::PartlyMoved),
                        _ => e,
                    });
                }
            }
        }
        self.fills.extend(vs.iter().cloned());
        Ok(vs)
    }

    /// A type written in a statement, with its current values filled in.
    fn ty_here(&mut self, s: &State, a: &LogicalTy) -> Chk<LogicalTy> {
        let vs = self.nows_here(s, a.holes(self.st))?;
        let ty = a.fill_values(self.st, self.k.snaps(), &vs);
        // A local proposition can itself contain proofs, for example the
        // bounds of an indexed read under a quantifier. Fill them before
        // checking the value against the proposition.
        if let LogicalTy::Ty { r#type } = &ty
            && !r#type.holes(self.st).is_empty()
        {
            return Ok(LogicalTy::Ty {
                r#type: self.term_here(s, r#type, &LogicalTy::None)?,
            });
        }
        Ok(ty)
    }

    /// A join point's or loop's parameters, their current values read
    /// where it is declared.
    ///
    /// A listed place's current value is its listed variable, which each
    /// arrival binds to the place's content there (`core.check.join`).
    fn params_here(
        &mut self,
        s: &State,
        listed: &[Listed],
        ps: &[(String, LogicalTy)],
    ) -> Chk<Vec<(String, LogicalTy)>> {
        let mut out = vec![];
        for (x, a) in ps {
            let (mine, rest): (Vec<_>, Vec<_>) =
                a.holes(self.st).into_iter().partition(|(_, y)| {
                    // With search disabled even a listed read must reach
                    // nows_here's rejection of unfilled Core.
                    self.search.is_some()
                        && y.as_ref()
                            .is_some_and(|y| listed.iter().any(|l| l.place == *y))
                });
            let mut vs: Vec<(u32, Tm)> = mine
                .into_iter()
                .filter_map(|(i, y)| {
                    let y = y?;
                    let l = listed.iter().find(|l| l.place == y)?;
                    Some((i, mk::var(self.st, &l.var)))
                })
                .collect();
            self.fills.extend(vs.iter().cloned());
            vs.extend(self.nows_here(s, rest)?);
            let mut ty = a.fill_values(self.st, self.k.snaps(), &vs);
            // A kept proposition is also a parameter at the loop head.
            // Check its nested proofs in the scope of the listed values
            // and earlier parameters, before assuming this parameter.
            // A bare type hole requests a common fact from all arrivals.
            // It is resolved by the join, never as a local proof.
            if let LogicalTy::Ty { r#type } = &ty
                && !matches!(self.st.tm_view(*r#type), View::Hole { .. })
                && !ty.holes(self.st).is_empty()
            {
                let scope = self.enters(s, listed, &out, &[], &[], &[])?;
                ty = self.ty_here(&scope, &ty)?;
            }
            out.push((x.clone(), ty));
        }
        Ok(out)
    }

    fn bounds_proof(&mut self, s: &State, proof: &Tm, want: &LogicalTy) -> Chk<Tm> {
        self.term_here(s, proof, want).map_err(|err| {
            // A subgoal inside an explicit proof need not itself be a bound.
            if err.rule == Rule::ElabHole
                && let Some(id) = super::terms::hole(self.st, *proof)
            {
                return err.because(Cause::MissingBounds(id));
            }
            err
        })
    }

    /// A term written where a term of type `a` is wanted, with its current
    /// values filled in and, when it is a hole, the proof found for it
    /// (`elab.hole`). Whether it checks is left to the caller.
    fn term_here(&mut self, s: &State, t: &Tm, a: &LogicalTy) -> Chk<Tm> {
        let vs = self.nows_here(s, t.holes(self.st))?;
        let t = t.fill_values(self.st, self.k.snaps(), &vs);
        let mut context = SearchContext {
            hole: None,
            request: None,
            kernel: self.k,
            reads: &mut self.reads,
        };
        let Some(id) = super::terms::hole(self.st, t) else {
            let open: Vec<u32> = t.holes(self.st).into_iter().map(|(i, _)| i).collect();
            if open.is_empty() {
                return Ok(t);
            }
            // A term read more than once keeps its holes' proofs.
            let known: Vec<(u32, Tm)> = self
                .fills
                .iter()
                .filter(|(i, _)| open.contains(i))
                .cloned()
                .collect();
            if known.len() == open.len() {
                return Ok(t.fill(self.st, &known));
            }
            let found = match self.search {
                Some(f) => f.complete(context, self.st, &s.logic, &t, a),
                None => Err(None),
            };
            let fs = found.map_err(|why| CoreError {
                why: why.map(Box::new),
                ..CoreError::new(
                    Rule::ElabHole,
                    "no fact in scope proves what the hole needs",
                )
            })?;
            self.fills.extend(fs.iter().cloned());
            return Ok(t.fill(self.st, &fs));
        };
        // A place is read more than once (its uses, then its value): a hole
        // already filled keeps its proof.
        if let Some((_, p)) = self.fills.iter().find(|(i, _)| *i == id) {
            return Ok(*p);
        }
        context.hole = Some(id);
        context.request = matches!(self.st.tm_view(t), View::App { .. }).then_some(t);
        let found = match self.search {
            Some(f) => f.solve_or_why(context, self.st, &s.logic, a),
            None => Err(None),
        };
        let p = match found {
            Ok(p) => p,
            Err(why) => {
                let mut e = CoreError::new(
                    Rule::ElabHole,
                    "no fact in scope proves what the hole needs",
                )
                .because(Cause::Hole(id));
                e.why = why.or_else(|| self.is_false(s, a)).map(Box::new);
                return Err(e);
            }
        };
        if let Err(e) = self.k.check(self.st, &s.logic, &p, a) {
            return Err(CoreError::new(
                Rule::ElabHole,
                format!("the proof found for the hole does not prove it: {e}"),
            )
            .because(Cause::Hole(id)));
        }
        self.fills.push((id, p));
        Ok(p)
    }

    fn is_const(&self, t: Tm, named: &str) -> bool {
        matches!(self.st.tm_view(t), View::Const { name, .. } if self.st.name(name) == named)
    }

    /// Whether the proposition of `a` computes to `False`, as the reason that
    /// nothing proves it.
    fn is_false(&mut self, s: &State, a: &LogicalTy) -> Option<Why> {
        let LogicalTy::Ty { r#type } = a else {
            return None;
        };
        let normal = self.k.whnf(self.st, &s.logic, r#type)?;
        let (head, args) = mk::spine(self.st, normal);
        let is_false = match args[..] {
            [] => self.is_const(head, "False"),
            // `false`, read as a proposition
            [_, a, b] if self.is_const(head, "Eq") => {
                let a = self.k.whnf(self.st, &s.logic, &a)?;
                let b = self.k.whnf(self.st, &s.logic, &b)?;
                self.is_const(a, "Bool.false") && self.is_const(b, "Bool.true")
            }
            _ => false,
        };
        is_false.then_some(Why::False)
    }

    /// The type of a `let` of `value`, with the proposition elaboration left
    /// a hole for filled by the search ([`Search::stated`]), and the holes
    /// of `value` too. The caller checks the value at the type.
    fn stated_here(&mut self, s: &State, ty: &LogicalTy, value: &Tm) -> Chk<LogicalTy> {
        let LogicalTy::Ty { r#type } = ty else {
            return Ok(ty.clone());
        };
        let View::Hole { id } = self.st.tm_view(*r#type) else {
            return Ok(ty.clone());
        };
        let prop = match self.fills.iter().find(|(i, _)| *i == id) {
            Some((_, prop)) => *prop,
            None => {
                let mut open = r#type.holes(self.st);
                open.extend(value.holes(self.st));
                let vs = self.nows_here(s, open)?;
                let value = value.fill_values(self.st, self.k.snaps(), &vs);
                let context = SearchContext {
                    hole: Some(id),
                    request: None,
                    kernel: self.k,
                    reads: &mut self.reads,
                };
                let found = self
                    .search
                    .and_then(|f| f.stated(context, self.st, &s.logic, &value));
                let Some((prop, proofs)) = found else {
                    fail!(
                        Rule::ElabHole,
                        Cause::BindingType,
                        "nothing in scope says what the binding proves"
                    );
                };
                self.fills.push((id, prop));
                self.fills.extend(proofs);
                prop
            }
        };
        Ok(LogicalTy::Ty { r#type: prop })
    }

    /// A call's target with the holes and current values of its indices
    /// filled in where the call stands (`elab.hole`), each at its
    /// parameter's type.
    fn target_here(&mut self, s: &State, fs: &FnSig, f: &Target) -> Chk<Target> {
        let mut inst = Inst {
            types: fs
                .type_params
                .iter()
                .map(|q| q.name.clone())
                .zip(f.types.iter().cloned())
                .collect(),
            terms: vec![],
            params: fs.type_params.clone(),
            evidence: vec![],
        };
        let mut indices = vec![];
        for (k, t) in f.indices.iter().enumerate() {
            let t = match fs.generic.get(k) {
                Some((y, a)) => {
                    let a = self.k.subst(self.st, &inst, a);
                    let t = self.term_here(s, t, &a)?;
                    inst = inst.bind(y, t);
                    t
                }
                None => *t,
            };
            indices.push(t);
        }
        Ok(Target {
            indices,
            ..f.clone()
        })
    }

    // -- Places apart -------------------------------------------------------

    /// `PathSep`, or `None` where no constructor applies.
    fn path_sep(&mut self, p: &[RProj], q: &[RProj]) -> Option<Sep> {
        let (Some((a, p)), Some((b, q))) = (p.split_first(), q.split_first()) else {
            return Some(Sep::Overlap);
        };
        if a == b {
            return self.path_sep(p, q);
        }
        let k = self.k;
        match (a, b) {
            (RProj::Field(_), RProj::Field(_)) => Some(Sep::Disjoint),
            (RProj::Elem(i), RProj::Elem(j)) => Some(Sep::Given(k.ne(self.st, i, j))),
            (RProj::Elem(i), RProj::Range(lo, hi)) | (RProj::Range(lo, hi), RProj::Elem(i)) => {
                Some(Sep::Given(k.outside(self.st, i, lo, hi)))
            }
            (RProj::Range(lo1, hi1), RProj::Range(lo2, hi2)) => {
                Some(Sep::Given(k.ranges_apart(self.st, lo1, hi1, lo2, hi2)))
            }
            _ => None,
        }
    }

    /// `PlaceSep`.
    fn place_sep(&mut self, a: &RPlace, b: &RPlace) -> Option<Sep> {
        if a.root == b.root {
            self.path_sep(&a.path, &b.path)
        } else {
            Some(Sep::Disjoint)
        }
    }

    /// `Overlaps`.
    fn overlaps(&mut self, a: &RPlace, b: &RPlace) -> bool {
        !matches!(self.place_sep(a, b), Some(Sep::Disjoint))
    }

    /// `State.exclusive`.
    fn exclusive(s: &State, p: &RPlace) -> bool {
        match &p.root {
            Root::Stat(_) => false,
            Root::Loc(x) => match s.lookup(x) {
                None => false,
                Some(l) if l.content.shared_open_on(&p.path) => false,
                Some(l) => match &l.access {
                    Access::Owned => true,
                    Access::Lent(e) => *e,
                    Access::Yielded(es) => match p.path.first() {
                        Some(RProj::Field(f)) => es
                            .iter()
                            .enumerate()
                            .any(|(i, e)| *e && i.to_string() == *f),
                        _ => false,
                    },
                },
            },
        }
    }

    /// `State.canRead`.
    fn can_read(&mut self, s: &State, p: &RPlace) -> bool {
        !s.any_held(|q, m| m != Mode::Shr && q.root == p.root && self.overlaps(q, p))
    }

    /// `State.canWrite`.
    fn can_write(&mut self, s: &State, p: &RPlace) -> bool {
        !s.any_held(|q, _| q.root == p.root && self.overlaps(q, p)) && Self::exclusive(s, p)
    }

    /// `ApartFrom`: the proofs left after one use is set against the later
    /// ones.
    fn apart_from<'u, 'r>(
        &mut self,
        s: &State,
        a: (&RPlace, Mode),
        rest: impl Iterator<Item = (&'r RPlace, Mode)>,
        mut us: &'u [Tm],
    ) -> Chk<&'u [Tm]> {
        for b in rest {
            if a.1 == Mode::Shr && b.1 == Mode::Shr {
                continue;
            }
            match (self.place_sep(a.0, b.0), us.split_first()) {
                (Some(Sep::Disjoint), _) => {}
                (Some(Sep::Given(p)), Some((u, rest_us))) => {
                    let u = self.term_here(s, u, &p)?;
                    need!(
                        self.k.has_type(self.st, &s.logic, &u, &p),
                        Rule::CheckApart,
                        "the proof does not show the places apart"
                    );
                    us = rest_us;
                }
                (Some(Sep::Given(_)), None) => {
                    fail!(Rule::CheckApart, "two places overlap and no proof is given")
                }
                _ => fail!(Rule::CheckApart, "two places overlap"),
            }
        }
        Ok(us)
    }

    /// `ApartAll`.
    fn apart_all(&mut self, s: &State, uses: &[(RPlace, Mode)], us: &[Tm]) -> Chk<()> {
        let mut us = us;
        for (i, a) in uses.iter().enumerate() {
            let later = uses[i + 1..].iter().map(|b| (&b.0, b.1));
            us = self.apart_from(s, (&a.0, a.1), later, us)?;
        }
        need!(
            us.is_empty(),
            Rule::CheckApart,
            "a proof is given for no pair"
        );
        Ok(())
    }

    // -- Closed names and witnesses (`core.any.witness`) ---------------------

    /// `TyClosed`: the type mentions no open name.
    fn ty_closed(st: &Store, s: &State, t: &Ty) -> bool {
        s.open_names().all(|x| !t.mentions(st, x))
    }

    /// `TmClosed`: the term mentions no open name.
    fn tm_closed(&mut self, s: &State, t: &Tm) -> bool {
        s.open_names().all(|x| !self.k.occurs_tm(self.st, x, t))
    }

    /// `ClosedArgs`: `Closed` is a bound, checked where a bound is.
    fn closed_args(&mut self, s: &State, fs: &FnSig, f: &Target) -> Chk<()> {
        need!(
            fs.type_params
                .iter()
                .zip(&f.types)
                .all(|(q, t)| !fs.closed.contains(&q.name) || Self::ty_closed(self.st, s, t)),
            Rule::AnyWitness,
            "the type argument for a Closed parameter is not closed"
        );
        need!(
            fs.generic
                .iter()
                .zip(&f.indices)
                .all(|(q, t)| !fs.closed.contains(&q.0) || self.tm_closed(s, t)),
            Rule::AnyWitness,
            "the index for a Closed parameter is not closed"
        );
        Ok(())
    }

    /// `ClosedGives`: at a `return`, the term given for a result declared
    /// `Closed` is closed.
    fn closed_gives(
        &mut self,
        s: &State,
        closed: &[String],
        args: &[LArg],
        gives: &[(String, LogicalTy)],
    ) -> bool {
        args.iter().zip(gives).all(|(a, g)| {
            !closed.contains(&g.0)
                || match a {
                    LArg::Term { t } => self.tm_closed(s, t),
                }
        })
    }

    /// `TypeWitnessOk`: exactly a name bound by an enclosing `open`, whose
    /// open names the trait value type `t` mentions; or a type mentioning
    /// no open type or const parameter and no opened name, every open
    /// logical name of which `t` mentions.
    fn type_witness_ok(st: &Store, s: &State, t: &Ty, c: &Ty) -> bool {
        let opened = |x: &str| s.opened.iter().any(|e| e.0 == x);
        let by_name = match c {
            Ty::Param { name } => lookup(&s.opened, name.as_str()).is_some_and(|u| {
                s.open_names()
                    .all(|x| opened(x) || !u.mentions(st, x) || t.mentions(st, x))
            }),
            _ => false,
        };
        by_name
            || (s
                .open_params
                .iter()
                .chain(s.opened.iter().map(|e| &e.0))
                .all(|a| !c.mentions(st, a))
                && s.open_names()
                    .all(|x| !c.mentions(st, x) || t.mentions(st, x)))
    }

    /// `LogicWitnessOk`: exactly a logical name bound by an enclosing
    /// `open`, or a closed term.
    fn logic_witness_ok(&mut self, s: &State, t: &Tm) -> bool {
        s.opened.iter().any(|e| *t == var(self.st, &e.0)) || self.tm_closed(s, t)
    }

    /// The witness checks a construction of the trait value type `t`
    /// shares with the step that hides a permission (`core.any.construct`,
    /// `core.any.witness`).
    /// `core.check.evidence` for a trait value: one piece of evidence for
    /// each bound of each binder, which proves it at the binder's witness.
    fn evidence_ok(
        &mut self,
        binders: &[super::AnyBinder],
        cs: &[Ty],
        ts: &[Tm],
        evs: &[super::Ev],
    ) -> Chk<()> {
        let k = self.k;
        let mut bs = vec![];
        for (b, c) in binders.iter().zip(cs) {
            for bound in super::any::bounds_at(self.st, cs, ts, &b.0) {
                bs.push((c, bound));
            }
        }
        need!(
            evs.len() == bs.len(),
            Rule::CheckEvidence,
            "a trait value gives the wrong number of pieces of evidence"
        );
        need!(
            bs.iter()
                .zip(evs)
                .all(|((c, b), e)| k.impls().check_evidence(self.st, e, c, b)),
            Rule::CheckEvidence,
            "the evidence for a witness's bound does not prove it"
        );
        Ok(())
    }

    fn witnesses_ok(
        &mut self,
        s: &State,
        t: &Ty,
        binders: &[super::AnyBinder],
        ls: &[LogicalTy],
        cs: &[Ty],
        ts: &[Tm],
    ) -> Chk<()> {
        let k = self.k;
        need!(
            binders.iter().zip(cs).all(|(b, c)| b.1 || !k.linear(c)),
            Rule::AnyConstruct,
            "a linear witness for a binder whose bound is not ?Discard"
        );
        let terms: Vec<(String, Tm)> = ts
            .iter()
            .enumerate()
            .map(|(j, t)| (super::any_logical(0, j), *t))
            .collect();
        need!(
            ls.iter().zip(ts).all(|(a, t)| {
                let a = a.subst(self.st, &terms);
                k.has_type(self.st, &s.logic, t, &a)
            }),
            Rule::AnyConstruct,
            "a logical witness does not have its binder's type"
        );
        need!(
            cs.iter().all(|c| Self::type_witness_ok(self.st, s, t, c)),
            Rule::AnyWitness,
            "a witness mentions a name that is not closed and that the trait value type does not mention"
        );
        need!(
            ts.iter().all(|t| self.logic_witness_ok(s, t)),
            Rule::AnyWitness,
            "a logical witness mentions a name that is not closed"
        );
        Ok(())
    }

    // -- Reading and writing a place ----------------------------------------

    /// The state an arm of a `case` by value starts in (`Rules.armState`),
    /// and a `select` by value's rest: with a binder list, even an empty
    /// one, the operand is moved, the runtime payload is new locals and the
    /// payload's permissions enter (RFC 0034).
    #[allow(clippy::too_many_arguments)]
    fn arm_state(
        &mut self,
        s: &State,
        s1: &State,
        e: EnumAt,
        v: &Tm,
        h: &str,
        variant: &str,
        us: &[Ty],
        binds: Option<&[String]>,
    ) -> State {
        let k = self.k;
        let ys = payload_names(h, us.len());
        let facts = arm_facts(k, self.st, e, v, h, variant, us);
        let Some(listed) = binds else {
            return s.clone().add_logic(facts);
        };
        let mut a = s1.clone();
        let runtime = ys.iter().zip(us.iter()).filter(|e| !e.1.is_logical());
        for (x, (y, u)) in listed.iter().zip(runtime) {
            a.locals.push((
                x.clone(),
                Local {
                    ty: u.clone(),
                    access: Access::Owned,
                    content: Content::Whole(var(self.st, y)),
                },
            ));
        }
        a.add_logic(facts)
    }

    /// The state where the enum or union at the place `rp` is known to be its
    /// variant `v` (`Rules.inVariant`): the payload `p@V` is the payload's
    /// names.
    #[allow(clippy::too_many_arguments)]
    fn in_variant(
        &mut self,
        s: State,
        rp: RPlace,
        e: EnumAt,
        t: &Tm,
        h: &str,
        v: &str,
        us: &[Ty],
    ) -> State {
        let k = self.k;
        let facts = arm_facts(k, self.st, e, t, h, v, us);
        let ys = payload_names(h, us.len());
        let values = ys.iter().map(|y| var(self.st, y)).collect();
        let value = k.variant(self.st, e, v, values);
        let mut s = s.add_logic(facts);
        s.known.insert(0, (rp.clone(), v.to_owned()));
        s.payloads.insert(0, (rp, v.to_owned(), value));
        s
    }

    /// The payload of a variant of an enum or a union type.
    fn payload_of(&mut self, t: &Ty, v: &str) -> Option<Vec<Ty>> {
        match self.k.variants(self.st, t) {
            Some(vs) => lookup(&vs, v).cloned(),
            None => self
                .k
                .union(self.st, t)
                .and_then(|vs| lookup(&vs, v).cloned()),
        }
    }

    /// `Through`.
    fn through(&mut self, t: &Ty, path: &[RProj]) -> bool {
        let Some((j, rest)) = path.split_first() else {
            return true;
        };
        match j {
            RProj::Field(f) => match self.k.fields_of(self.st, t) {
                Some(fs) => match lookup(&fs, f.as_str()) {
                    Some(u) => !self.k.depended_on(self.st, t, f) && self.through(u, rest),
                    None => false,
                },
                None => false,
            },
            RProj::Elem(_) => match elem_ty(t) {
                Some(u) => self.through(u, rest),
                None => false,
            },
            RProj::Range(..) => match elem_ty(t) {
                Some(u) => self.through(
                    &Ty::Slice {
                        elem: Box::new(u.clone()),
                    },
                    rest,
                ),
                None => false,
            },
            RProj::Payload(v) => match self.payload_of(t, v) {
                Some(us) => self.through(&Ty::tuple(us), rest),
                None => false,
            },
            RProj::Any => false,
        }
    }

    /// The type of the part of a value of type `t` at one step of a path
    /// that `through` allows (`stepTy`).
    fn step_ty(&mut self, t: &Ty, j: &RProj) -> Ty {
        let found = match j {
            RProj::Field(f) => self
                .k
                .fields_of(self.st, t)
                .and_then(|fs| lookup(&fs, f.as_str()).cloned()),
            RProj::Elem(_) => elem_ty(t).cloned(),
            RProj::Range(..) => elem_ty(t).map(|u| Ty::Slice {
                elem: Box::new(u.clone()),
            }),
            RProj::Payload(v) => self.payload_of(t, v).map(Ty::tuple),
            RProj::Any => None,
        };
        found.unwrap_or_else(|| t.clone())
    }

    /// `t`, of type `ty`, with the part at a path replaced by `v`, composed
    /// along the path (`withPath`).
    fn with_path(&mut self, ty: &Ty, t: &Tm, path: &[RProj], v: Tm) -> Tm {
        match path.split_first() {
            None => v,
            Some((j, rest)) => {
                let u = self.step_ty(ty, j);
                let part = self.k.part_written(self.st, ty, t, j);
                let inner = self.with_path(&u, &part, rest, v);
                self.k.with_part(self.st, ty, t, j, inner)
            }
        }
    }

    /// `Replace`.
    fn replace(&mut self, t: &Ty, c: Content, path: &[RProj], new: Content) -> Chk<Content> {
        let Some((j, rest)) = path.split_first() else {
            return Ok(new);
        };
        match (c, j, new) {
            (Content::Opened(mut fs, ob), RProj::Field(f), new) => {
                let Some((_, u, slot)) = fs.iter_mut().find(|e| e.0 == *f) else {
                    fail!(Rule::SyntaxPlaces, "the open place has no field {f}")
                };
                let c = std::mem::replace(slot, Content::Moved);
                *slot = self.replace(u, c, rest, new)?;
                Ok(Content::Opened(fs, ob))
            }
            (Content::AnyOpen(m, at_open, u, c), RProj::Any, new) => {
                let c1 = self.replace(&u, *c, rest, new)?;
                Ok(Content::AnyOpen(m, at_open, u, Box::new(c1)))
            }
            (Content::Whole(whole), _, Content::Whole(v)) => {
                need!(
                    self.through(t, path),
                    Rule::CheckCallPart,
                    Cause::DependentPart,
                    "the path leaves the value or goes through a field a sibling's type mentions"
                );
                Ok(Content::Whole(self.with_path(t, &whole, path, v)))
            }
            _ => fail!(
                Rule::CheckMove,
                "a part of a whole value is not moved-out or opened; unpack first"
            ),
        }
    }

    /// `Writes`.
    /// `Writes`: a write through a payload a `case` fixed first sets the
    /// place to the arm's value of it.
    fn writes(&mut self, s: State, p: &RPlace, c: Content) -> Chk<State> {
        match s.payload_under(p) {
            None => self.writes_here(s, p, c),
            Some((q, value)) => {
                let s0 = self.writes_here(s, &q, Content::Whole(value))?;
                self.writes_here(s0, p, c)
            }
        }
    }

    fn writes_here(&mut self, mut s: State, p: &RPlace, c: Content) -> Chk<State> {
        match &p.root {
            Root::Stat(x) => fail!(Rule::CheckStatic, "the static {x} is not written"),
            Root::Loc(x) => {
                let Some(l) = s.local_mut(x) else {
                    fail!(Rule::Ctx, "no local {x}")
                };
                let old = std::mem::replace(&mut l.content, Content::Moved);
                l.content = self.replace(&l.ty, old, &p.path, c)?;
                Ok(s.forget(p))
            }
        }
    }

    /// `WritesAll`.
    fn writes_all(&mut self, mut s: State, ws: &[(RPlace, Tm)]) -> Chk<State> {
        for (p, t) in ws {
            s = self.writes(s, p, Content::Whole(*t))?;
        }
        Ok(s)
    }

    /// `IndicesOk`.
    fn indices(
        &mut self,
        l: &[(String, LogicalTy)],
        mut inst: Inst,
        ts: &[Tm],
        ps: &[(String, LogicalTy)],
    ) -> Chk<Inst> {
        let mut ts = ts.iter();
        let mut ps = ps.iter();
        loop {
            match (ts.next(), ps.next()) {
                (None, None) => return Ok(inst),
                (Some(t), Some((y, a))) => {
                    need!(
                        {
                            let a = self.k.subst(self.st, &inst, a);
                            self.k.has_type(self.st, l, t, &a)
                        },
                        Rule::CheckCall,
                        "the index for {y} does not check"
                    );
                    inst = inst.bind(y, *t);
                }
                _ => fail!(Rule::CheckCall, "the number of logical indices differs"),
            }
        }
    }

    /// `Instantiates`.
    fn instantiate(
        &mut self,
        l: &[(String, LogicalTy)],
        type_params: &[TyParam],
        generic: &[(String, LogicalTy)],
        f: &Target,
    ) -> Chk<Inst> {
        need!(
            f.types.len() == type_params.len(),
            Rule::CheckCall,
            "the number of type arguments differs"
        );
        need!(
            super::kinds_match(type_params, &f.types),
            Rule::CheckConst,
            "a const argument stands for a type, or a type for a const argument"
        );
        need!(
            self.k.member_bounds(self.st, f),
            Rule::CheckEvidence,
            "the evidence for a member call's receiver does not prove its trait"
        );
        let own = f.own_evidence(type_params);
        need!(
            own.len() == type_params.iter().map(|q| q.bounds.len()).sum::<usize>(),
            Rule::CheckEvidence,
            "a call gives the wrong number of pieces of evidence"
        );
        let sigma: Vec<(String, Ty)> = type_params
            .iter()
            .map(|q| q.name.clone())
            .zip(f.types.iter().cloned())
            .collect();
        let inst = Inst {
            types: sigma,
            terms: vec![],
            params: type_params.to_vec(),
            evidence: super::kernel::evidence_for(type_params, own),
        };
        let inst = self.indices(l, inst, &f.indices, generic)?;
        // a bound's indices may name the logical parameters, so it is read
        // under the whole instantiation (`Logic.substBound`); each bound
        // holds by its evidence
        let reqs: Vec<(&Ty, &super::Bound)> = type_params
            .iter()
            .zip(&f.types)
            .flat_map(|(q, t)| q.bounds.iter().map(move |b| (t, b)))
            .collect();
        need!(
            reqs.iter().zip(own).all(|((t, b), e)| {
                let b = self.k.subst_bound(self.st, &inst, b);
                self.k.impls().check_evidence(self.st, e, t, &b)
            }),
            Rule::CheckEvidence,
            "the evidence for a type argument's bound does not prove it"
        );
        need!(
            type_params
                .iter()
                .zip(&f.types)
                .all(|(q, t)| !q.phantom || self.k.phantom(self.st, t)),
            Rule::TypesClassPhantom,
            "a type argument bounded Phantom has a runtime representation"
        );
        Ok(inst)
    }

    /// The element type and the length of an array or a slice whose content
    /// is `t`.
    fn elems(&mut self, ty: &Ty, t: &Tm) -> Option<(Ty, Tm)> {
        match ty {
            Ty::Array { elem, len } => Some(((**elem).clone(), self.k.len_of(self.st, len))),
            Ty::Slice { .. } => Some((elem_ty(ty)?.clone(), self.k.count(self.st, ty, t))),
            _ => None,
        }
    }

    /// The logical type of the fresh variable that is the content of the
    /// result, of type `r`, of a call of `fs`, its parameters bound by
    /// `inst` (`Logic.resultTy`): defined as the value a primitive
    /// operation computes, where the logic states one (`core.ctx`).
    fn result_ty(&mut self, fs: &FnSig, inst: &Inst, r: &Ty) -> LogicalTy {
        let types: Vec<&str> = fs.type_params.iter().map(|q| q.name.as_str()).collect();
        let ins: Vec<(&str, &Ty)> = fs.params.iter().map(|p| (p.0.as_str(), &p.1.1)).collect();
        let proofs: Vec<&str> = fs.needs.iter().map(|q| q.name.as_str()).collect();
        let snap = self.k.snap(self.st, r);
        match fs
            .intrinsic
            .and_then(|i| prim_value(self.st, i, &types, &ins, r, &proofs))
        {
            Some(v) => LogicalTy::Defined {
                r#type: std::sync::Arc::new(snap),
                value: self.k.subst_tm(self.st, inst, &v),
            },
            None => snap,
        }
    }

    /// The whole value `w` of type `t`, with fields `fs`, opened one level
    /// (`core.check.unpack`).
    fn opened_whole(&mut self, w: &Tm, t: &Ty, fs: &[(String, Ty)]) -> Content {
        let k = self.k;
        let sib = self.siblings(w, fs.iter().map(|e| &e.0));
        Content::Opened(
            fs.iter()
                .map(|e| {
                    (
                        e.0.clone(),
                        k.subst_ty(self.st, &sib, &e.1),
                        Content::Whole(k.part(self.st, w, &RProj::Field(e.0.clone()))),
                    )
                })
                .collect(),
            k.linear(t),
        )
    }

    /// The fields `names` of a struct value as arguments for the sibling
    /// names its field types mention.
    fn siblings<'n>(&mut self, t: &Tm, names: impl IntoIterator<Item = &'n String>) -> Inst {
        let parts = names.into_iter().map(|f| {
            let part = self.k.part(self.st, t, &RProj::Field(f.clone()));
            (f, part)
        });
        Inst::fields(parts)
    }

    /// `PlaceOk`.
    fn place(&mut self, s: &State, p: &Place) -> Chk<(RPlace, Ty, Content)> {
        let (rp, t, c) = self.place_in(s, p)?;
        Ok((rp, t.into_owned(), c.into_owned()))
    }

    /// `place`, with the type and content borrowed from `s` while the path
    /// only goes through open places.
    fn place_in<'s>(
        &mut self,
        s: &'s State,
        p: &Place,
    ) -> Chk<(RPlace, Cow<'s, Ty>, Cow<'s, Content>)> {
        let k = self.k;
        match p {
            Place::Loc { x } => match s.lookup(x) {
                Some(l) => Ok((
                    RPlace::root(Root::Loc(x.clone())),
                    Cow::Borrowed(&l.ty),
                    Cow::Borrowed(&l.content),
                )),
                None => fail!(Rule::Ctx, "no local {x}"),
            },
            Place::Stat { x } => match self.reads.lookup(k, x) {
                Some(d) => Ok((
                    RPlace::root(Root::Stat(x.clone())),
                    Cow::Owned(d.ty.clone()),
                    Cow::Owned(Content::Whole(k.const_(self.st, &d.init))),
                )),
                None => fail!(Rule::CheckStatic, "no static {x}"),
            },
            Place::Field { p, f } => {
                let (rp, t, c) = self.place_in(s, p)?;
                let opened = |found: Option<(Cow<'s, Ty>, Cow<'s, Content>)>| match found {
                    Some((u, c)) => Ok((rp.push(RProj::Field(f.clone())), u, c)),
                    None => fail!(Rule::SyntaxPlaces, "no field {f}"),
                };
                let c = match c {
                    Cow::Borrowed(Content::Opened(fs, _)) => {
                        let e = fs.iter().find(|e| e.0 == *f);
                        return opened(e.map(|e| (Cow::Borrowed(&e.1), Cow::Borrowed(&e.2))));
                    }
                    c => c.into_owned(),
                };
                match c {
                    Content::Opened(fs, _) => {
                        let e = fs.into_iter().find(|e| e.0 == *f);
                        opened(e.map(|e| (Cow::Owned(e.1), Cow::Owned(e.2))))
                    }
                    Content::Whole(w) => match k.fields_of(self.st, &t) {
                        Some(fs) => match lookup(&fs, f.as_str()) {
                            Some(u) => {
                                let j = RProj::Field(f.clone());
                                let named: Vec<&String> = fs
                                    .iter()
                                    .map(|e| &e.0)
                                    .filter(|g| u.mentions(self.st, &field_name(g)))
                                    .collect();
                                let sib = self.siblings(&w, named);
                                Ok((
                                    rp.push(j.clone()),
                                    Cow::Owned(k.subst_ty(self.st, &sib, u)),
                                    Cow::Owned(Content::Whole(k.part(self.st, &w, &j))),
                                ))
                            }
                            None => fail!(Rule::SyntaxPlaces, "no field {f}"),
                        },
                        None => {
                            fail!(
                                Rule::SyntaxPlaces,
                                "a field {f} of a type that has no fields"
                            )
                        }
                    },
                    c @ Content::Moved => Err(self.no_value(
                        Rule::CheckUnpack,
                        format!("the field {f} of a moved-out place"),
                        &t,
                        &c,
                    )),
                    Content::AnyOpen(..) => fail!(
                        Rule::AnyOpen,
                        "the field {f} of an open trait value; its payload is p@any"
                    ),
                }
            }
            Place::ElemAt { .. } => fail!(
                Rule::PlacePtr,
                "an index that is a term, in a place that is used"
            ),
            Place::Elem { p, index, proof } => {
                let (rp, t, c) = self.place_in(s, p)?;
                let Content::Whole(w) = *c else {
                    return Err(self.no_value(
                        Rule::CheckElement,
                        "an element of a place that is not whole",
                        &t,
                        &c,
                    ));
                };
                let Some((u, n)) = self.elems(&t, &w) else {
                    fail!(Rule::CheckElement, "not an array or a slice")
                };
                need!(!is_move(index), Rule::CheckElement, "an index is not moved");
                let (ti, i, _) = self.operand(s.clone(), index)?;
                let Some(iw) = unsigned_width(&ti) else {
                    fail!(Rule::CheckElement, "the index is not an unsigned integer")
                };
                let i = k.index_model(self.st, iw, &i);
                let want = k.in_bounds(self.st, &i, &n);
                let proof = self.bounds_proof(s, proof, &want)?;
                need!(
                    k.has_type(self.st, &s.logic, &proof, &want),
                    Rule::CheckElement,
                    Cause::IndexProof,
                    "the index is not shown in bounds"
                );
                let part = k.elem(self.st, &t, &w, &i, proof);
                Ok((
                    rp.push(RProj::Elem(i)),
                    Cow::Owned(u),
                    Cow::Owned(Content::Whole(part)),
                ))
            }
            Place::Range { p, lo, hi, proof } => {
                let (rp, t, c) = self.place_in(s, p)?;
                let Content::Whole(w) = *c else {
                    return Err(self.no_value(
                        Rule::CheckElement,
                        "a range of a place that is not whole",
                        &t,
                        &c,
                    ));
                };
                let Some((u, n)) = self.elems(&t, &w) else {
                    fail!(Rule::CheckElement, "not an array or a slice")
                };
                need!(
                    !is_move(lo) && !is_move(hi),
                    Rule::CheckElement,
                    "an index is not moved"
                );
                let (t1, lo, _) = self.operand(s.clone(), lo)?;
                let (t2, hi, _) = self.operand(s.clone(), hi)?;
                let (Some(iw), true) = (unsigned_width(&t1), t1 == t2) else {
                    fail!(
                        Rule::CheckElement,
                        "the bounds are not unsigned integers of one type"
                    )
                };
                need!(
                    iw <= k.usize(),
                    Rule::CheckElement,
                    "the range bound type is wider than usize"
                );
                let fits = k.index_fits(self.st, iw, &hi);
                let (lo, hi) = (
                    k.index_model(self.st, iw, &lo),
                    k.index_model(self.st, iw, &hi),
                );
                let want = k.range_in(self.st, &lo, &hi, &n);
                let proof = self.bounds_proof(s, proof, &want)?;
                need!(
                    k.has_type(self.st, &s.logic, &proof, &want),
                    Rule::CheckElement,
                    Cause::RangeProof,
                    "the range is not shown in bounds"
                );
                let part = k.range(self.st, &t, &w, &lo, &hi, fits);
                Ok((
                    rp.push(RProj::Range(lo, hi)),
                    Cow::Owned(Ty::Slice { elem: Box::new(u) }),
                    Cow::Owned(Content::Whole(part)),
                ))
            }
            Place::Payload { p, variant: v } => {
                let (rp, t, c) = self.place_in(s, p)?;
                let Content::Whole(w) = *c else {
                    fail!(Rule::CheckCase, "the payload of a place that is not whole")
                };
                need!(
                    s.known.iter().any(|e| e.0 == rp && e.1 == *v),
                    Rule::CheckSelect,
                    "the variant {v} is not known here"
                );
                let Some(us) = self.payload_of(&t, v) else {
                    fail!(Rule::CheckCase, "no variant {v}")
                };
                let j = RProj::Payload(v.clone());
                let part = k.part(self.st, s.payload_value(&rp, v).unwrap_or(&w), &j);
                Ok((
                    rp.push(j),
                    Cow::Owned(Ty::tuple(us)),
                    Cow::Owned(Content::Whole(part)),
                ))
            }
            Place::AnyPayload { p } => {
                let (rp, _, c) = self.place_in(s, p)?;
                let opened = match c {
                    Cow::Borrowed(Content::AnyOpen(_, _, u, c)) => {
                        Some((Cow::Borrowed(u), Cow::Borrowed(&**c)))
                    }
                    Cow::Owned(Content::AnyOpen(_, _, u, c)) => {
                        Some((Cow::Owned(u), Cow::Owned(*c)))
                    }
                    _ => None,
                };
                let Some((u, c)) = opened else {
                    fail!(
                        Rule::AnyOpen,
                        "p@any of a place that is not an open trait value"
                    )
                };
                Ok((rp.push(RProj::Any), u, c))
            }
        }
    }

    /// The error of a use that needs a value in a place of type `t` that has
    /// the content `c`. It says why there is none where the program is the
    /// cause: a value was moved out, or none was given. A `Copy` value stays
    /// where it is, so its place was given none.
    fn no_value(
        &mut self,
        rule: Rule,
        detail: impl Into<String>,
        t: &Ty,
        c: &Content,
    ) -> CoreError {
        let error = CoreError::new(rule, detail);
        match c {
            Content::Moved if self.k.copy(self.st, t) => error.because(Cause::UnavailableCopy),
            Content::Moved => error.because(Cause::UnavailableMove),
            c if c.partly_moved() => error.because(Cause::PartlyMoved),
            _ => error,
        }
    }

    /// `OperandOk`.
    fn operand(&mut self, s: State, o: &Operand) -> Chk<(Ty, Tm, State)> {
        let k = self.k;
        match o {
            Operand::Copy { p } => {
                let (rp, t, c) = self.place(&s, p)?;
                let Content::Whole(w) = c else {
                    fail!(
                        Rule::CheckCopy,
                        Cause::UnavailableCopy,
                        "the place is not whole"
                    )
                };
                need!(k.copy(self.st, &t), Rule::CheckCopy, "the type is not Copy");
                need!(
                    !t.unsized_(),
                    Rule::CtxUnsized,
                    "an unsized place is not copied"
                );
                need!(
                    self.can_read(&s, &rp),
                    Rule::CheckHold,
                    "the place is held by &mut"
                );
                Ok((t, w, s))
            }
            Operand::Move { p } => {
                let (rp, t, c) = self.place(&s, p)?;
                let Content::Whole(w) = c else {
                    return Err(self.no_value(Rule::CheckMove, "the place is not whole", &t, &c));
                };
                need!(!k.copy(self.st, &t), Rule::CheckMove, "the type is Copy");
                need!(
                    !t.unsized_(),
                    Rule::CtxUnsized,
                    "an unsized place is not moved"
                );
                need!(
                    !t.is_logical(),
                    Rule::CheckPut,
                    "a place of permission type is not moved"
                );
                if !self.can_write(&s, &rp) {
                    let error = CoreError::new(
                        Rule::CheckHold,
                        "the place is held, or is not the function's to move",
                    );
                    // Moving through a shared parameter or alias differs
                    // from moving the owner while another place holds it.
                    if let Root::Loc(x) = &rp.root
                        && s.lookup(x).is_some_and(|l| l.access == Access::Lent(false))
                    {
                        return Err(error.because(Cause::MoveFromShared));
                    }
                    return Err(error);
                }
                let s1 = self.writes(s, &rp, Content::Moved)?;
                Ok((t, w, s1))
            }
            Operand::Const { c } => {
                let t = const_ty(c)?;
                need!(
                    !t.unsized_(),
                    Rule::CtxUnsized,
                    "an unsized constant is not an operand"
                );
                Ok((t, k.const_(self.st, c), s))
            }
            Operand::Param { n } => {
                let t = Ty::Int {
                    width: k.usize(),
                    signed: false,
                    size: true,
                };
                let v = k.const_param(self.st, n);
                let of = k.snap(self.st, &t);
                need!(
                    k.has_type(self.st, &s.logic, &v, &of),
                    Rule::CheckConst,
                    "{n} is not a const parameter in scope"
                );
                Ok((t, v, s))
            }
            Operand::FnAddr {
                g,
                types,
                indices,
                evidence,
            } => {
                let Some(sig) = k.sig(self.st, &super::Callee::Fn { g: g.clone() }, evidence)
                else {
                    fail!(Rule::CheckFnAddress, "no function {g}")
                };
                need!(
                    !sig.erased,
                    Rule::FnEraseSignature,
                    "an erased function has no address"
                );
                need!(
                    sig.instruction.is_none(),
                    Rule::AsmInstr,
                    "an instruction has no address"
                );
                need!(
                    sig.needs.is_empty() && sig.gives.is_empty(),
                    Rule::CheckFnAddress,
                    "the function has a needs or gives block"
                );
                let FnResult::Owned { ty: r } = &sig.ret else {
                    fail!(Rule::CheckFnAddress, "the function yields places")
                };
                let target = Target {
                    callee: super::Callee::Fn { g: g.clone() },
                    types: types.clone(),
                    indices: indices.clone(),
                    evidence: evidence.clone(),
                };
                let inst = self.instantiate(&s.logic, &sig.type_params, &sig.generic, &target)?;
                self.closed_args(&s, &sig, &target)?;
                let params = sig
                    .params
                    .iter()
                    .map(|q| k.subst_ty(self.st, &inst, &q.1.1))
                    .collect();
                let ret = Box::new(k.subst_ty(self.st, &inst, r));
                let t = if sig.c_abi {
                    Ty::ExternFn { params, ret }
                } else {
                    Ty::FnPtr {
                        modes: sig.params.iter().map(|q| q.1.0).collect(),
                        params,
                        ret,
                    }
                };
                Ok((t, k.fn_addr(self.st, g), s))
            }
        }
    }

    /// `OperandsOk`.
    fn operands(&mut self, mut s: State, os: &[Operand]) -> Chk<(Vec<Ty>, Vec<Tm>, State)> {
        let mut types = vec![];
        let mut terms = vec![];
        for o in os {
            let (t, v, s1) = self.operand(s, o)?;
            types.push(t);
            terms.push(v);
            s = s1;
        }
        Ok((types, terms, s))
    }

    /// `OperandUses`.
    fn operand_uses(&mut self, s: &State, o: &Operand) -> Chk<Uses> {
        match o {
            Operand::Copy { p } => Ok(vec![(self.place(s, p)?.0, Mode::Shr)]),
            Operand::Move { p } => Ok(vec![(self.place(s, p)?.0, Mode::Val)]),
            _ => Ok(vec![]),
        }
    }

    // -- Arguments ----------------------------------------------------------

    /// The next fresh name, checked to be unused in `S`.
    fn fresh(&mut self, s: &State) -> Chk<String> {
        let x = format!("%{}", self.next);
        self.next += 1;
        need!(!s.has_name(&x), Rule::Ctx, "the name {x} is taken");
        Ok(x)
    }

    /// Retain the particular disagreement for the source diagnostic.
    /// The conversion judgement and portable error text are unchanged.
    fn require_type(
        &mut self,
        l: &[(String, LogicalTy)],
        actual: &Ty,
        expected: &Ty,
        rule: Rule,
        detail: impl FnOnce() -> String,
    ) -> Chk<()> {
        if self.k.conv_ty(self.st, l, actual, expected) {
            return Ok(());
        }
        let mut error = CoreError::new(rule, detail());
        if apart_from_indices(actual, expected) {
            error = error.because(Cause::RecordIndices);
        }
        Err(error)
    }

    /// `ArgsOk`.
    fn args(
        &mut self,
        mut s: State,
        args: &[Arg],
        params: &[(String, (Mode, Ty))],
        mut inst: Inst,
    ) -> Chk<(State, Inst, Writes, Uses, Uses)> {
        let k = self.k;
        let mut ws = vec![];
        let mut used = vec![];
        // the places passed by `&` or `&mut`, which an accessor call
        // keeps held; an operand passed by value is not (`core.check.accessor`)
        let mut held = vec![];
        let mut args = args.iter();
        let mut params = params.iter();
        loop {
            match (args.next(), params.next()) {
                (None, None) => return Ok((s, inst, ws, used, held)),
                (Some(Arg::Val { o }), Some((x, (Mode::Val, p)))) => {
                    let u = self.operand_uses(&s, o)?;
                    let (t, v, s1) = self.operand(s, o)?;
                    s = s1;
                    let w = k.subst_ty(self.st, &inst, p);
                    self.require_type(&s.logic, &t, &w, Rule::CheckCall, || {
                        format!("the argument for {x} has another type")
                    })?;
                    inst = inst.bind(x, v);
                    used.extend(u);
                }
                (Some(Arg::Shr { p: place }), Some((x, (Mode::Shr, p)))) => {
                    let (rp, t, c) = self.place(&s, place)?;
                    let Content::Whole(v) = c else {
                        return Err(self.no_value(
                            Rule::CheckCall,
                            format!("the place passed for {x} is not whole"),
                            &t,
                            &c,
                        ));
                    };
                    need!(
                        self.can_read(&s, &rp),
                        Rule::CheckHold,
                        "the place passed for {x} is held by &mut"
                    );
                    let w = k.subst_ty(self.st, &inst, p);
                    self.require_type(&s.logic, &t, &w, Rule::CheckCall, || {
                        format!("the argument for {x} has another type")
                    })?;
                    inst = inst.bind(x, v);
                    used.push((rp.clone(), Mode::Shr));
                    held.push((rp, Mode::Shr));
                }
                (Some(Arg::Mut { p: place }), Some((x, (Mode::Mut, p)))) => {
                    let (rp, t, c) = self.place(&s, place)?;
                    let Content::Whole(v) = c else {
                        return Err(self.no_value(
                            Rule::CheckCall,
                            format!("the place passed for {x} is not whole"),
                            &t,
                            &c,
                        ));
                    };
                    need!(
                        self.can_write(&s, &rp),
                        Rule::CheckHold,
                        "the place passed for {x} is held, or is not exclusive"
                    );
                    let w = k.subst_ty(self.st, &inst, p);
                    self.require_type(&s.logic, &t, &w, Rule::CheckCall, || {
                        format!("the argument for {x} has another type")
                    })?;
                    let lent = self.lent(&s, place, rp.clone(), t)?;
                    let fv = self.fresh(&s)?;
                    s = s.add_logic([(fv.clone(), k.snap(self.st, &lent.ty))]);
                    let new = var(self.st, &fv);
                    let last = self.lent_final(&lent, new);
                    inst = inst.bind(x, v).bind(&final_name(x), last);
                    ws.push((lent.place, new));
                    used.push((rp.clone(), Mode::Mut));
                    held.push((rp, Mode::Mut));
                }
                (Some(Arg::Group { ps, shape, proofs }), Some((x, (Mode::Shr, p)))) => {
                    let parts = self.parts(&s, x, ps, false)?;
                    let leaves = parts.iter().map(|e| (&e.1, e.2));
                    let Some(g) = super::group_places(shape, proofs, leaves) else {
                        fail!(Rule::CheckPlaceTuple, "invalid shared tuple shape")
                    };
                    let w = k.subst_ty(self.st, &inst, p);
                    let v = self.grouped(&s, x, &g, &w)?;
                    inst = inst.bind(x, v);
                    used.extend(parts.iter().map(|e| (e.0.clone(), Mode::Shr)));
                    held.extend(parts.into_iter().map(|e| (e.0, Mode::Shr)));
                }
                (Some(Arg::Shrs { ps: places }), Some((x, (Mode::Shr, p)))) => {
                    let parts = self.parts(&s, x, places, false)?;
                    let t = Ty::tuple(parts.iter().map(|e| e.1.clone()).collect());
                    let w = k.subst_ty(self.st, &inst, p);
                    self.require_type(&s.logic, &t, &w, Rule::CheckCall, || {
                        format!("the argument for {x} has another type")
                    })?;
                    let v = k.tuple(self.st, &t, parts.iter().map(|e| e.2).collect());
                    inst = inst.bind(x, v);
                    used.extend(parts.iter().map(|e| (e.0.clone(), Mode::Shr)));
                    held.extend(parts.into_iter().map(|e| (e.0, Mode::Shr)));
                }
                (Some(Arg::Muts { ps: places }), Some((x, (Mode::Mut, p)))) => {
                    let parts = self.parts(&s, x, places, true)?;
                    let t = Ty::tuple(parts.iter().map(|e| e.1.clone()).collect());
                    let w = k.subst_ty(self.st, &inst, p);
                    self.require_type(&s.logic, &t, &w, Rule::CheckCall, || {
                        format!("the argument for {x} has another type")
                    })?;
                    let v = k.tuple(self.st, &t, parts.iter().map(|e| e.2).collect());
                    let lents = places
                        .iter()
                        .zip(&parts)
                        .map(|(p, (rp, t, _))| self.lent(&s, p, rp.clone(), t.clone()))
                        .collect::<Chk<Vec<_>>>()?;
                    let fv = self.fresh(&s)?;
                    let fresh = Ty::tuple(lents.iter().map(|l| l.ty.clone()).collect());
                    s = s.add_logic([(fv.clone(), k.snap(self.st, &fresh))]);
                    let new = var(self.st, &fv);
                    let news: Vec<Tm> = (0..lents.len())
                        .map(|i| k.part(self.st, &new, &RProj::Field(i.to_string())))
                        .collect();
                    // the fresh tuple itself, unless a part covers an array
                    // (`lentTuple`)
                    let last = if lents.iter().any(|l| l.whole.is_some()) {
                        let parts = lents.iter().zip(&news);
                        let parts = parts.map(|(l, v)| self.lent_final(l, *v)).collect();
                        k.tuple(self.st, &t, parts)
                    } else {
                        new
                    };
                    inst = inst.bind(x, v).bind(&final_name(x), last);
                    ws.extend(lents.into_iter().map(|l| l.place).zip(news));
                    for (rp, _, _) in parts {
                        used.push((rp.clone(), Mode::Mut));
                        held.push((rp, Mode::Mut));
                    }
                }
                (
                    Some(operand @ (Arg::Mem { m, p: place } | Arg::MemAt { m, p: place, .. })),
                    Some((x, (mode, p))),
                ) if m == mode => {
                    let (rp, t, c) = match operand {
                        Arg::MemAt { at, .. } => self.place_at_address(&s, *m, place, at)?,
                        _ => self.mem_place(&s, place)?,
                    };
                    if *m == Mode::Mut {
                        need!(
                            self.can_write(&s, &rp),
                            Rule::CheckHold,
                            "the place passed for {x} is held, or is not exclusive"
                        );
                    } else if !matches!(c, Content::Whole(_)) {
                        fail!(
                            Rule::AsmMem,
                            Cause::UnavailableCopy,
                            "the place in memory given for {x} has no value"
                        )
                    }
                    let w = k.subst_ty(self.st, &inst, p);
                    let memory = match m {
                        Mode::Val => None,
                        _ => Some(k.memory(self.st, &w).ok_or_else(|| {
                            let detail = format!("the parameter {x} takes no place in memory");
                            CoreError::new(Rule::AsmMem, detail)
                        })?),
                    };
                    let held_type = memory.as_ref().map_or(&w, |(u, _)| u);
                    // `MemType`
                    let number = matches!(operand, Arg::MemAt { .. })
                        && unsigned_width(&t).is_some_and(|w| unsigned_width(held_type) == Some(w));
                    // `PointerRead`: an instruction that reads a pointer as
                    // a `u64` gets its address
                    let address = match &c {
                        Content::Whole(q)
                            if *m != Mode::Mut && k.usize() == 64 && *held_type == U64 =>
                        {
                            k.pointer_address(self.st, &t, *q)
                        }
                        _ => None,
                    };
                    let c = address.map_or(c, Content::Whole);
                    if !number && address.is_none() {
                        self.require_type(&s.logic, &t, held_type, Rule::CheckCall, || {
                            format!("the argument for {x} has another type")
                        })?;
                    }
                    let Some((_, v)) = memory else {
                        // The instruction reads the place, which is no use of
                        // it that outlasts the read.
                        let Content::Whole(value) = c else {
                            unreachable!("checked above")
                        };
                        inst = inst.bind(x, value);
                        continue;
                    };
                    let e = k.enum_at(self.st, &w);
                    // `MemBefore`
                    let before = match c {
                        Content::Whole(value) => k.variant(self.st, e, v, vec![value]),
                        Content::Moved => {
                            let u = self.fresh(&s)?;
                            s = s.add_logic([(u.clone(), k.snap(self.st, &w))]);
                            var(self.st, &u)
                        }
                        _ => fail!(Rule::AsmMem, "the place in memory given for {x} is open"),
                    };
                    inst = inst.bind(x, before);
                    if *m == Mode::Mut {
                        let fv = self.fresh(&s)?;
                        s = s.add_logic([(fv.clone(), k.snap(self.st, &t))]);
                        let new = var(self.st, &fv);
                        let last = k.variant(self.st, e, v, vec![new]);
                        inst = inst.bind(&final_name(x), last);
                        ws.push((rp.clone(), new));
                    }
                    used.push((rp.clone(), *m));
                    held.push((rp, *m));
                }
                (
                    Some(Arg::Part {
                        ty,
                        p: place,
                        proof,
                    }),
                    Some((x, (Mode::Val, p))),
                ) => {
                    let v = self.register_part(&s, ty, place, *proof)?;
                    let w = k.subst_ty(self.st, &inst, p);
                    self.require_type(&s.logic, ty, &w, Rule::CheckCall, || {
                        format!("the argument for {x} has another type")
                    })?;
                    // Read before anything is written, so it is no use of
                    // the register that another argument is apart from.
                    inst = inst.bind(x, v);
                }
                (Some(Arg::Addr { sum }), Some((x, (Mode::Val, p)))) => {
                    let (base, index) = self.address_parts(&s, sum)?;
                    let w = k.subst_ty(self.st, &inst, p);
                    let Some(f) = k.address_field(self.st, &w) else {
                        fail!(Rule::AsmAddr, "the parameter {x} takes no address")
                    };
                    let v = k.address_sum(self.st, base, index, sum.disp);
                    inst = inst.bind(x, k.struct_(self.st, &w, &[(f.to_owned(), v)]));
                }
                _ => fail!(Rule::CheckCall, "the arguments do not match the parameters"),
            }
        }
    }

    /// A place in memory at an address that registers hold
    /// (`core.asm.mem.at`).
    fn place_at_address(
        &mut self,
        s: &State,
        m: Mode,
        p: &Place,
        at: &MemAddr,
    ) -> Chk<(RPlace, Ty, Content)> {
        let (rp, t, c) = self.place_at(s, p)?;
        self.in_memory(&t)?;
        self.address_ok(s, &rp, at)?;
        need!(
            m == Mode::Mut || self.can_read(s, &rp),
            Rule::CheckHold,
            "the place is held by &mut"
        );
        Ok((rp, t, c))
    }

    /// `PlaceAt`: a place whose indices may be terms.
    fn place_at(&mut self, s: &State, p: &Place) -> Chk<(RPlace, Ty, Content)> {
        let k = self.k;
        match p {
            Place::ElemAt { p, index, proof } => {
                let (rp, t, c) = self.place_at(s, p)?;
                let Content::Whole(w) = c else {
                    return Err(self.no_value(
                        Rule::CheckElement,
                        "an element of a place that is not whole",
                        &t,
                        &c,
                    ));
                };
                let Some((u, n)) = self.elems(&t, &w) else {
                    fail!(Rule::CheckElement, "not an array or a slice")
                };
                let now = self.nows_here(s, index.holes(self.st))?;
                let i = index.fill_values(self.st, k.snaps(), &now);
                let want = k.in_bounds(self.st, &i, &n);
                let proof = self.bounds_proof(s, proof, &want)?;
                need!(
                    k.has_type(self.st, &s.logic, &proof, &want),
                    Rule::CheckElement,
                    Cause::IndexProof,
                    "the index is not shown in bounds"
                );
                let part = k.elem(self.st, &t, &w, &i, proof);
                Ok((rp.push(RProj::Elem(i)), u, Content::Whole(part)))
            }
            Place::Field { p, f } if !p.located() => {
                let (rp, t, c) = self.place_at(s, p)?;
                let Content::Whole(w) = c else {
                    fail!(
                        Rule::SyntaxPlaces,
                        "the field {f} of a place that is not whole"
                    )
                };
                let Some(fs) = k.fields_of(self.st, &t) else {
                    fail!(
                        Rule::SyntaxPlaces,
                        "a field {f} of a type that has no fields"
                    )
                };
                let Some(u) = lookup(&fs, f.as_str()) else {
                    fail!(Rule::SyntaxPlaces, "no field {f}")
                };
                let j = RProj::Field(f.clone());
                let named: Vec<&String> = fs
                    .iter()
                    .map(|e| &e.0)
                    .filter(|g| u.mentions(self.st, &field_name(g)))
                    .collect();
                let siblings = self.siblings(&w, named);
                let u = k.subst_ty(self.st, &siblings, u);
                let part = k.part(self.st, &w, &j);
                Ok((rp.push(j), u, Content::Whole(part)))
            }
            p => self.place(s, p),
        }
    }

    /// `NamedAround`: the steps from the place `a` to `b`, if `b` is `a` or
    /// in it.
    fn around<'r>(&mut self, s: &State, a: &RPlace, b: &'r RPlace) -> Option<&'r [RProj]> {
        if a.root != b.root || a.path.len() > b.path.len() {
            return None;
        }
        let (common, rest) = b.path.split_at(a.path.len());
        let mut same = |a: &Tm, b: &Tm| self.k.same(self.st, &s.logic, a, b);
        a.path
            .iter()
            .zip(common)
            .all(|e| match e {
                (RProj::Elem(i), RProj::Elem(j)) => same(i, j),
                (RProj::Range(a, b), RProj::Range(c, d)) => same(a, c) && same(b, d),
                (i, j) => i == j,
            })
            .then_some(rest)
    }

    /// `AddressOk`: the address is that of the place `rp`.
    fn address_ok(&mut self, s: &State, rp: &RPlace, at: &MemAddr) -> Chk<()> {
        let home = s.home(rp);
        let mut named = vec![];
        for e in s.ptrs.iter() {
            if self.around(s, &e.0, &home).is_some_and(<[_]>::is_empty) {
                named.push(&e.1);
            }
        }
        need!(
            !named.is_empty(),
            Rule::AsmMemAt,
            "no pointer is named for the place"
        );
        let (base, index) = self.address_parts(s, &at.sum)?;
        for q in named {
            let q = var(self.st, q);
            let want = self.k.address_is(self.st, base, index, at.sum.disp, q);
            // a proof that is searched for is one for the first pointer
            let proof = self.term_here(s, &at.proof, &want)?;
            if self.k.has_type(self.st, &s.logic, &proof, &want) {
                return Ok(());
            }
        }
        fail!(
            Rule::AsmMemAt,
            "the address is not shown to be that of the place"
        )
    }

    /// `SumOk`: the numbers that the registers of a sum hold.
    fn address_parts(&mut self, s: &State, a: &AddrSum) -> Chk<(Tm, Option<(Tm, u64)>)> {
        let base = self.address_part(s, &a.base)?;
        let index = match &a.index {
            None => None,
            Some((o, k)) => {
                need!([1, 2, 4, 8, 16].contains(k), Rule::AsmMemAt, "no scale {k}");
                Some((self.address_part(s, o)?, *k))
            }
        };
        need!(
            i32::try_from(a.disp).is_ok(),
            Rule::AsmMemAt,
            "the constant does not fit in 32 bits"
        );
        Ok((base, index))
    }

    /// `part U p` (`core.asm.part`): its value, a `U`.
    fn register_part(&mut self, s: &State, u: &Ty, p: &Place, proof: Option<Tm>) -> Chk<Tm> {
        let Ty::Int {
            width: b,
            signed: false,
            ..
        } = *u
        else {
            fail!(Rule::AsmPart, "a part that is no unsigned integer")
        };
        need!(
            matches!(b, 8 | 16 | 32 | 64),
            Rule::AsmPart,
            "a part of {b} bits"
        );
        let (t, held, _) = self.operand(s.clone(), &Operand::Copy { p: p.clone() })?;
        need!(
            t == U64,
            Rule::AsmPart,
            "a part of a register that holds no u64"
        );
        let proof = match proof {
            None => None,
            Some(h) => {
                need!(b != 64, Rule::AsmPart, "a proof for a whole register");
                let want = self.k.fits_part(self.st, b, held);
                let h = self.term_here(s, &h, &want)?;
                need!(
                    self.k.has_type(self.st, &s.logic, &h, &want),
                    Rule::AsmPart,
                    "the number is not shown to fit in {b} bits"
                );
                Some(h)
            }
        };
        Ok(self.k.part_of(self.st, b, held, proof))
    }

    /// `NumberOk`: the number of an operand, a `u64` that a register holds.
    fn address_part(&mut self, s: &State, o: &Operand) -> Chk<Tm> {
        need!(
            matches!(o, Operand::Copy { .. }),
            Rule::AsmMemAt,
            "a part of an address that is no register"
        );
        let (t, v, _) = self.operand(s.clone(), o)?;
        need!(
            t == U64,
            Rule::AsmMemAt,
            "a part of an address that is no u64"
        );
        Ok(self.k.index_model(self.st, 64, &v))
    }

    /// Does a place of type `t` have an address (`hasAddress`)? The places
    /// from its root to it have the types `along`.
    fn has_address(&mut self, along: &[Ty], t: &Ty, path: &[RProj], lent: bool) -> bool {
        // a lent tuple is passed as its parts, so it has no place of its own
        let parts = along.iter().all(|t| matches!(t, Ty::Tuple { .. }));
        self.k.register(self.st, &along[0]).is_none()
            && self.k.register(self.st, t).is_none()
            && !t.is_logical()
            && !path
                .iter()
                .any(|j| matches!(j, RProj::Payload(_) | RProj::Any))
            && !(lent && parts)
    }

    /// `PointersNamed`: each entry `ptr x.w` of a signature is the pointer of
    /// a place with an address that a parameter by `&` or `&mut` lends.
    fn pointers_named(&mut self, s: &State) -> Chk<()> {
        for (rp, q) in s.ptrs.iter() {
            let (Root::Loc(x) | Root::Stat(x)) = &rp.root;
            let Some(l) = s.lookup(x) else {
                fail!(Rule::PlacePtrParam, "no parameter {x}")
            };
            need!(
                l.access != Access::Owned,
                Rule::PlacePtrParam,
                "{x} is no place that a call lends"
            );
            let mut along = vec![l.ty.clone()];
            for j in &rp.path {
                let at = &along[along.len() - 1];
                let next = match j {
                    RProj::Field(f) => (self.k.fields_of(self.st, at))
                        .and_then(|fs| lookup(&fs, f.as_str()).cloned()),
                    _ => None,
                };
                let Some(next) = next else {
                    fail!(Rule::PlacePtrParam, "{x} has no such field")
                };
                along.push(next);
            }
            let t = along[along.len() - 1].clone();
            need!(
                self.has_address(&along, &t, &rp.path, true),
                Rule::PlacePtrParam,
                "no address of a place that a call lends for {x}"
            );
            let (v, ptr) = (var(self.st, q), self.k.ptr_ty(self.st));
            need!(
                self.k.has_type(self.st, &s.logic, &v, &ptr),
                Rule::PlacePtrParam,
                "{q} is not the type of pointers"
            );
        }
        Ok(())
    }

    /// `PointersOk`: an entry `ptr x.w` gets a pointer that is named for the
    /// field `w` of the place lent for `x`.
    fn pointers(&mut self, s: &State, args: &[Arg], fs: &FnSig, largs: &[LArg]) -> Chk<()> {
        for (q, LArg::Term { t }) in fs.needs.iter().zip(largs) {
            let Some((x, w)) = &q.place else { continue };
            let lent = fs.params.iter().zip(args).find(|(p, _)| p.0 == *x);
            let Some((_, Arg::Shr { p } | Arg::Mut { p })) = lent else {
                fail!(Rule::PlacePtrParam, "no single place is lent for {x}")
            };
            let part = w.iter().fold(p.clone(), |p, f| Place::Field {
                p: Box::new(p),
                f: f.clone(),
            });
            let (rp, _, _) = self.place_at(s, &part)?;
            let home = s.home(&rp);
            let t = self.term_here(s, t, &q.ty)?;
            let named = s.ptrs.iter().any(|(at, r)| {
                self.around(s, at, &home).is_some_and(<[_]>::is_empty) && {
                    let r = var(self.st, r);
                    self.k.same(self.st, &s.logic, &t, &r)
                }
            });
            need!(
                named,
                Rule::PlacePtrParam,
                "the term for {} is no pointer named for the place lent for {x}",
                q.name
            );
        }
        Ok(())
    }

    /// `FormsOk`: an entry `form x` gets the form of what is passed for `x`.
    /// Only an instruction has such entries.
    fn forms(&mut self, s: &State, args: &[Arg], fs: &FnSig, largs: &[LArg]) -> Chk<()> {
        for (q, LArg::Term { t }) in fs.needs.iter().zip(largs) {
            let Some(x) = &q.form else { continue };
            need!(
                fs.instruction.is_some(),
                Rule::AsmForm,
                "the form of {x} for a function that is no instruction"
            );
            let passed = fs.params.iter().zip(args).find(|(p, _)| p.0 == *x);
            let Some((_, a)) = passed else {
                fail!(Rule::AsmForm, "nothing is passed for {x}")
            };
            let t = self.term_here(s, t, &q.ty)?;
            let mut same = false;
            for f in self.forms_of(s, a)? {
                let f = self.k.form(self.st, &q.ty, f);
                same = same || f.is_some_and(|f| self.k.same(self.st, &s.logic, &t, &f));
            }
            need!(
                same,
                Rule::AsmForm,
                "the term for {} is not the form of what is passed for {x}",
                q.name
            );
        }
        Ok(())
    }

    /// `FormOf`: the forms of an instruction's argument, which differ only in
    /// the pointer that a place in memory is spoken of by.
    fn forms_of(&mut self, s: &State, a: &Arg) -> Chk<Vec<OperandForm>> {
        Ok(match a {
            Arg::Mut {
                p: p @ Place::Loc { .. },
            }
            | Arg::Val {
                o: Operand::Copy { p },
            }
            | Arg::Part { p, .. } => {
                let held = p.register_root().and_then(|x| s.lookup(x));
                let register = held.and_then(|l| self.k.register(self.st, &l.ty));
                let Some(n) = register.and_then(Register::number) else {
                    fail!(
                        Rule::AsmForm,
                        "an operand with no form: not a register with a number"
                    )
                };
                vec![OperandForm::Register(n)]
            }
            Arg::Mem { p, .. } => {
                let (rp, _, _) = self.place_at(s, p)?;
                let home = s.home(&rp);
                let here = (s.ptrs.iter())
                    .filter(|(at, _)| self.around(s, at, &home).is_some_and(<[_]>::is_empty))
                    .map(|(_, q)| q.clone())
                    .collect::<Vec<_>>();
                let k = self.k;
                here.iter()
                    .map(|q| {
                        let q = var(self.st, q);
                        OperandForm::Memory(k.address_number(self.st, q))
                    })
                    .collect()
            }
            Arg::MemAt { at, .. } => {
                let (base, index) = self.address_parts(s, &at.sum)?;
                let sum = self.k.address_sum(self.st, base, index, at.sum.disp);
                vec![OperandForm::Memory(self.k.index_model(self.st, 64, &sum))]
            }
            Arg::Val {
                o: Operand::Const { c },
            } => match c.bits() {
                Some(n) => vec![OperandForm::Constant(n)],
                None => fail!(Rule::AsmForm, "a constant with no form"),
            },
            _ => fail!(Rule::AsmForm, "an operand with no form"),
        })
    }

    /// `let q, h = address p` (`core.place.ptr`): the state after it.
    fn address(&mut self, mut s: State, q: &str, h: &str, p: &Place) -> Chk<State> {
        let k = self.k;
        let (rp, t, c) = self.place_at(&s, p)?;
        let rp = s.home(&rp);
        let (root, lent) = match &rp.root {
            Root::Loc(x) => match s.lookup(x) {
                Some(l) => (l.ty.clone(), l.access != Access::Owned),
                None => fail!(Rule::Ctx, "no root of the place"),
            },
            Root::Stat(x) => match self.reads.lookup(k, x) {
                Some(d) => (d.ty.clone(), false),
                None => fail!(Rule::Ctx, "no root of the place"),
            },
        };
        // the types of the places on the path, each before its step
        let mut along = Vec::with_capacity(rp.path.len());
        let mut at = root.clone();
        for j in &rp.path {
            let next = self.step_ty(&at, j);
            along.push(std::mem::replace(&mut at, next));
        }
        along.push(at);
        need!(
            self.has_address(&along, &t, &rp.path, lent),
            Rule::PlacePtr,
            "the place has no address"
        );
        need!(
            !s.has_name(q) && !s.has_name(h) && q != h,
            Rule::PlacePtr,
            "the names {q} and {h} are not fresh"
        );
        let mut named = vec![];
        let mut known = vec![];
        for (at, r) in s.ptrs.iter() {
            let Some(rest) = self.around(&s, at, &rp) else {
                continue;
            };
            let r = var(self.st, r);
            if rest.is_empty() {
                named.push((r, None));
                continue;
            }
            let mut ways = vec![];
            for (t, j) in along[at.path.len()..].iter().zip(rest) {
                let Some((way, facts)) = k.step_way(self.st, t, j) else {
                    fail!(Rule::PlaceOffset, "a step of the place has no way in bytes")
                };
                ways.push(way);
                known.extend(facts);
            }
            named.push((r, Some(ways)));
        }
        let content = match c {
            Content::Whole(v) => Some(v),
            _ => None,
        };
        let v = var(self.st, q);
        let Some(facts) = k.address_facts(self.st, &t, content, v, &named, known) else {
            fail!(
                Rule::PlacePtr,
                "the place has no bytes, or its size is not known"
            )
        };
        let pointer = (q.to_string(), k.ptr_ty(self.st));
        s = s.add_logic([pointer, (h.to_string(), facts)]);
        s.ptrs.push((rp, q.to_string()));
        if p.located() {
            s.located.push(q.to_string());
        }
        Ok(s)
    }

    /// A place of the function's own that an instruction may name in memory
    /// (`core.asm.mem`).
    fn mem_place(&mut self, s: &State, p: &Place) -> Chk<(RPlace, Ty, Content)> {
        let (rp, t, c) = self.place(s, p)?;
        let own = match &rp.root {
            Root::Loc(x) => s.lookup(x).is_some_and(|l| l.access == Access::Owned),
            Root::Stat(_) => false,
        };
        need!(
            own,
            Rule::AsmMem,
            "a place in memory that is not one of the function's own"
        );
        self.in_memory(&t)?;
        need!(
            self.can_read(s, &rp),
            Rule::CheckHold,
            "the place is held by &mut"
        );
        Ok((rp, t, c))
    }

    /// The type of a place that an instruction names in memory.
    fn in_memory(&mut self, t: &Ty) -> Chk<()> {
        need!(
            self.k.copy(self.st, t) && !t.unsized_(),
            Rule::AsmMem,
            "a place in memory whose type is not Copy"
        );
        need!(
            self.k.register(self.st, t).is_none(),
            Rule::AsmMem,
            "a register as a place in memory"
        );
        Ok(())
    }

    /// How the place `p`, resolved to `rp` of type `ty`, is written after a
    /// call that takes it by `&mut` (`LentOk`): a range that covers an
    /// array gives the array a fresh content.
    fn lent(&mut self, s: &State, p: &Place, rp: RPlace, ty: Ty) -> Chk<Lent> {
        if let Place::Range {
            p: array, lo, hi, ..
        } = p
            && let (ra, t @ Ty::Array { .. }, Content::Whole(w)) = self.place(s, array)?
            && let Some((_, n)) = self.elems(&t, &w)
        {
            let (index, lo, _) = self.operand(s.clone(), lo)?;
            let (_, hi, _) = self.operand(s.clone(), hi)?;
            if let Some(width) = unsigned_width(&index) {
                let fits = self.k.index_fits(self.st, width, &hi);
                let lo = self.k.index_model(self.st, width, &lo);
                let hi = self.k.index_model(self.st, width, &hi);
                if covers(self.st, lo, hi, n) {
                    return Ok(Lent {
                        place: ra,
                        ty: t,
                        whole: Some([lo, hi, fits]),
                    });
                }
            }
        }
        Ok(Lent {
            place: rp,
            ty,
            whole: None,
        })
    }

    /// What an argument passed by `&mut` holds after the call, given the
    /// fresh content `v` of the place written (`Lent.final`).
    fn lent_final(&mut self, lent: &Lent, v: Tm) -> Tm {
        match &lent.whole {
            Some([lo, hi, fits]) => self.k.range(self.st, &lent.ty, &v, lo, hi, *fits),
            None => v,
        }
    }

    /// The value of a shared tuple of places passed for `x`, whose type there
    /// is `u` (`core.check.place-tuple`, `core.check.place-tuple.proofs`,
    /// Rules.lean `GroupOk`): each component is checked at its type with the
    /// values before it in place of their names, as in a tuple built by value.
    fn grouped(
        &mut self,
        s: &State,
        x: &str,
        g: &super::Grouped<'_, (&Ty, Tm)>,
        u: &Ty,
    ) -> Chk<Tm> {
        let k = self.k;
        let (parts, given) = match g {
            super::Grouped::Leaf((t, v)) => {
                self.require_type(&s.logic, t, u, Rule::CheckCall, || {
                    format!("the argument for {x} has another type")
                })?;
                return Ok(*v);
            }
            super::Grouped::Node { parts, proofs } => (parts, *proofs),
        };
        let t = k.norm_ty(self.st, u);
        let (Ty::Tuple { elems, proofs }, Some(fs)) = (&t, k.fields_of(self.st, &t)) else {
            fail!(Rule::CheckCall, "the argument for {x} has another type")
        };
        let logical = elems.iter().filter(|u| u.is_logical()).count();
        need!(
            parts.len() + logical == elems.len(),
            Rule::CheckCall,
            "the argument for {x} has another type"
        );
        need!(
            proofs.len() == logical,
            Rule::CheckPlaceTuple,
            "the type of {x} has a logical component that is not a proof"
        );
        need!(
            given.len() == logical,
            Rule::CheckPlaceTuple,
            "the proofs passed for {x} differ in number from its type's"
        );
        let mut inst = Inst::default();
        let (mut parts, mut given) = (parts.iter(), given.iter());
        for (f, u) in &fs {
            let v = match k.subst_ty(self.st, &inst, u) {
                Ty::Logical { ty: a } => {
                    let Some(e) = given.next() else {
                        fail!(Rule::CheckPlaceTuple, "the proof {f} is missing")
                    };
                    let e = self.term_here(s, e, &a)?;
                    need!(
                        k.has_type(self.st, &s.logic, &e, &a),
                        Rule::CheckPlaceTuple,
                        Cause::BindingType,
                        "the proof {f} passed for {x} does not check"
                    );
                    e
                }
                w => {
                    let Some(g) = parts.next() else {
                        fail!(Rule::CheckPlaceTuple, "the part {f} is missing")
                    };
                    self.grouped(s, x, g, &w)?
                }
            };
            inst.terms.push((field_name(f), v));
        }
        let values = inst.terms.into_iter().map(|e| e.1).collect();
        Ok(k.tuple(self.st, &t, values))
    }

    /// The parts of a tuple of places (`PartsOk`): each whole, and readable,
    /// or writable when `exclusive`.
    fn parts(
        &mut self,
        s: &State,
        x: &str,
        places: &[Place],
        exclusive: bool,
    ) -> Chk<Vec<(RPlace, Ty, Tm)>> {
        let mut parts = vec![];
        for place in places {
            let (rp, t, c) = self.place(s, place)?;
            let Content::Whole(v) = c else {
                fail!(Rule::CheckPlaceTuple, "a part passed for {x} is not whole")
            };
            if exclusive {
                need!(
                    self.can_write(s, &rp),
                    Rule::CheckHold,
                    "a part passed for {x} is held, or is not exclusive"
                );
            } else {
                need!(
                    self.can_read(s, &rp),
                    Rule::CheckHold,
                    "a part passed for {x} is held by &mut"
                );
            }
            parts.push((rp, t, v));
        }
        Ok(parts)
    }

    /// `LArgsOk`.
    fn largs(
        &mut self,
        fs: &FnSig,
        s: State,
        largs: &[LArg],
        mut inst: Inst,
    ) -> Chk<(State, Inst)> {
        let k = self.k;
        let mut largs = largs.iter();
        let mut qs = fs.needs.iter();
        loop {
            let (a, q) = match (largs.next(), qs.next()) {
                (None, None) => return Ok((s, inst)),
                (Some(a), Some(q)) => (a, q),
                _ => fail!(
                    Rule::CheckCall,
                    "the logical arguments do not match the needs block"
                ),
            };
            let name = &q.name;
            match a {
                LArg::Term { t } => {
                    let want = k.subst(self.st, &inst, &q.ty);
                    let t = self.term_here(&s, t, &want).map_err(|err| {
                        // A hole inside a supplied proof can ask for a different fact.
                        if err.rule == Rule::ElabHole && super::terms::hole(self.st, *t).is_some() {
                            proof_argument_error(fs, err)
                        } else {
                            err
                        }
                    })?;
                    if !k.has_type(self.st, &s.logic, &t, &want) {
                        let err = CoreError::new(
                            Rule::CheckCall,
                            format!("the term for {name} does not check"),
                        )
                        .because(Cause::BindingType);
                        return Err(proof_argument_error(fs, err));
                    }
                    inst = inst.bind(name, t);
                }
            }
        }
    }

    /// `GivesOk`.
    fn gives(
        &mut self,
        mut s: State,
        mut inst: Inst,
        xs: &[String],
        gs: &[(String, LogicalTy)],
    ) -> Chk<(State, Inst)> {
        let k = self.k;
        need!(
            xs.len() == gs.len() || xs.iter().zip(gs).any(|(x, _)| s.has_name(x)),
            Rule::CheckCall,
            "the names bound differ in number from the gives block"
        );
        for (x, (w, a)) in xs.iter().zip(gs) {
            need!(!s.has_name(x), Rule::CheckCall, "the name {x} is not fresh");
            let a = k.subst(self.st, &inst, a);
            s.logic.push((x.clone(), a));
            inst = inst.bind(w, var(self.st, x));
        }
        need!(
            xs.len() == gs.len(),
            Rule::CheckCall,
            "the names bound differ in number from the gives block"
        );
        Ok((s, inst))
    }

    /// `Passes`.
    #[allow(clippy::type_complexity)]
    fn passes(
        &mut self,
        s: State,
        f: &Target,
        args: &[Arg],
        largs: &[LArg],
        us: &[Tm],
    ) -> Chk<(FnSig, Inst, State, Writes, Uses)> {
        let Some(fs) = self.k.sig(self.st, &f.callee, &f.evidence) else {
            return Err(no_sig(&f.callee));
        };
        let f = &self.target_here(&s, &fs, f)?;
        let inst0 = self.instantiate(&s.logic, &fs.type_params, &fs.generic, f)?;
        self.closed_args(&s, &fs, f)?;
        need!(
            fs.needs.iter().zip(largs).all(|(q, a)| {
                !fs.closed.contains(&q.name)
                    || match a {
                        LArg::Term { t } => self.tm_closed(&s, t),
                    }
            }),
            Rule::AnyWitness,
            "the term for a Closed parameter is not closed"
        );
        need!(
            fs.intrinsic != Some(super::Intrinsic::Drop)
                || f.types.iter().all(|t| self.k.droppable(self.st, t)),
            Rule::CtxDrop,
            Cause::NoDrop,
            "no drop exists for the type"
        );
        // The proofs `us` are read in the state before the call. With none,
        // `apart_all` reads no state.
        let before = (!us.is_empty()).then(|| s.clone());
        if fs.instruction.is_none() {
            ordinary_args(args)?;
        }
        let named = fs
            .needs
            .iter()
            .any(|q| q.place.is_some() || q.form.is_some())
            .then(|| s.clone());
        let (s1, inst1, ws, used, held) = self.args(s, args, &fs.params, inst0)?;
        let (s2, inst2) = self.largs(&fs, s1, largs, inst1)?;
        if let Some(s) = named {
            self.pointers(&s, args, &fs, largs)?;
            self.forms(&s, args, &fs, largs)?;
        }
        // An instruction reads its inputs before it writes, so what it copies
        // may overlap what it changes (`asm.operand.order`).
        let apart = if fs.instruction.is_some() {
            &held
        } else {
            &used
        };
        self.apart_all(before.as_ref().unwrap_or(&s2), apart, us)?;
        Ok((fs, inst2, s2, ws, held))
    }

    /// `JumpArgsOk`.
    fn jump_args(
        &mut self,
        s: &State,
        mut inst: Inst,
        args: &[LArg],
        ps: &[(String, LogicalTy)],
    ) -> Chk<()> {
        let k = self.k;
        let mut args = args.iter();
        let mut ps = ps.iter();
        loop {
            match (args.next(), ps.next()) {
                (None, None) => return Ok(()),
                (Some(LArg::Term { t }), Some((y, a))) => {
                    let want = k.subst(self.st, &inst, a);
                    let t = self.term_here(s, t, &want)?;
                    if !k.has_type(self.st, &s.logic, &t, &want) {
                        let error = CoreError::new(
                            Rule::CheckJoin,
                            format!("the proof for {y} does not check"),
                        );
                        if k.proof_type(self.st, &s.logic, &want) {
                            return Err(error.because(Cause::JoinProof));
                        }
                        return Err(error);
                    }
                    inst = inst.bind(y, t);
                }
                _ => fail!(
                    Rule::CheckJoin,
                    "the arguments do not match the logical parameters"
                ),
            }
        }
    }

    /// `ListedWhole`.
    fn listed_whole(&mut self, s: &State, listed: &[Listed], mut inst: Inst) -> Chk<Inst> {
        for Listed {
            place: x,
            var: v,
            value,
        } in listed
        {
            match s.lookup(x) {
                Some(Local {
                    content: Content::Whole(t),
                    ..
                }) => {
                    if let Some(u) = value {
                        need!(
                            self.k.same(self.st, &s.logic, t, u),
                            Rule::CheckJoin,
                            "the content of {x} is not the value its variable is defined as"
                        );
                    }
                    inst = inst.bind(v, *t)
                }
                _ => fail!(Rule::CheckJoin, "the place {x} is not whole"),
            }
        }
        Ok(inst)
    }

    /// `Mergeable`.
    fn mergeable(&mut self, s: &State, x: &str) -> bool {
        match s.lookup(x) {
            Some(l) => l.access == Access::Owned && self.k.plain(self.st, &l.ty) && !s.holds_on(x),
            None => false,
        }
    }

    /// The unlisted locals of two states that differ, when the two have the
    /// same unlisted locals in the same order with the same types and
    /// accesses.
    fn differing(listed: &[Listed], s: &State, base: &State) -> Chk<Vec<String>> {
        fn unlisted<'a>(listed: &[Listed], st: &'a State) -> Vec<&'a (String, Local)> {
            st.locals
                .iter()
                .filter(|e| !listed.iter().any(|l| l.place == e.0))
                .collect()
        }
        let mine = unlisted(listed, s);
        let theirs = unlisted(listed, base);
        need!(
            mine.iter().map(|e| &e.0).eq(theirs.iter().map(|e| &e.0)),
            Rule::CheckJoin,
            "the locals in scope differ from those at the join point"
        );
        need!(
            mine.iter()
                .zip(&theirs)
                .all(|(a, b)| a.1.ty == b.1.ty && a.1.access == b.1.access),
            Rule::CheckJoin,
            "a local's type differs from that at the join point"
        );
        Ok(mine
            .iter()
            .zip(&theirs)
            .filter(|(a, b)| a.1.content != b.1.content)
            .map(|(a, _)| a.0.clone())
            .collect())
    }

    fn record_diffs(&mut self, j: &str, jump: Jump) {
        self.diffs.insert(0, (j.to_string(), jump));
    }

    /// The jumps recorded for `j`, which are then forgotten.
    fn take_jumps(&mut self, j: &str) -> Vec<Jump> {
        let (mine, rest): (Vec<_>, Vec<_>) = std::mem::take(&mut self.diffs)
            .into_iter()
            .partition(|e| e.0 == j);
        self.diffs = rest;
        mine.into_iter().map(|e| e.1).collect()
    }

    /// Put back the jumps of an enclosing join point of the same name.
    fn put_jumps(&mut self, j: &str, jumps: Vec<Jump>) {
        let mut put: Vec<(String, Jump)> = jumps.into_iter().map(|e| (j.to_string(), e)).collect();
        put.append(&mut self.diffs);
        self.diffs = put;
    }

    /// The locals that differ at some jump to `j` and do not keep one
    /// shape there, those moved-out at every jump to it, and those partly
    /// moved in one shape at every jump, with the shape; the jumps are then
    /// forgotten.
    fn take_diffs(&mut self, j: &str) -> (Vec<String>, Vec<String>, Vec<(String, Content)>) {
        let jumps = self.take_jumps(j);
        Self::diffs_of(&jumps)
    }

    /// [`Self::take_diffs`] of jumps already taken.
    fn diffs_of(jumps: &[Jump]) -> (Vec<String>, Vec<String>, Vec<(String, Content)>) {
        let d: Vec<String> = erase_dups(
            jumps
                .iter()
                .flat_map(|e| e.differ.iter().cloned())
                .collect(),
        );
        let moved = d
            .iter()
            .filter(|x| jumps.iter().all(|e| e.moved.contains(x)))
            .cloned()
            .collect();
        let shaped: Vec<(String, Content)> = d
            .iter()
            .filter_map(|x| {
                let c = lookup(&jumps.first()?.partly, x.as_str())?;
                jumps
                    .iter()
                    .all(|e| lookup(&e.partly, x.as_str()).is_some_and(|c2| c2.same_shape(c)))
                    .then(|| (x.clone(), c.clone()))
            })
            .collect();
        let d = d
            .into_iter()
            .filter(|x| !shaped.iter().any(|e| e.0 == *x))
            .collect();
        (d, moved, shaped)
    }

    /// `Arrives`, with the unavailable locals computed.
    fn arrives(&mut self, s: &State, j: &str, sig: &JoinSig, args: &[LArg]) -> Chk<()> {
        let inst = self.listed_whole(s, &sig.listed, Inst::default())?;
        let edge = match self.placeholder(&sig.params) {
            None => {
                self.jump_args(s, inst, args, &sig.params)?;
                None
            }
            Some((i, _)) => {
                let hole = match args.get(i) {
                    Some(LArg::Term { t }) => match self.st.tm_view(*t) {
                        View::Hole { id } => id,
                        _ => fail!(Rule::CheckJoin, "a jump passes its common facts explicitly"),
                    },
                    _ => fail!(
                        Rule::CheckJoin,
                        "a jump passes no hole for the common facts"
                    ),
                };
                let (args, params) = (without(args, i), without(&sig.params, i));
                self.jump_args(s, inst, &args, &params)?;
                let mut contents = vec![];
                for l in &sig.listed {
                    if let Some(Local {
                        content: Content::Whole(t),
                        ..
                    }) = s.lookup(&l.place)
                    {
                        contents.push((*t, l.var.clone()));
                    }
                }
                let edge = Edge {
                    hole,
                    logic: s.logic.clone(),
                    contents,
                };
                Some(edge)
            }
        };
        let d = Self::differing(&sig.listed, s, &sig.base)?;
        let moved: Vec<String> = s
            .locals
            .iter()
            .filter(|e| e.1.content == Content::Moved)
            .map(|e| e.0.clone())
            .collect();
        let partly: Vec<(String, Content)> = s
            .locals
            .iter()
            .filter(|e| d.contains(&e.0) && e.1.content.partly_moved())
            .map(|e| (e.0.clone(), e.1.content.clone()))
            .collect();
        need!(
            d.iter().all(|x| self.mergeable(&sig.base, x)
                || moved.contains(x)
                || partly.iter().any(|e| e.0 == *x)),
            Rule::CheckJoin,
            "a place differs from its state at the join point and is neither moved-out, partly moved, nor a plain unborrowed local"
        );
        need!(
            s.holds == sig.base.holds,
            Rule::CheckHoldExit,
            "the holds in force differ from those at the join point"
        );
        need!(
            sig.base.ptrs.iter().all(|e| s.ptrs.contains(e)),
            Rule::PlacePtr,
            "a variable whose pointer is named at the join point has ended"
        );
        self.record_diffs(
            j,
            Jump {
                differ: d,
                moved,
                partly,
                edge,
            },
        );
        Ok(())
    }

    /// The parameter a join point leaves for its common facts while
    /// filling (`elab.join.common`): one whose type is a bare hole, with
    /// that hole.
    fn placeholder(&self, ps: &[(String, LogicalTy)]) -> Option<(usize, u32)> {
        self.search?;
        ps.iter().enumerate().find_map(|(i, (_, a))| match a {
            LogicalTy::Ty { r#type } => match self.st.tm_view(*r#type) {
                View::Hole { id } => Some((i, id)),
                _ => None,
            },
            _ => None,
        })
    }

    /// The join point's listed places and parameters, with what its
    /// arrivals `jumps` share written for its placeholder
    /// (`elab.join.common`): elaboration finds the common facts and the
    /// listed variables every arrival leaves one value. Check scope and
    /// the proposed values here. Record the proposed proofs for checking
    /// at the corresponding jumps in the materialized body. `iteration` is
    /// [`CommonJoin::iteration`].
    fn common_params(
        &mut self,
        base: &State,
        listed: &[Listed],
        params: &[(String, LogicalTy)],
        jumps: &[Jump],
        iteration: &[&str],
    ) -> Chk<JoinShape> {
        let unchanged = || Ok((listed.to_vec(), params.to_vec()));
        let Some((i, hole)) = self.placeholder(params) else {
            return unchanged();
        };
        let Some(search) = self.search else {
            return unchanged();
        };
        let name = &params[i].0;
        let mut edges = vec![];
        for e in jumps {
            match &e.edge {
                Some(edge) => edges.push(edge),
                None => fail!(
                    Rule::CheckJoin,
                    "a jump leaves no hole for the common facts"
                ),
            }
        }
        let before: crate::intern::FxSet<&str> = base.logic.iter().map(|e| e.0.as_str()).collect();
        let scope: crate::intern::FxSet<&str> = before
            .iter()
            .copied()
            .chain(listed.iter().map(|e| e.var.as_str()))
            .chain(
                params
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, e)| e.0.as_str()),
            )
            .collect();
        // what the function's type parameters bring is in scope at every
        // join: the parameters, their bounds' associated types, and the
        // models of both
        let of_types = self.k.scope_context(self.st);
        let visible = |x: &str| scope.contains(x) || of_types.iter().any(|e| e.0 == x);
        let found = if edges.is_empty() {
            Common::default()
        } else {
            let typed = listed
                .iter()
                .filter_map(|l| {
                    let ty = &base.lookup(&l.place)?.ty;
                    Some((l.var.clone(), self.k.snap(self.st, ty)))
                })
                .collect();
            let join = CommonJoin {
                name,
                visible: &visible,
                iteration,
                listed: typed,
                edges: edges
                    .iter()
                    .map(|e| CommonEdge {
                        logic: &e.logic,
                        fresh: e
                            .logic
                            .iter()
                            .enumerate()
                            .filter(|(_, x)| !before.contains(x.0.as_str()))
                            .map(|(j, _)| j)
                            .collect(),
                        contents: &e.contents,
                    })
                    .collect(),
            };
            let context = SearchContext {
                hole: None,
                request: None,
                kernel: self.k,
                reads: &mut self.reads,
            };
            search.common(context, self.st, &join)
        };
        let k = self.k;
        let mut listed = listed.to_vec();
        let mut defined = vec![];
        for (v, t) in found.defined {
            let Some(l) = listed.iter_mut().find(|l| l.var == v && l.value.is_none()) else {
                fail!(
                    Rule::ElabHole,
                    "a value is found for {v}, which is not listed"
                )
            };
            // a value the kernel cannot type where the join stands defines
            // nothing (`Enters` would reject it): the variable stays free
            let Some(place) = base.lookup(&l.place) else {
                continue;
            };
            let a = k.snap(self.st, &place.ty);
            if !k.has_type(self.st, &base.logic, &t, &a) {
                continue;
            }
            need!(
                !t.any_var(self.st, &|x| !before.contains(x)),
                Rule::ElabHole,
                "the value found for {v} names what is not in scope at the join"
            );
            for edge in &edges {
                let Some((u, _)) = edge.contents.iter().find(|e| e.1 == v) else {
                    fail!(Rule::ElabHole, "an arrival leaves {v} no content")
                };
                need!(
                    k.same(self.st, &edge.logic, u, &t),
                    Rule::ElabHole,
                    "the value found for {v} is not its content at every arrival"
                );
            }
            l.value = Some(t);
            defined.push((v, t));
        }
        self.define(hole, defined);
        let mut facts = vec![];
        let mut proofs: Vec<Vec<Tm>> = vec![vec![]; edges.len()];
        for (n, (p, ps)) in found.facts.into_iter().enumerate() {
            let known = |x: &str| visible(x) || found_index(name, x).is_some_and(|m| m < n);
            need!(
                ps.len() == edges.len() && !p.any_var(self.st, &|x| !known(x)),
                Rule::ElabHole,
                "a common fact names what is not in scope after the join"
            );
            // Search needs the proposition for the continuation, but
            // never consumes the candidate jump proofs. Check them once
            // at the actual jumps in the search-free pass (check_recorded).
            for (out, proof) in proofs.iter_mut().zip(ps) {
                out.push(proof);
            }
            facts.push(p);
        }
        for (edge, ps) in edges.iter().zip(proofs) {
            self.splice(edge.hole, ps);
        }
        let mut out = params.to_vec();
        out.splice(
            i..=i,
            facts
                .iter()
                .enumerate()
                .map(|(n, p)| found_param(self.st, name, n, *p)),
        );
        self.splice(hole, facts);
        Ok((listed, out))
    }

    /// Record what a hole is spliced with; a later finding for the same
    /// hole (a loop body checked again) replaces it.
    fn splice(&mut self, hole: u32, ts: Vec<Tm>) {
        self.splices.retain(|e| e.0 != hole);
        self.splices.push((hole, ts));
    }

    /// Record the values found for a join point's listed variables, by its
    /// placeholder's hole; a later finding replaces it, as for `splice`.
    fn define(&mut self, hole: u32, vs: Vec<(String, Tm)>) {
        self.defines.retain(|e| e.0 != hole);
        if !vs.is_empty() {
            self.defines.push((hole, vs));
        }
    }

    /// `Enters`.
    fn enters(
        &mut self,
        base: &State,
        listed: &[Listed],
        params: &[(String, LogicalTy)],
        unavailable: &[String],
        moved: &[String],
        shaped: &[(String, Content)],
    ) -> Chk<State> {
        let k = self.k;
        let leaf_name = |x: &str, p: &[String]| format!("{x}.{}", p.join("."));
        let shaped: Vec<(String, Content)> = shaped
            .iter()
            .map(|e| {
                let mut name = |p: &[String]| var(self.st, &leaf_name(&e.0, p));
                (e.0.clone(), e.1.rename_leaves(&mut name, &mut vec![]))
            })
            .collect();
        let mut shape_vars: Vec<(String, LogicalTy)> = vec![];
        for e in &shaped {
            let mut paths = vec![];
            e.1.whole_paths(&Ty::Bool, &mut vec![], &mut paths);
            shape_vars.extend(
                paths
                    .into_iter()
                    .map(|(p, t)| (leaf_name(&e.0, &p), k.snap(self.st, &t))),
            );
        }
        need!(
            shaped.iter().all(|e| e.1.partly_moved()
                && !listed.iter().any(|l| l.place == e.0)
                && !unavailable.contains(&e.0)
                && base.lookup(&e.0).is_some()),
            Rule::CheckJoin,
            "a local partly moved at the jumps is listed, unavailable or not in scope"
        );
        let names: Vec<&String> = listed
            .iter()
            .map(|e| &e.var)
            .chain(shape_vars.iter().map(|e| &e.0))
            .chain(params.iter().map(|e| &e.0))
            .collect();
        need!(
            names
                .iter()
                .enumerate()
                .all(|(i, x)| !names[i + 1..].contains(x)),
            Rule::CheckJoin,
            "a variable or parameter of the join point is repeated"
        );
        need!(
            names.iter().all(|v| !base.has_name(v)),
            Rule::CheckJoin,
            "a variable of the join point is not fresh"
        );
        let mut typed = vec![];
        for Listed {
            place: x,
            var: v,
            value,
        } in listed
        {
            let Some(l) = base.lookup(x) else {
                fail!(Rule::CheckJoin, "no local {x}")
            };
            let a = k.snap(self.st, &l.ty);
            match value {
                None => typed.push((v.clone(), a)),
                Some(t) => {
                    need!(
                        k.has_type(self.st, &base.logic, t, &a),
                        Rule::CheckJoin,
                        "the value defining {v} is not of the type of {x} at the join point"
                    );
                    typed.push((
                        v.clone(),
                        LogicalTy::Defined {
                            r#type: std::sync::Arc::new(a),
                            value: *t,
                        },
                    ))
                }
            }
        }
        let is_listed = |x: &str| listed.iter().any(|e| e.place == x);
        let is_reset = |x: &str| is_listed(x) || shaped.iter().any(|e| e.0 == x);
        need!(
            unavailable
                .iter()
                .all(|x| (self.mergeable(base, x) || moved.contains(x)) && !is_listed(x)),
            Rule::CheckJoin,
            Cause::InconsistentMove,
            "a local that merges as unavailable is not plain and unborrowed, nor moved-out on every path"
        );
        let mut logic = base.logic.clone();
        logic.extend(typed);
        logic.extend(shape_vars);
        logic.extend(params.iter().cloned());
        Ok(State {
            locals: base
                .locals
                .iter()
                .map(|e| match listed.iter().find(|l| l.place == e.0) {
                    Some(l) => (
                        e.0.clone(),
                        Local {
                            content: Content::Whole(var(self.st, &l.var)),
                            ..e.1.clone()
                        },
                    ),
                    None if lookup(&shaped, e.0.as_str()).is_some() => (
                        e.0.clone(),
                        Local {
                            content: lookup(&shaped, e.0.as_str()).unwrap().clone(),
                            ..e.1.clone()
                        },
                    ),
                    None if unavailable.contains(&e.0) => (
                        e.0.clone(),
                        Local {
                            content: Content::Moved,
                            ..e.1.clone()
                        },
                    ),
                    None => e.clone(),
                })
                .collect(),
            holds: base.holds.clone(),
            logic,
            known: base
                .known
                .iter()
                .filter(|e| match &e.0.root {
                    Root::Loc(x) => !is_reset(x),
                    Root::Stat(_) => true,
                })
                .cloned()
                .collect(),
            payloads: base
                .payloads
                .iter()
                .filter(|e| match &e.0.root {
                    Root::Loc(x) => !is_reset(x),
                    Root::Stat(_) => true,
                })
                .cloned()
                .collect(),
            opened: base.opened.clone(),
            open_params: base.open_params.clone(),
            closed_vars: base.closed_vars.clone(),
            ptrs: base.ptrs.clone(),
            located: base.located.clone(),
        })
    }

    // -- Right-hand sides -----------------------------------------------------

    /// The result of an accessor as one term.
    fn result_term(&mut self, t: &Ty, ts: Vec<Tm>) -> Tm {
        match <[Tm; 1]>::try_from(ts) {
            Ok([t]) => t,
            Err(ts) => self.k.tuple(self.st, t, ts),
        }
    }

    /// `o by (t..)` at `ty` (`logic.transport`): `o`'s type and `ty` are
    /// one type but for their logical indices; each index that differs,
    /// in order, is equal by the next proof, which may be a hole. The
    /// value is `o`'s, cast along the proofs where its snapshot's type
    /// changes with them.
    fn transport(&mut self, s: State, o: &Operand, ty: &Ty, proofs: &[Tm]) -> Chk<(Ty, Tm, State)> {
        let k = self.k;
        let (t, w, s1) = self.operand(s, o)?;
        let (from, to) = (k.norm_ty(self.st, &t), k.norm_ty(self.st, ty));
        let (src, dst) = (indices_of(&from), indices_of(&to));
        need!(
            src.len() == dst.len() && with_indices(&from, &dst) == to,
            Rule::LogicTransport,
            "the types differ in more than their logical arguments"
        );
        let changed: Vec<usize> = (0..src.len()).filter(|&i| src[i] != dst[i]).collect();
        need!(
            changed.len() == proofs.len(),
            Rule::LogicTransport,
            "{} logical arguments change, and {} proofs are given",
            changed.len(),
            proofs.len()
        );
        let mut now = src;
        let mut value = w;
        let mut s2 = s1;
        let snap_from = k.snap(self.st, &from);
        let snap_to = k.snap(self.st, &to);
        let same = k.conv(self.st, &s2.logic, &snap_from, &snap_to);
        for (&i, proof) in changed.iter().zip(proofs) {
            let (a, b) = (now[i], dst[i]);
            let Some((a_ty, univ)) = k.type_of(self.st, &s2.logic, &a) else {
                fail!(Rule::LogicTransport, "a logical argument does not check")
            };
            let want = {
                let e = super::kernel::c(self.st, "Eq", &[univ]);
                LogicalTy::Ty {
                    r#type: super::kernel::apps(self.st, e, [a_ty, a, b]),
                }
            };
            let h = self.term_here(&s2, proof, &want)?;
            need!(
                k.has_type(self.st, &s2.logic, &h, &want),
                Rule::LogicTransport,
                Cause::BindingType,
                "a proof does not prove its logical arguments equal"
            );
            if !same {
                let names = self.fresh_names(&s2, 3)?;
                let (z, hz, x) = (&names[0], &names[1], &names[2]);
                let zv = var(self.st, z);
                let mut at = now.clone();
                at[i] = zv;
                let motive = k.snap(self.st, &with_indices(&from, &at));
                let cast = match k.cast(
                    self.st,
                    &s2.logic,
                    (a_ty, univ),
                    (a, b, h),
                    (z, hz),
                    &motive,
                    value,
                ) {
                    Ok(cast) => cast,
                    Err(e) => fail!(
                        Rule::LogicTransport,
                        "the value is not cast along the proof: {e}"
                    ),
                };
                let mut next = now.clone();
                next[i] = b;
                let at_b = k.snap(self.st, &with_indices(&from, &next));
                if let Err(e) = k.check(self.st, &s2.logic, &cast, &at_b) {
                    fail!(
                        Rule::LogicTransport,
                        "the value cast along the proof does not check: {e}"
                    )
                }
                s2 = s2.add_logic([(
                    x.clone(),
                    LogicalTy::Defined {
                        r#type: std::sync::Arc::new(at_b),
                        value: cast,
                    },
                )]);
                value = var(self.st, x);
            }
            now[i] = b;
        }
        Ok((ty.clone(), value, s2))
    }

    /// `RValOk`.
    fn rval(&mut self, s: State, dest: &Ty, r: &RVal) -> Chk<(Ty, Tm, State)> {
        let k = self.k;
        match r {
            RVal::Term { value } => {
                let Ty::Logical { ty } = dest else {
                    fail!(Rule::CheckAssign, "a term requires a logical destination")
                };
                let value = self.term_here(&s, value, ty)?;
                need!(
                    k.has_type(self.st, &s.logic, &value, ty),
                    Rule::CheckConstruct,
                    Cause::BindingType,
                    "the logical field does not check"
                );
                Ok((dest.clone(), value, s))
            }
            RVal::Use { o } => self.operand(s, o),
            RVal::Transport { o, ty, proofs } => self.transport(s, o, ty, proofs),
            RVal::Call {
                f,
                args,
                largs,
                binds,
                apart,
            } => {
                if k.sig(self.st, &f.callee, &f.evidence).is_none() {
                    return Err(no_sig(&f.callee));
                }
                let s = if k.scope_exit(self.st, &f.callee) {
                    // `RValOk.exitCall`: `f(&x, o)` for the hold `x` a scope
                    // was entered through, whichever permission `o` is.
                    let [
                        Arg::Shr {
                            p: Place::Loc { x },
                        }
                        | Arg::Mut {
                            p: Place::Loc { x },
                        },
                        Arg::Val { .. },
                    ] = args.as_slice()
                    else {
                        fail!(
                            Rule::CheckEnterPinned,
                            "exit is called with &x for the hold and a permission by value"
                        )
                    };
                    let Some(h) = s.holds.iter().find(|h| h.name == *x) else {
                        fail!(Rule::CheckEnterPinned, "{x} is not a hold")
                    };
                    need!(
                        h.entered && !h.exited && h.exit_fn.as_ref() == Some(f),
                        Rule::CheckEnterPinned,
                        "no scope is entered through this hold, or the function is not its exit"
                    );
                    let exclusive = h.own.is_some();
                    let Some(l) = s.lookup(x) else {
                        fail!(Rule::Ctx, "no local {x}")
                    };
                    let ty = l.ty.clone();
                    let mut exiting = s;
                    // What an exclusive scope lent may have been written
                    // meanwhile.
                    if exclusive {
                        exiting = self.rewritten(exiting, x, &ty)?.0;
                    }
                    // The entry ends with this call, which is checked like
                    // any other: that gives the permission its type.
                    for h in exiting.holds.iter_mut() {
                        if h.name == *x {
                            h.own = None;
                            h.exited = true;
                        }
                    }
                    exiting
                } else {
                    s
                };
                let (fs, inst, s2, ws, _) = self.passes(s, f, args, largs, apart)?;
                need!(
                    !self.k.scope_enter(self.st, &f.callee),
                    Rule::CheckEnter,
                    "a function implementing Scope::enter is called only by enter"
                );
                let FnResult::Owned { ty: r } = &fs.ret else {
                    fail!(Rule::CheckAccessor, "an accessor is called only by hold")
                };
                let s3 = self.writes_all(s2, &ws)?;
                // the logical results first, which the result's type may
                // name (`core.check.call`)
                let n = fs.results.min(fs.gives.len());
                let bn = n.min(binds.len());
                let (s3, inst) = self.gives(s3, inst, &binds[..bn], &fs.gives[..n])?;
                let res = self.fresh(&s3)?;
                let r = k.subst_ty(self.st, &inst, r);
                let s3 = s3.add_logic([(res.clone(), self.result_ty(&fs, &inst, &r))]);
                let v = var(self.st, &res);
                let (s4, _) =
                    self.gives(s3, inst.bind(&fs.result, v), &binds[bn..], &fs.gives[n..])?;
                // the names bound to results declared `Closed`
                let closed = binds
                    .iter()
                    .zip(&fs.gives)
                    .filter(|(_, g)| fs.closed.contains(&g.0))
                    .map(|(x, _)| x.clone());
                Ok((r, v, s4.close(closed)))
            }
            RVal::CallPtr { o, args } => {
                let (t, _, s1) = self.operand(s, o)?;
                let Ty::FnPtr { modes, params, ret } = t else {
                    fail!(
                        Rule::CheckCallPointer,
                        "the operand is not a function pointer"
                    )
                };
                need!(
                    modes.len() == params.len(),
                    Rule::CheckCallPointer,
                    "malformed function pointer type"
                );
                ordinary_args(args)?;
                let (s2, _, ws, used, _) =
                    self.args(s1, args, &pointer_params(&modes, &params), Inst::default())?;
                self.apart_all(&s2, &used, &[])?;
                let s3 = self.writes_all(s2, &ws)?;
                let res = self.fresh(&s3)?;
                let snap = k.snap(self.st, &ret);
                Ok((*ret, var(self.st, &res), s3.add_logic([(res, snap)])))
            }
            RVal::Struct {
                ty,
                fields: rf,
                logical: lf,
            } => {
                let Some(fs) = k.fields_of(self.st, ty) else {
                    fail!(Rule::SyntaxStatements, "not a struct type")
                };
                self.unsealed(
                    ty,
                    "the struct is sealed: it is built only in its own module",
                )?;
                need!(
                    fs.iter()
                        .filter(|e| !e.1.is_logical())
                        .map(|e| &e.0)
                        .eq(rf.iter().map(|e| &e.0)),
                    Rule::SyntaxStatements,
                    "the runtime fields given are not the struct's"
                );
                need!(
                    fs.iter()
                        .filter(|e| e.1.is_logical())
                        .map(|e| &e.0)
                        .eq(lf.iter().map(|e| &e.0)),
                    Rule::SyntaxStatements,
                    "the logical fields given are not the struct's"
                );
                let os: Vec<Operand> = rf.iter().map(|e| e.1.clone()).collect();
                let (types, terms, s1) = self.operands(s.clone(), &os)?;
                let mut values: Vec<(String, Tm)> =
                    rf.iter().map(|e| e.0.clone()).zip(terms).collect();
                // Each logical field's term, its holes filled where the
                // struct is built, at its type over the fields before it
                // (`elab.hole`).
                let mut lf_filled: Vec<(String, Tm)> = vec![];
                for (f, t) in lf {
                    let t = match lookup(&fs, f.as_str()) {
                        Some(Ty::Logical { ty: a }) => {
                            let inst = Inst::fields(values.iter().map(|(f, t)| (f, *t)));
                            let want = k.subst(self.st, &inst, a);
                            self.term_here(&s, t, &want)?
                        }
                        _ => *t,
                    };
                    values.push((f.clone(), t));
                    lf_filled.push((f.clone(), t));
                }
                let lf = &lf_filled;
                let inst = Inst::fields(values.iter().map(|(f, t)| (f, *t)));
                for (e, t) in rf.iter().zip(&types) {
                    let Some(u) = lookup(&fs, e.0.as_str()) else {
                        continue;
                    };
                    let w = k.subst_ty(self.st, &inst, u);
                    if k.conv_ty(self.st, &s.logic, t, &w) {
                        continue;
                    }
                    let mut error = CoreError::new(
                        Rule::SyntaxStatements,
                        "a field's operand has another type".to_string(),
                    );
                    // the same struct at other indices: which index of the
                    // field disagrees with the struct built, for the source
                    // diagnostic only
                    if let (
                        Ty::Named {
                            name: a,
                            args: xs,
                            indices: i,
                            ..
                        },
                        Ty::Named {
                            name: b,
                            args: ys,
                            indices: j,
                            ..
                        },
                    ) = (t, &w)
                        && a == b
                        && xs == ys
                        && let Some(at) = i.iter().zip(j).position(|(x, y)| x != y)
                    {
                        error = error.because(Cause::FieldIndex(Box::new(FieldIndex {
                            field: e.0.clone(),
                            permission: a.rsplit("::").next().unwrap_or(a).to_string(),
                            index: xs.len() + at,
                        })));
                    }
                    return Err(error);
                }
                need!(
                    lf.iter().all(|e| match lookup(&fs, e.0.as_str()) {
                        Some(Ty::Logical { ty: a }) => {
                            let w = k.subst(self.st, &inst, a);
                            k.has_type(self.st, &s.logic, &e.1, &w)
                        }
                        _ => true,
                    }),
                    Rule::CheckConstruct,
                    Cause::BindingType,
                    "a logical field's term does not check"
                );
                Ok((ty.clone(), k.struct_(self.st, ty, &values), s1))
            }
            RVal::Variant {
                ty,
                v,
                fields,
                logical,
            } => {
                need!(
                    *ty != Ty::Bool,
                    Rule::SyntaxStatements,
                    "a bool is a constant"
                );
                let Some(us) = self.payload_of(ty, v) else {
                    fail!(Rule::SyntaxStatements, "no variant {v}")
                };
                let (types, terms, s1) = self.operands(s.clone(), fields)?;
                let runtime: Vec<&Ty> = us.iter().filter(|u| !u.is_logical()).collect();
                let logic: Vec<&Ty> = us.iter().filter(|u| u.is_logical()).collect();
                need!(
                    types.len() == runtime.len()
                        && types
                            .iter()
                            .zip(&runtime)
                            .all(|(t, u)| k.conv_ty(self.st, &s.logic, t, u)),
                    Rule::SyntaxStatements,
                    "the payload's operands do not match the variant"
                );
                need!(
                    logical.len() == logic.len()
                        && logical.iter().zip(&logic).all(|(t, u)| match u {
                            Ty::Logical { ty: a } => k.has_type(self.st, &s.logic, t, a),
                            _ => false,
                        }),
                    Rule::SyntaxStatements,
                    "the payload's logical fields do not match the variant"
                );
                let e = k.enum_at(self.st, ty);
                let value = k.variant(self.st, e, v, merge_payload(&us, terms, logical));
                Ok((ty.clone(), value, s1))
            }
            RVal::Tuple { elems, ty, logical } => {
                let (types, ts, s1) = self.operands(s, elems)?;
                let Some(t) = ty else {
                    need!(
                        logical.is_empty(),
                        Rule::TypesTupleDependent,
                        "a tuple with logical components that does not give its type"
                    );
                    let t = Ty::tuple(types);
                    let v = k.tuple(self.st, &t, ts);
                    return Ok((t, v, s1));
                };
                // a dependent tuple (`types.tuple.dependent`): each component
                // at its type with the components before it in place of
                // their names, as a struct's fields
                let Ty::Tuple { elems: us, proofs } = t else {
                    fail!(Rule::TypesTupleDependent, "the type given is not a tuple")
                };
                let runtime = us.iter().filter(|u| !u.is_logical()).count();
                need!(
                    types.len() == runtime && logical.len() == us.len() - runtime,
                    Rule::TypesTupleDependent,
                    "the components differ in number from the tuple's"
                );
                let Some(fs) = k.fields_of(self.st, t) else {
                    fail!(Rule::TypesTupleDependent, "the type given is not a tuple")
                };
                // each component's type at the values before it; a hole in a
                // logical component is found there (`elab.hole`)
                let mut inst = Inst::default();
                let (mut runtime, mut logic) = (types.iter().zip(ts), logical.iter());
                // Compare the complete ordered list against the instantiated
                // types. A destination carrying the same list is no evidence
                // that a component can be omitted from the model.
                let mut remaining = proofs.iter();
                for (i, (f, u)) in fs.iter().enumerate() {
                    let w = k.subst_ty(self.st, &inst, u);
                    let v = match &w {
                        Ty::Logical { ty: a } => {
                            if k.proof_type(self.st, &s1.logic, a) {
                                need!(
                                    remaining.next() == Some(&i),
                                    Rule::TypesTupleDependent,
                                    "the proof at component {f} is not listed in order"
                                );
                            }
                            let Some(e) = logic.next() else {
                                fail!(Rule::TypesTupleDependent, "the component {f} is missing")
                            };
                            let e = self.term_here(&s1, e, a)?;
                            need!(
                                k.has_type(self.st, &s1.logic, &e, a),
                                Rule::TypesTupleDependent,
                                Cause::BindingType,
                                "the component {f}'s term does not check"
                            );
                            e
                        }
                        _ => {
                            let Some((v, e)) = runtime.next() else {
                                fail!(Rule::TypesTupleDependent, "the component {f} is missing")
                            };
                            self.require_type(&s1.logic, v, &w, Rule::TypesTupleDependent, || {
                                format!("the component {f}'s operand has another type")
                            })?;
                            e
                        }
                    };
                    inst.terms.push((field_name(f), v));
                }
                need!(
                    remaining.next().is_none(),
                    Rule::TypesTupleDependent,
                    "the tuple lists an extra proof position"
                );
                let values = inst.terms.into_iter().map(|e| e.1).collect();
                let v = k.tuple(self.st, t, values);
                Ok((t.clone(), v, s1))
            }
            RVal::Array { elem, elems } => {
                let (types, ts, s1) = self.operands(s, elems)?;
                need!(
                    types.iter().all(|t| k.conv_ty(self.st, &s1.logic, t, elem)),
                    Rule::SyntaxStatements,
                    "an element has another type"
                );
                Ok((
                    Ty::Array {
                        elem: Box::new(elem.clone()),
                        len: super::Len::Lit {
                            n: elems.len() as u64,
                        },
                    },
                    k.array(self.st, elem, &ts),
                    s1,
                ))
            }
            RVal::Repeated { o, n } => {
                let (t, v, s1) = self.operand(s, o)?;
                need!(
                    k.copy(self.st, &t) || *n == super::Len::Lit { n: 1 },
                    Rule::SyntaxStatements,
                    "[o; n] copies a value that is not Copy"
                );
                let v = k.repeated(self.st, &t, &v, n);
                Ok((
                    Ty::Array {
                        elem: Box::new(t),
                        len: n.clone(),
                    },
                    v,
                    s1,
                ))
            }
            RVal::Addr { q } => {
                need!(
                    s.ptrs.iter().any(|e| e.1 == *q),
                    Rule::RvalAddr,
                    "{q} is named for no place"
                );
                need!(
                    s.located.contains(q),
                    Rule::RvalAddr,
                    "{q} is named for a place with an index that is no value"
                );
                let q = var(self.st, q);
                let at = k.virtual_address(self.st, q);
                Ok((U64, at, s))
            }
            RVal::AddrOf { p } => {
                let (t, held, s) = self.operand(s, &Operand::Copy { p: p.clone() })?;
                let Some(at) = k.pointer_address(self.st, &t, held) else {
                    fail!(Rule::RvalAddr, "the address of a value that is no pointer")
                };
                Ok((U64, at, s))
            }
            RVal::Ptr { ty, p, q, h } => {
                let (t, held, _) = self.operand(s.clone(), &Operand::Copy { p: p.clone() })?;
                need!(
                    t == U64,
                    Rule::RvalPtr,
                    "a pointer from a register that holds no u64"
                );
                let want = k.snap(self.st, ty);
                let q = self.term_here(&s, q, &want)?;
                let Some(at) = k.pointer_address(self.st, ty, q) else {
                    fail!(Rule::RvalPtr, "a pointer of a type that is none")
                };
                need!(
                    k.has_type(self.st, &s.logic, &q, &want),
                    Rule::RvalPtr,
                    "the pointer named has another type"
                );
                let want = k.same_address(self.st, held, at);
                let h = self.term_here(&s, h, &want)?;
                need!(
                    k.has_type(self.st, &s.logic, &h, &want),
                    Rule::RvalPtr,
                    "the number is not shown to be the pointer's address"
                );
                Ok((ty.clone(), q, s))
            }
            RVal::Len { p } => {
                let (rp, t, c) = self.place(&s, p)?;
                let Content::Whole(w) = c else {
                    return Err(self.no_value(Rule::CheckLen, "the place is not whole", &t, &c));
                };
                let sized = match &t {
                    Ty::Array {
                        len: super::Len::Param { .. },
                        ..
                    } => true,
                    Ty::Array {
                        len: super::Len::Lit { n },
                        ..
                    } => u128::from(*n) < (1u128 << k.usize()),
                    _ => false,
                };
                need!(
                    t.unsized_() || sized,
                    Rule::CheckLen,
                    "not a slice, array of known size or text"
                );
                need!(
                    self.can_read(&s, &rp),
                    Rule::CheckHold,
                    "the place is held by &mut"
                );
                Ok((
                    Ty::Int {
                        width: k.usize(),
                        signed: false,
                        size: true,
                    },
                    k.len(self.st, &t, &w),
                    s,
                ))
            }
            RVal::Replace { p, o } => {
                let (u, v, s1) = self.operand(s, o)?;
                let (rp, t, c) = self.place(&s1, p)?;
                let Content::Whole(old) = c else {
                    return Err(self.no_value(
                        Rule::CheckReplace,
                        "the place is not whole",
                        &t,
                        &c,
                    ));
                };
                need!(!t.unsized_(), Rule::CheckReplace, "the place is unsized");
                need!(
                    !t.is_logical(),
                    Rule::CheckReplace,
                    "the place holds a permission or logical value"
                );
                need!(
                    self.can_write(&s1, &rp),
                    Rule::CheckHold,
                    "the place replaced is held, or is not exclusive"
                );
                self.require_type(&s1.logic, &u, &t, Rule::CheckReplace, || {
                    "the value has another type".into()
                })?;
                let s2 = self.writes(s1, &rp, Content::Whole(v))?;
                Ok((t, old, s2))
            }
            RVal::AnyMk {
                ty: t,
                witnesses: cs,
                logical: ts,
                evidence: evs,
                o,
            } => {
                let Ty::Any {
                    binders,
                    logicals: ls,
                    body,
                } = t
                else {
                    fail!(
                        Rule::AnyConstruct,
                        "the type built is not a trait value type"
                    )
                };
                need!(k.any_type(t), Rule::AnyType, "{ANY_TYPE}");
                need!(
                    cs.len() == binders.len() && ts.len() == ls.len(),
                    Rule::AnyConstruct,
                    "the witnesses differ in number from the binders"
                );
                let (u, _, s1) = self.operand(s.clone(), o)?;
                need!(
                    {
                        let w = super::any::any_at(self.st, cs, ts, body);
                        k.conv_ty(self.st, &s.logic, &u, &w)
                    },
                    Rule::AnyConstruct,
                    "the value is not of the body's type at the witnesses"
                );
                self.evidence_ok(binders, cs, ts, evs)?;
                self.witnesses_ok(&s, t, binders, ls, cs, ts)?;
                let x = self.fresh(&s1)?;
                let snap = k.snap(self.st, t);
                Ok((t.clone(), var(self.st, &x), s1.add_logic([(x, snap)])))
            }
        }
    }

    // -- Holds --------------------------------------------------------------

    /// `YieldedWhole`.
    fn yielded_whole(c: &Content) -> Chk<Vec<Tm>> {
        match c {
            Content::Whole(t) => Ok(vec![*t]),
            Content::Opened(fs, _) => fs
                .iter()
                .map(|e| match &e.2 {
                    Content::Whole(t) => Ok(*t),
                    _ => Err(CoreError::new(
                        Rule::CheckRelease,
                        "a yielded component is not whole",
                    )),
                })
                .collect(),
            Content::Moved | Content::AnyOpen(..) => {
                fail!(Rule::CheckRelease, "the yielded place is not whole")
            }
        }
    }

    /// `Releases`. The names `zs` are given for the hold of an accessor call.
    fn releases(&mut self, s: State, x: &str, zs: &[String]) -> Chk<State> {
        let Some(h) = s.holds.iter().find(|h| h.name == x).cloned() else {
            fail!(Rule::CheckRelease, "{x} is not a hold in force")
        };
        need!(
            !h.entered || h.exited,
            Rule::CheckEnterPinned,
            "the scope entered through the hold has not been exited"
        );
        need!(
            !s.holds_on(x),
            Rule::CheckRelease,
            "a hold derived from this one is in force"
        );
        let Some(l) = s.lookup(x).cloned() else {
            fail!(Rule::Ctx, "no local {x}")
        };
        match (&h.kind, h.held.as_slice()) {
            (HoldKind::Path, [(_, Mode::Shr)]) => {
                need!(
                    zs.is_empty(),
                    Rule::CheckRelease,
                    "the hold of a path binds nothing"
                );
                Ok(s.drop_hold(x))
            }
            (HoldKind::Path, [(rp, Mode::Mut)]) => {
                need!(
                    zs.is_empty(),
                    Rule::CheckRelease,
                    "the hold of a path binds nothing"
                );
                let Content::Whole(t) = l.content else {
                    fail!(
                        Rule::CheckRelease,
                        Cause::AliasIncomplete,
                        "the held place is not whole"
                    )
                };
                self.writes(s.drop_hold(x), rp, Content::Whole(t))
            }
            (
                HoldKind::Accessor {
                    inst,
                    finals,
                    writes,
                    result,
                },
                _,
            ) => {
                let ts = Self::yielded_whole(&l.content)?;
                let s1 = self.writes_all(s.drop_hold(x), writes)?;
                let inst = inst.bind(&final_name(result), self.result_term(&l.ty, ts));
                Ok(self.gives(s1, inst, zs, finals)?.0)
            }
            _ => fail!(Rule::CheckRelease, "malformed hold"),
        }
    }

    /// Fresh names for the `final` entries a hold binds at its release.
    /// Each call of `fresh` gives another name, so they are distinct.
    fn fresh_names(&mut self, s: &State, n: usize) -> Chk<Vec<String>> {
        (0..n).map(|_| self.fresh(s)).collect()
    }

    /// `Unwinds.close`: the open trait value at `p` is closed as `pack`
    /// closes it, when its payload is whole and no hold is on it.
    fn close_open(&mut self, s: &State, p: &Place) -> Chk<Option<State>> {
        let (rp, t, c) = self.place(s, p)?;
        let Content::AnyOpen(m, at_open, _, payload) = c else {
            return Ok(None);
        };
        let on_payload = rp.push(RProj::Any);
        if !matches!(*payload, Content::Whole(_))
            || m == Mode::Val
            || s.held().any(|e| on_payload.prefix_of(e.0))
        {
            return Ok(None);
        }
        let x = self.fresh(s)?;
        let now = if m == Mode::Shr {
            at_open
        } else {
            var(self.st, &x)
        };
        let s1 = self.writes(s.clone(), &rp, Content::Whole(now))?;
        let snap = self.k.snap(self.st, &t);
        Ok(Some(s1.add_logic([(x, snap)])))
    }

    /// Every open trait value that may be closed now is closed; closing
    /// one may make the place it is in closable (`closeOpens`).
    fn close_opens(&mut self, mut s: State) -> Chk<State> {
        let open_places = |s: &State| {
            let mut ps = vec![];
            for e in &s.locals {
                any_opens(&e.1.content, Place::Loc { x: e.0.clone() }, &mut ps);
            }
            ps
        };
        // each round closes one place or ends
        for _ in 0..open_places(&s).len() {
            let mut next = None;
            for p in open_places(&s) {
                next = self.close_open(&s, &p)?;
                if next.is_some() {
                    break;
                }
            }
            match next {
                Some(s1) => s = s1,
                None => break,
            }
        }
        Ok(s)
    }

    /// `Unwinds`: every hold in force is released, innermost first, and
    /// each trait value place left open is closed as soon as it may be.
    fn unwinds(&mut self, s: State) -> Chk<State> {
        let mut s = self.close_opens(s)?;
        let holds = s.holds.clone();
        for h in holds.iter().rev() {
            let zs = match &h.kind {
                HoldKind::Path => vec![],
                HoldKind::Accessor { finals, .. } => self.fresh_names(&s, finals.len())?,
            };
            let s1 = self.releases(s, &h.name, &zs)?;
            s = self.close_opens(s1)?;
        }
        Ok(s)
    }

    /// `Rooted`, with the holds the root goes through. `fuel` bounds the
    /// chain of holds.
    fn rooted(
        &mut self,
        sig: &FnSig,
        s: &State,
        fuel: usize,
        rp: &RPlace,
        ex: bool,
    ) -> Chk<Vec<String>> {
        if fuel == 0 {
            fail!(Rule::CheckAccessorDef, "the holds do not end in a root")
        }
        match &rp.root {
            Root::Stat(_) => {
                if ex {
                    fail!(Rule::CheckAccessorDef, "a static is not a &mut root")
                }
                Ok(vec![])
            }
            Root::Loc(x) => match s.holds.iter().find(|h| h.name == *x) {
                Some(h) => {
                    need!(
                        !ex || Self::exclusive(s, rp),
                        Rule::CheckAccessorDef,
                        "a &mut result needs a &mut root"
                    );
                    let mut out = vec![x.clone()];
                    for e in &h.held {
                        out.extend(self.rooted(sig, s, fuel - 1, &e.0, e.1 == Mode::Mut)?);
                    }
                    Ok(out)
                }
                None => match sig.params.iter().find(|q| q.0 == *x) {
                    Some((_, (m, _))) => {
                        need!(
                            *m != Mode::Val,
                            Rule::CheckAccessorDef,
                            Cause::LocalRoot,
                            "a local is not a root"
                        );
                        need!(
                            !ex || *m == Mode::Mut,
                            Rule::CheckAccessorDef,
                            "a &mut result needs a &mut root"
                        );
                        Ok(vec![])
                    }
                    None => fail!(
                        Rule::CheckAccessorDef,
                        Cause::LocalRoot,
                        "a local is not a root"
                    ),
                },
            },
        }
    }

    /// `Depended`: `p` is, or is a part of, a field that another field of
    /// its struct mentions, such as the fields a proof field relates. Any
    /// write to it the result's mode permits could break that field, and no
    /// signature form restores it yet (`fn.accessor.restore`).
    fn depended(&mut self, s: &State, p: &Place) -> Chk<bool> {
        match p {
            Place::Loc { .. } | Place::Stat { .. } => Ok(false),
            Place::Field { p: q, f } => {
                let (_, t, _) = self.place(s, q)?;
                let mentioned = self
                    .k
                    .fields_of(self.st, &t)
                    .is_some_and(|fs| fs.iter().any(|(_, u)| u.mentions(self.st, &field_name(f))));
                if mentioned {
                    Ok(true)
                } else {
                    self.depended(s, q)
                }
            }
            Place::Elem { p: q, .. }
            | Place::ElemAt { p: q, .. }
            | Place::Range { p: q, .. }
            | Place::Payload { p: q, .. }
            | Place::AnyPayload { p: q } => self.depended(s, q),
        }
    }

    /// Returned loans have no call-site "apart" arguments. A proof
    /// already in scope can witness the very same PlaceSep obligation.
    fn proven_apart(&mut self, s: &State, a: &RPlace, b: &RPlace) -> bool {
        let Some(Sep::Given(goal)) = self.place_sep(a, b) else {
            return false;
        };
        s.logic.iter().any(|(name, _)| {
            let proof = mk::var(self.st, name);
            self.k.has_type(self.st, &s.logic, &proof, &goal)
        })
    }

    fn adjacent_element(&mut self, s: &State, a: &RPlace, b: &RPlace) -> bool {
        // Both places have already checked their bounds. Conversion at
        // either endpoint proves i >= hi or i < lo on the same parent.
        match (a.path.split_last(), b.path.split_last()) {
            (Some((RProj::Elem(i), p)), Some((RProj::Range(lo, hi), q)))
            | (Some((RProj::Range(lo, hi), q)), Some((RProj::Elem(i), p)))
                if a.root == b.root && p == q =>
            {
                let succ = mk::c(self.st, "Nat.succ", &[]);
                let next = mk::app(self.st, succ, *i);
                self.k.same(self.st, &s.logic, i, hi) || self.k.same(self.st, &s.logic, &next, lo)
            }
            _ => false,
        }
    }

    /// `Yields`.
    #[allow(clippy::type_complexity)]
    fn yields(
        &mut self,
        sig: &FnSig,
        s: &State,
        ps: &[Place],
        cs: &[(bool, Ty)],
    ) -> Chk<(Vec<Tm>, Vec<(RPlace, bool)>, Vec<String>)> {
        let mut ts = vec![];
        let mut rps = vec![];
        let mut hs = vec![];
        let mut ps = ps.iter();
        let mut cs = cs.iter();
        loop {
            match (ps.next(), cs.next()) {
                (None, None) => return Ok((ts, rps, hs)),
                (Some(p), Some((ex, u))) => {
                    let (rp, t, c) = self.place(s, p)?;
                    let Content::Whole(w) = c else {
                        fail!(Rule::CheckAccessorPass, "a yielded place is not whole")
                    };
                    need!(
                        self.k.conv_ty(self.st, &s.logic, &t, u),
                        Rule::CheckAccessorPass,
                        "a yielded place has another type"
                    );
                    hs.extend(self.rooted(sig, s, s.holds.len() + 1, &rp, *ex)?);
                    if *ex {
                        need!(
                            !self.depended(s, p)?,
                            Rule::CheckAccessorDef,
                            Cause::DependentField,
                            "an exclusive yielded place is a field another field of its parent depends on"
                        );
                    }
                    need!(
                        s.opened.iter().all(|a| !t.mentions(self.st, &a.0)),
                        Rule::AnyExit,
                        "the type of a place returned from an open trait value mentions an opened name"
                    );
                    need!(
                        !*ex || match &rp.root {
                            Root::Loc(x) => s
                                .lookup(x)
                                .is_none_or(|l| !l.content.shared_open_on(&rp.path)),
                            Root::Stat(_) => true,
                        },
                        Rule::AnyExit,
                        "a place of a trait value opened with read access is returned by &mut"
                    );
                    // returning a place is a use of it, so not one against
                    // a hold in force
                    need!(
                        if *ex {
                            self.can_write(s, &rp)
                        } else {
                            self.can_read(s, &rp)
                        },
                        Rule::CheckHold,
                        Cause::HeldResult,
                        "a yielded place is held"
                    );
                    // coexisting yielded places, one of them exclusive,
                    // are apart
                    for (q, qex) in rps.clone() {
                        need!(
                            !(*ex || qex)
                                || !self.overlaps(&rp, &q)
                                || rp.adjacent_ranges(&q)
                                || self.adjacent_element(s, &rp, &q)
                                || self.proven_apart(s, &q, &rp)
                                || self.proven_apart(s, &rp, &q),
                            Rule::CheckAccessorDef,
                            Cause::OverlappingResults,
                            "an exclusive yielded place overlaps another"
                        );
                    }
                    ts.push(w);
                    rps.push((rp, *ex));
                }
                _ => fail!(
                    Rule::CheckAccessorPass,
                    "the places yielded differ in number from the result"
                ),
            }
        }
    }

    // -- Statements -----------------------------------------------------------

    /// `Discardable`.
    fn discardable(&mut self, t: &Ty, c: &Content) -> bool {
        match c {
            Content::Moved => true,
            Content::Whole(_) => self.k.plain(self.st, t),
            // with owned access, an open trait value whose payload is moved
            // out is moved-out (`core.any.exit`)
            Content::AnyOpen(m, _, _, c) => *m == Mode::Val && **c == Content::Moved,
            Content::Opened(fs, ob) => {
                // the `drop` of a type that has one takes the whole value
                // (`values.open.owned`)
                self.k.plain(self.st, t)
                    || (!*ob
                        && !self.k.has_drop_impl(t)
                        && fs.iter().all(|e| self.discardable(&e.1, &e.2)))
            }
        }
    }

    /// `DropSelf`.
    fn drop_self(&mut self, sig: &FnSig, s: &State) -> bool {
        if !sig.drop_def {
            return true;
        }
        let Some((x, _)) = sig.params.first() else {
            return false;
        };
        match s.lookup(x).map(|l| &l.content) {
            Some(Content::Whole(_)) => true,
            Some(Content::Opened(fs, _)) => fs.iter().all(|e| match &e.2 {
                Content::Moved => true,
                Content::Whole(_) => self.k.plain(self.st, &e.1) || self.k.droppable(self.st, &e.1),
                Content::Opened(..) | Content::AnyOpen(..) => false,
            }),
            _ => false,
        }
    }

    /// The end of a function: what `return` and `return places` share.
    fn leaves(&mut self, sig: &FnSig, s: &State, inst0: Inst, gs: &[LArg]) -> Chk<()> {
        let inst = self
            .listed_whole(
                s,
                &mut_params(sig),
                Inst {
                    types: vec![],
                    terms: vec![],
                    params: vec![],
                    evidence: vec![],
                },
            )
            .map_err(|e| e.because(Cause::IncompleteReturn))?;
        let mut terms = inst0.terms;
        terms.extend(inst.terms);
        self.jump_args(
            s,
            Inst {
                types: inst.types,
                terms,
                params: inst.params,
                evidence: vec![],
            },
            gs,
            &sig.gives,
        )
        .map_err(|e| {
            // A raw hole ID identifies the failed search. At a return the
            // guarantee gives the diagnostic its more specific context.
            if e.rule == Rule::ElabHole && matches!(e.cause, None | Some(Cause::Hole(_))) {
                e.because(Cause::ReturnGuarantee)
            } else {
                e
            }
        })?;
        Ok(())
    }

    /// The result type of a `return` with its logical results' terms
    /// substituted, and the gives with those terms checked once, holes
    /// filled (`core.check.logical-results`).
    fn logical_results(
        &mut self,
        sig: &FnSig,
        s: &State,
        r: &Ty,
        gives: &[LArg],
    ) -> Chk<(Ty, Vec<LArg>)> {
        let k = self.k;
        let n = sig.results;
        need!(
            n <= gives.len() && n <= sig.gives.len(),
            Rule::CheckReturn,
            "a logical result is not returned"
        );
        let mut inst = Inst::default();
        let mut out = Vec::with_capacity(gives.len());
        for (g, (y, a)) in gives.iter().zip(&sig.gives).take(n) {
            let LArg::Term { t } = g;
            let want = k.subst(self.st, &inst, a);
            let t = self.term_here(s, t, &want)?;
            inst = inst.bind(y, t);
            out.push(LArg::Term { t });
        }
        out.extend(gives[n..].iter().cloned());
        let r = if n == 0 {
            r.clone()
        } else {
            k.subst_ty(self.st, &inst, r)
        };
        Ok((r, out))
    }

    /// `Discardable`, for a place let go of here. A value declared
    /// `!Discard` that only had its fields moved out is still to be
    /// consumed, which is for the program to do.
    fn let_go(&mut self, t: &Ty, c: &Content, rule: Rule, what: &str) -> Chk<()> {
        fn owed(c: &Content) -> bool {
            matches!(c, Content::Opened(fs, ob) if *ob || fs.iter().any(|e| owed(&e.2)))
        }
        if self.discardable(t, c) {
            return Ok(());
        }
        let e = CoreError::new(rule, format!("{what} is neither moved-out nor plain"));
        Err(if owed(c) { e.because(Cause::NoDrop) } else { e })
    }

    fn locals_let_go(&mut self, s: &State, rule: Rule) -> Chk<()> {
        for (_, l) in &s.locals {
            if l.access == Access::Owned {
                self.let_go(&l.ty, &l.content, rule, "a local")?;
            }
        }
        Ok(())
    }

    /// `Checks`.
    /// `Checks`, over a chain of statements: each statement is checked by
    /// [`Self::step`], which gives the state and statement its rest is
    /// checked in, so a long chain does not deepen the stack. An error is
    /// located as the model's `inRest` locates it.
    pub fn check_stmt(&mut self, sig: &FnSig, j: Joins<'_>, s: State, st: &Stmt) -> Chk<()> {
        let (mut s, mut st, mut n) = (s, st, 0u32);
        loop {
            match self.step(sig, j, s, st) {
                Ok(Some((s1, rest))) => (s, st, n) = (s1, rest, n + 1),
                Ok(None) => return Ok(()),
                Err(e) => {
                    let mut e = e.here();
                    e.path[0] += n;
                    return Err(e);
                }
            }
        }
    }

    /// Initialize a pure logical field at its declared type, instantiated
    /// with the current contents of its siblings. Keep that type with the
    /// value so that pack can detect later changes to those siblings.
    fn init_term(&mut self, s: State, parent: &Place, field: &str, r: &RVal) -> Chk<State> {
        let (rp, record, content) = self.place(&s, parent)?;
        let Content::Opened(mut fields, obligation) = content else {
            fail!(Rule::CheckConstruct, "the struct is not open")
        };
        need!(
            self.can_write(&s, &rp),
            Rule::CheckHold,
            "the struct is held, or is not exclusive"
        );
        let Some((_, declared)) = self
            .k
            .fields_of(self.st, &record)
            .and_then(|fs| fs.into_iter().find(|(f, _)| f == field))
        else {
            fail!(Rule::CheckConstruct, "the struct has no such field")
        };
        let mut inst = Inst {
            types: vec![],
            terms: vec![],
            params: vec![],
            evidence: vec![],
        };
        for (name, _, c) in &fields {
            if let Content::Whole(t) = c {
                inst.terms.push((field_name(name), *t));
            } else {
                need!(
                    !declared.mentions(self.st, &field_name(name)),
                    Rule::CheckConstruct,
                    "a field needed by the logical initializer is not whole"
                );
            }
        }
        let expected = self.k.subst_ty(self.st, &inst, &declared);
        let (actual, value, s) = self.rval(s, &expected, r)?;
        let Some(slot) = fields.iter_mut().find(|e| e.0 == field) else {
            fail!(Rule::CheckConstruct, "the open struct has no such field")
        };
        slot.1 = actual;
        slot.2 = Content::Whole(value);
        self.writes(s, &rp, Content::Opened(fields, obligation))
    }

    /// One statement of `Checks`: `None` when the statement ends its chain,
    /// otherwise the state its rest is checked in, and the rest.
    fn step<'s>(
        &mut self,
        sig: &FnSig,
        j: Joins<'_>,
        s: State,
        st: &'s Stmt,
    ) -> Chk<Option<(State, &'s Stmt)>> {
        let k = self.k;
        match st {
            Stmt::Var { x, ty, rest } => {
                need!(
                    !s.has_name(x),
                    Rule::SyntaxStatements,
                    "the name {x} is not fresh"
                );
                need!(
                    !ty.unsized_(),
                    Rule::CtxUnsized,
                    "a local of an unsized type"
                );
                let s = s.add_local(
                    x.clone(),
                    Local {
                        ty: ty.clone(),
                        access: Access::Owned,
                        content: Content::Moved,
                    },
                );
                Ok(Some((s, rest)))
            }
            Stmt::Assign { p, r, rest } => {
                let (rp, t, c) = self.place(&s, p)?;
                let Content::Moved = c else {
                    fail!(Rule::CheckAssign, "the place is not moved-out")
                };
                need!(
                    self.can_write(&s, &rp),
                    Rule::CheckHold,
                    "the place assigned is held, or is not exclusive"
                );
                need!(
                    !t.is_logical() || matches!((p, r), (Place::Field { .. }, RVal::Term { .. })),
                    Rule::CheckPut,
                    "a place of permission type is not assigned"
                );
                if let (Place::Field { p: q, f }, RVal::Term { .. }) = (p, r)
                    && t.is_logical()
                {
                    return Ok(Some((self.init_term(s, q, f, r)?, rest)));
                }
                let (t2, v, s1) = self.rval(s, &t, r)?;
                self.require_type(&s1.logic, &t2, &t, Rule::CheckAssign, || {
                    "the value has another type".into()
                })?;
                let s2 = self.writes(s1, &rp, Content::Whole(v))?;
                Ok(Some((s2, rest)))
            }
            Stmt::LetE { x, ty, value, rest } => {
                need!(
                    !s.has_name(x),
                    Rule::SyntaxStatements,
                    "the name {x} is not fresh"
                );
                let ty = self.stated_here(&s, ty, value)?;
                let ty = self.ty_here(&s, &ty)?;
                let value = self.term_here(&s, value, &ty)?;
                need!(
                    k.has_type(self.st, &s.logic, &value, &ty),
                    Rule::SyntaxTerms,
                    Cause::BindingType,
                    "the term bound to {x} does not check"
                );
                // `core.ctx`: the entry keeps its value, as a primitive's
                // result does.
                let ty = LogicalTy::Defined {
                    r#type: std::sync::Arc::new(ty),
                    value,
                };
                let s = s.add_logic([(x.clone(), ty)]);
                Ok(Some((s, rest)))
            }
            Stmt::Unpack { p, rest } => {
                let (rp, t, c) = self.place(&s, p)?;
                let Some(fs) = k.fields_of(self.st, &t) else {
                    fail!(Rule::CheckUnpack, "not a struct")
                };
                self.unsealed(&t, OPENED_SEALED)
                    .map_err(|e| e.because(Cause::SealedOpen))?;
                if !self.can_write(&s, &rp) {
                    let error =
                        CoreError::new(Rule::CheckHold, "the place is held, or is not exclusive");
                    // opening a place a shared parameter or alias names is
                    // moving out of it, as at a move
                    if let Root::Loc(x) = &rp.root
                        && s.lookup(x).is_some_and(|l| l.access == Access::Lent(false))
                    {
                        return Err(error.because(Cause::MoveFromShared));
                    }
                    return Err(error);
                }
                let opened = match c {
                    Content::Whole(w) => self.opened_whole(&w, &t, &fs),
                    Content::Moved => Content::Opened(
                        fs.into_iter().map(|e| (e.0, e.1, Content::Moved)).collect(),
                        false,
                    ),
                    Content::Opened(..) => fail!(Rule::CheckUnpack, "the place is already open"),
                    Content::AnyOpen(..) => {
                        fail!(Rule::CheckUnpack, "the place is an open trait value")
                    }
                };
                let s1 = self.writes(s, &rp, opened)?;
                Ok(Some((s1, rest)))
            }
            Stmt::Destruct { p, rest } => {
                let (rp, t, c) = self.place(&s, p)?;
                let Content::Whole(w) = c else {
                    return Err(self.no_value(
                        Rule::CheckDestruct,
                        "the place is not whole",
                        &t,
                        &c,
                    ));
                };
                let Some(fs) = k.fields_of(self.st, &t) else {
                    fail!(Rule::CheckDestruct, "not a struct")
                };
                self.unsealed(&t, OPENED_SEALED)?;
                let owned = match &rp.root {
                    Root::Loc(x) => s.lookup(x).is_some_and(|l| l.access == Access::Owned),
                    Root::Stat(_) => false,
                };
                need!(owned, Rule::CheckDestruct, "the struct is not owned");
                need!(
                    self.can_write(&s, &rp),
                    Rule::CheckHold,
                    "the place is held"
                );
                let sib = self.siblings(&w, fs.iter().map(|e| &e.0));
                let opened = Content::Opened(
                    fs.iter()
                        .map(|e| {
                            (
                                e.0.clone(),
                                k.subst_ty(self.st, &sib, &e.1),
                                Content::Whole(k.part(self.st, &w, &RProj::Field(e.0.clone()))),
                            )
                        })
                        .collect(),
                    false,
                );
                let s1 = self.writes(s, &rp, opened)?;
                Ok(Some((s1, rest)))
            }
            Stmt::Pack { p, proofs, rest } => {
                let (rp, t, c) = self.place(&s, p)?;
                if let Content::AnyOpen(m, at_open, _, payload) = c {
                    // `core.any.close`
                    need!(
                        proofs.is_empty(),
                        Rule::AnyClose,
                        "pack of a trait value takes no proofs"
                    );
                    need!(
                        matches!(*payload, Content::Whole(_)),
                        Rule::AnyClose,
                        "the payload is not whole"
                    );
                    let on_payload = rp.push(RProj::Any);
                    need!(
                        s.held().all(|e| !on_payload.prefix_of(e.0)),
                        Rule::AnyClose,
                        "a hold on the payload is in force"
                    );
                    let x = self.fresh(&s)?;
                    let now = if m == Mode::Shr {
                        at_open
                    } else {
                        var(self.st, &x)
                    };
                    let s1 = self.writes(s, &rp, Content::Whole(now))?;
                    return Ok(Some((s1.add_logic([(x, k.snap(self.st, &t))]), rest)));
                }
                let Content::Opened(cs, _) = c else {
                    fail!(Rule::CheckPack, "the place is not open")
                };
                let Some(fs) = k.fields_of(self.st, &t) else {
                    fail!(Rule::CheckPack, "not a struct")
                };
                need!(
                    cs.iter().map(|e| &e.0).eq(fs.iter().map(|e| &e.0)),
                    Rule::CheckPack,
                    "the open fields are not the struct's"
                );
                let mut values = vec![];
                for e in &cs {
                    match &e.2 {
                        Content::Whole(v) => values.push((e.0.clone(), *v)),
                        _ => fail!(Rule::CheckPack, "the field {} is not whole", e.0),
                    }
                }
                let inst = Inst::fields(values.iter().map(|(f, t)| (f, *t)));
                // A field put saves the permission's actual type. At pack,
                // compare it at the final sibling values with the same
                // logical conversion as a put into a permission local.
                for ((_, actual, _), (_, declared)) in cs.iter().zip(&fs) {
                    let expected = k.subst_ty(self.st, &inst, declared);
                    let actual = k.norm_ty(self.st, actual);
                    let expected = k.norm_ty(self.st, &expected);
                    if actual == expected {
                        continue;
                    }
                    fail!(
                        Rule::CheckPack,
                        "a field's type is not its declared type at the fields' values"
                    );
                }
                need!(
                    self.can_write(&s, &rp),
                    Rule::CheckHold,
                    "the place is held, or is not exclusive"
                );
                let v = k.struct_(self.st, &t, &values);
                let s1 = self.writes(s, &rp, Content::Whole(v))?;
                Ok(Some((s1, rest)))
            }
            Stmt::OpenAny {
                p,
                ty: t,
                types: names,
                logicals: lnames,
                body,
            } => {
                let (rp, at, c) = self.place(&s, p)?;
                let Content::Whole(w) = c else {
                    fail!(Rule::AnyOpen, "the place is not whole")
                };
                need!(
                    k.conv_ty(self.st, &s.logic, &at, t),
                    Rule::AnyOpen,
                    "the place is not of the type the open writes"
                );
                let Ty::Any {
                    binders,
                    logicals: ls,
                    body: body_ty,
                } = t
                else {
                    fail!(Rule::AnyOpen, "the place is not a trait value")
                };
                need!(
                    matches!(rp.root, Root::Loc(_))
                        && rp
                            .path
                            .iter()
                            .all(|j| matches!(j, RProj::Any | RProj::Field(_))),
                    Rule::AnyOpen,
                    "an element, a range, a payload of a variant or a static is not opened; hold it by & first"
                );
                need!(
                    names.len() == binders.len() && lnames.len() == ls.len(),
                    Rule::AnyOpen,
                    "the names differ in number from the binders"
                );
                let e = self.fresh(&s)?;
                let bound: Vec<&String> = names.iter().chain(lnames).collect();
                let distinct = std::iter::once(&e)
                    .chain(bound.iter().copied())
                    .enumerate()
                    .all(|(i, y)| !bound.iter().skip(i).any(|z| *z == y));
                need!(
                    distinct
                        && bound.iter().all(|y| {
                            !s.has_name(y)
                                && !s.open_params.contains(y)
                                && !s.opened.iter().any(|o| o.0 == **y)
                        }),
                    Rule::AnyOpen,
                    "the names an open binds are not fresh"
                );
                let owned = match &rp.root {
                    Root::Loc(x) => s.lookup(x).is_some_and(|l| l.access == Access::Owned),
                    Root::Stat(_) => false,
                };
                let m = if self.can_write(&s, &rp) {
                    if owned { Mode::Val } else { Mode::Mut }
                } else if self.can_read(&s, &rp) {
                    Mode::Shr
                } else {
                    fail!(Rule::CheckHold, "the place is held by &mut")
                };
                let cs: Vec<Ty> = names
                    .iter()
                    .map(|x| Ty::Param { name: x.clone() })
                    .collect();
                let ts: Vec<Tm> = lnames.iter().map(|x| var(self.st, x)).collect();
                need!(
                    names.iter().zip(binders).all(|(x, b)| {
                        let me = Ty::Param { name: x.clone() };
                        super::any::bounds_at(self.st, &cs, &ts, &b.0)
                            .iter()
                            .all(|bound| k.meets(self.st, &me, bound))
                    }),
                    Rule::AnyOpen,
                    "the declarations do not give an opened type its binder's bounds"
                );
                let u = super::any::any_at(self.st, &cs, &ts, body_ty);
                let snap = k.snap(self.st, &u);
                let payload = Content::Whole(var(self.st, &e));
                let s1 = self
                    .writes(s, &rp, Content::AnyOpen(m, w, u, Box::new(payload)))?
                    .add_logic([(e, snap)]);
                // `openedState`
                let mut s1 = s1;
                for (x, b) in names.iter().zip(binders) {
                    s1.logic.extend({
                        let bs = super::any::bounds_at(self.st, &cs, &ts, &b.0);
                        k.type_var_context(self.st, x, bs)
                    });
                }
                let terms: Vec<(String, Tm)> = ts
                    .iter()
                    .enumerate()
                    .map(|(j, t)| (super::any_logical(0, j), *t))
                    .collect();
                s1.logic.extend(
                    lnames
                        .iter()
                        .zip(ls)
                        .map(|(x, a)| (x.clone(), a.subst(self.st, &terms))),
                );
                s1.opened
                    .extend(bound.iter().map(|x| ((*x).clone(), t.clone())));
                self.check_stmt(sig, j, s1, body)
                    .map_err(|e| e.here().child(0))
                    .map(|()| None)
            }
            Stmt::Case { o, h, arms } => {
                let (t, v, s1) = self.operand(s.clone(), o)?;
                let Some(vs) = k.variants(self.st, &t) else {
                    fail!(Rule::CheckCase, "not an enum or a bool")
                };
                need!(
                    arms.iter().map(|a| &a.0).eq(vs.iter().map(|e| &e.0)),
                    Rule::CheckCase,
                    "the arms are not the variants"
                );
                need!(!s.has_name(h), Rule::CheckCase, "the name {h} is not fresh");
                let e = k.enum_at(self.st, &t);
                for (i, (variant, (binds, body))) in arms.iter().enumerate() {
                    let Some(us) = lookup(&vs, variant.as_str()) else {
                        fail!(Rule::CheckCase, "no such variant")
                    };
                    let payload: Vec<&Ty> = us.iter().filter(|u| !u.is_logical()).collect();
                    let listed: &[String] = binds.as_deref().unwrap_or(&[]);
                    let fresh = listed
                        .iter()
                        .enumerate()
                        .all(|(i, x)| !listed[i + 1..].contains(x))
                        && !listed.contains(h)
                        && listed.iter().all(|x| !s1.has_name(x));
                    need!(
                        binds.is_none() || (listed.len() == payload.len() && fresh),
                        Rule::CheckCase,
                        "the names an arm binds are not fresh, or differ in number from the payload"
                    );
                    let ys = payload_names(h, us.len());
                    need!(
                        ys.iter().all(|y| !s.has_name(y) && !listed.contains(y)),
                        Rule::CheckCase,
                        "the payload names of {h} are not fresh"
                    );
                    let arm = self.arm_state(&s, &s1, e, &v, h, variant, us, binds.as_deref());
                    self.check_stmt(sig, j, arm, body)
                        .map_err(|e| e.here().child(i as u32))?;
                }
                Ok(None)
            }
            Stmt::SelectVal {
                o,
                v: variant,
                proof,
                h,
                binds,
                rest,
            } => {
                let (t, v, s1) = self.operand(s.clone(), o)?;
                let Some(vs) = k.union(self.st, &t) else {
                    fail!(Rule::CheckSelect, "not a union")
                };
                let Some(us) = lookup(&vs, variant.as_str()).cloned() else {
                    fail!(Rule::CheckSelect, "no variant {variant}")
                };
                let a = k.is_variant(self.st, &t, &v, variant);
                let proof = self.term_here(&s, proof, &a)?;
                need!(
                    k.has_type(self.st, &s.logic, &proof, &a),
                    Rule::CheckSelect,
                    "the proof does not fix the variant"
                );
                need!(
                    !s.has_name(h),
                    Rule::CheckSelect,
                    "the name {h} is not fresh"
                );
                let payload = us.iter().filter(|u| !u.is_logical()).count();
                let fresh = binds
                    .iter()
                    .enumerate()
                    .all(|(i, x)| !binds[i + 1..].contains(x))
                    && !binds.contains(h)
                    && binds.iter().all(|x| !s1.has_name(x));
                need!(
                    binds.len() == payload && fresh,
                    Rule::CheckSelect,
                    "the names select binds are not fresh, or differ in number from the payload"
                );
                need!(
                    payload_names(h, us.len())
                        .iter()
                        .all(|y| !s.has_name(y) && !binds.contains(y)),
                    Rule::CheckSelect,
                    "the payload names of {h} are not fresh"
                );
                let e = k.enum_at(self.st, &t);
                let s2 = self.arm_state(&s, &s1, e, &v, h, variant, &us, Some(binds));
                Ok(Some((s2, rest)))
            }
            Stmt::CasePlace {
                exclusive,
                p,
                h,
                arms,
            } => {
                let (rp, t, c) = self.place(&s, p)?;
                let Content::Whole(v) = c else {
                    return Err(self.no_value(Rule::CheckCase, "the place is not whole", &t, &c));
                };
                let Some(vs) = k.variants(self.st, &t) else {
                    fail!(Rule::CheckCase, "not an enum or a bool")
                };
                need!(
                    arms.iter().map(|a| &a.0).eq(vs.iter().map(|e| &e.0)),
                    Rule::CheckCase,
                    "the arms are not the variants"
                );
                need!(!s.has_name(h), Rule::CheckCase, "the name {h} is not fresh");
                let allowed = if *exclusive {
                    self.can_write(&s, &rp)
                } else {
                    self.can_read(&s, &rp)
                };
                need!(allowed, Rule::CheckHold, "the place is held");
                let e = k.enum_at(self.st, &t);
                for (i, (variant, body)) in arms.iter().enumerate() {
                    let Some(us) = lookup(&vs, variant.as_str()) else {
                        fail!(Rule::CheckCase, "no such variant")
                    };
                    let ys = payload_names(h, us.len());
                    need!(
                        ys.iter().all(|y| !s.has_name(y)),
                        Rule::CheckCase,
                        "the payload names of {h} are not fresh"
                    );
                    let arm = self.in_variant(s.clone(), rp.clone(), e, &v, h, variant, us);
                    self.check_stmt(sig, j, arm, body)
                        .map_err(|e| e.here().child(i as u32))?;
                }
                Ok(None)
            }
            Stmt::Address { q, h, p, rest } => Ok(Some((self.address(s, q, h, p)?, rest))),
            Stmt::Select {
                p,
                v,
                proof,
                h,
                rest,
            } => {
                let (rp, t, c) = self.place(&s, p)?;
                let Content::Whole(w) = c else {
                    return Err(self.no_value(Rule::CheckSelect, "the place is not whole", &t, &c));
                };
                let Some(vs) = k.union(self.st, &t) else {
                    fail!(Rule::CheckSelect, "not a union")
                };
                let Some(us) = lookup(&vs, v.as_str()) else {
                    fail!(Rule::CheckSelect, "no variant {v}")
                };
                let a = k.is_variant(self.st, &t, &w, v);
                let proof = self.term_here(&s, proof, &a)?;
                need!(
                    k.has_type(self.st, &s.logic, &proof, &a),
                    Rule::CheckSelect,
                    "the proof does not fix the variant"
                );
                need!(
                    !s.has_name(h),
                    Rule::CheckSelect,
                    "the name {h} is not fresh"
                );
                need!(
                    payload_names(h, us.len()).iter().all(|y| !s.has_name(y)),
                    Rule::CheckSelect,
                    "the payload names of {h} are not fresh"
                );
                let e = k.enum_at(self.st, &t);
                Ok(Some((self.in_variant(s, rp, e, &w, h, v, us), rest)))
            }
            Stmt::Join {
                j: name,
                listed,
                params,
                body,
                rest,
            } => {
                let outer = self.take_jumps(name);
                let params = &self.params_here(&s, listed, params)?;
                let js = JoinSig {
                    listed: listed.clone(),
                    params: params.clone(),
                    base: s.clone(),
                };
                self.check_stmt(sig, Joins::Cons(name, &js, &j), s.clone(), rest)
                    .map_err(|e| e.here().child(1))?;
                let jumps = self.take_jumps(name);
                let (u, moved, shaped) = Self::diffs_of(&jumps);
                self.put_jumps(name, outer);
                let (listed, params) = &self.common_params(&s, listed, params, &jumps, &[])?;
                let sb = self.enters(&s, listed, params, &u, &moved, &shaped)?;
                self.check_stmt(sig, j, sb, body)
                    .map_err(|e| e.here().child(0))
                    .map(|()| None)
            }
            Stmt::Jump { j: name, args } => {
                let Some(js) = j.lookup(name) else {
                    fail!(Rule::CheckJoin, "no join point {name}")
                };
                self.arrives(&s, name, js, args).map(|()| None)
            }
            Stmt::Loop {
                l,
                listed,
                params,
                inits,
                exit_listed,
                exit_params,
                body,
                rest,
            } => {
                let exit_name = format!("{l}.exit");
                let params = &self.params_here(&s, listed, params)?;
                let exit_params = &self.params_here(&s, exit_listed, exit_params)?;
                let head = JoinSig {
                    listed: listed.clone(),
                    params: params.clone(),
                    base: s.clone(),
                };
                let exit = JoinSig {
                    listed: exit_listed.clone(),
                    params: exit_params.clone(),
                    base: s.clone(),
                };
                let outer_head = self.take_jumps(l);
                let outer_exit = self.take_jumps(&exit_name);
                self.arrives(&s, l, &head, inits)?;
                self.take_diffs(l);
                let saved = self.diffs.clone();
                let mut u: Vec<String> = vec![];
                let mut stable = false;
                for _ in 0..=s.locals.len() {
                    if stable {
                        break;
                    }
                    self.diffs = saved.clone();
                    // No local is moved-out on every arrival at the head
                    // that is not moved-out before the loop.
                    let sb = self.enters(&s, listed, params, &u, &[], &[])?;
                    let inner_exit = Joins::Cons(&exit_name, &exit, &j);
                    self.check_stmt(sig, Joins::Cons(l, &head, &inner_exit), sb, body)
                        .map_err(|e| e.here().child(0))?;
                    // The head takes no shapes either: a partly moved local
                    // merges as unavailable there (`core.check.loop`).
                    let (mut d, _, sh) = self.take_diffs(l);
                    d.extend(sh.into_iter().map(|e| e.0));
                    if d.iter().all(|x| u.contains(x)) {
                        stable = true;
                    } else {
                        u.extend(d);
                        u = erase_dups(u);
                    }
                }
                need!(
                    stable,
                    Rule::CheckLoop,
                    "the locals unavailable at the loop head do not settle"
                );
                // A loop's exit takes no shapes: a partly moved local there
                // merges as the plain rule says (`core.check.loop`).
                let exits = self.take_jumps(&exit_name);
                let (mut ue, moved_e, shaped_e) = Self::diffs_of(&exits);
                ue.extend(shaped_e.into_iter().map(|e| e.0));
                self.put_jumps(l, outer_head);
                self.put_jumps(&exit_name, outer_exit);
                let iteration: Vec<&str> = listed.iter().map(|l| l.var.as_str()).collect();
                let (exit_listed, exit_params) =
                    &self.common_params(&s, exit_listed, exit_params, &exits, &iteration)?;
                let sa = self.enters(&s, exit_listed, exit_params, &ue, &moved_e, &[])?;
                self.check_stmt(sig, j, sa, rest)
                    .map_err(|e| e.here().child(1))
                    .map(|()| None)
            }
            Stmt::Continue { l, args } => {
                let Some(js) = j.lookup(l) else {
                    fail!(Rule::CheckLoop, "no loop {l}")
                };
                self.arrives(&s, l, js, args).map(|()| None)
            }
            Stmt::Break { l, args } => {
                let exit_name = format!("{l}.exit");
                let Some(js) = j.lookup(&exit_name) else {
                    fail!(Rule::CheckLoop, "no loop {l}")
                };
                self.arrives(&s, &exit_name, js, args).map(|()| None)
            }
            Stmt::Ret { o, gives } => {
                let FnResult::Owned { ty: r } = &sig.ret else {
                    fail!(Rule::CheckReturn, "an accessor returns places")
                };
                let (t, v, s1) = self.operand(s, o)?;
                // the logical results come first, and the result's type
                // names them (`core.check.logical-results`)
                let (r, gives) = self.logical_results(sig, &s1, r, gives)?;
                self.require_type(&s1.logic, &t, &r, Rule::CheckReturn, || {
                    "the result has another type".into()
                })?;
                let gives = &gives[..];
                need!(
                    s1.locals.iter().all(|e| !e.1.content.has_any_open()),
                    Rule::AnyExit,
                    "a trait value is still open at a return; pack it first"
                );
                self.locals_let_go(&s1, Rule::CheckReturn)?;
                need!(
                    self.drop_self(sig, &s1),
                    Rule::CheckDropDef,
                    "self is neither whole nor open with droppable fields"
                );
                need!(
                    s1.holds.is_empty(),
                    Rule::CheckHoldExit,
                    "a hold is in force at a return"
                );
                need!(
                    self.closed_gives(&s1, &sig.closed, gives, &sig.gives),
                    Rule::AnyWitness,
                    "the term returned for a Closed result is not closed"
                );
                let inst0 = Inst {
                    types: vec![],
                    terms: vec![(sig.result.clone(), v)],
                    params: vec![],
                    evidence: vec![],
                };
                self.leaves(sig, &s1, inst0, gives).map(|()| None)
            }
            Stmt::RetPlaces { ps, gives } => {
                let FnResult::Places { components: cs } = &sig.ret else {
                    fail!(Rule::CheckReturn, "return places is only for an accessor")
                };
                let (ts, rps, hs) = self.yields(sig, &s, ps, cs)?;
                need!(
                    s.holds.iter().all(|h| hs.contains(&h.name)),
                    Rule::CheckHoldExit,
                    "a hold is in force that the yielded places are not rooted in"
                );
                need!(
                    s.locals
                        .iter()
                        .all(|e| e.1.access != Access::Owned || !e.1.content.has_any_open()),
                    Rule::AnyExit,
                    "an owned trait value is still open at a return; pack it first"
                );
                self.locals_let_go(&s, Rule::CheckReturn)?;
                let fvs = self.fresh_names(&s, cs.len())?;
                let s0 = s.clone().add_logic(
                    fvs.iter()
                        .zip(cs)
                        .map(|(x, c)| (x.clone(), k.snap(self.st, &c.1))),
                );
                let ws: Vec<(RPlace, Tm)> = rps
                    .iter()
                    .zip(&fvs)
                    .filter(|e| e.0.1)
                    .map(|e| (e.0.0.clone(), var(self.st, e.1)))
                    .collect();
                let s1 = self.writes_all(s0, &ws)?;
                // The one part a release may not write back is a field
                // another field of its parent depends on.
                let s2 = self.unwinds(s1).map_err(|e| {
                    if e.rule == Rule::CheckCallPart {
                        e.because(Cause::DependentField)
                    } else {
                        e
                    }
                })?;
                need!(
                    s2.locals.iter().all(|e| !e.1.content.has_any_open()),
                    Rule::AnyExit,
                    "a trait value left open at a return is not whole when the returned holds are released"
                );
                need!(
                    self.closed_gives(&s2, &sig.closed, gives, &sig.gives),
                    Rule::AnyWitness,
                    "the term returned for a Closed result is not closed"
                );
                let finals: Vec<Tm> = rps
                    .iter()
                    .zip(ts.iter().zip(&fvs))
                    .map(|(rp, (t, fv))| if rp.1 { var(self.st, fv) } else { *t })
                    .collect();
                // Resolve release binders only during elaboration. The
                // resulting Core term mentions the very same fresh variables
                // used in writes_all, and is checked again without holes.
                let mut evidence = std::borrow::Cow::Borrowed(gives);
                if self.search.is_some() && !gives.is_empty() {
                    let mutable: Vec<_> = finals
                        .iter()
                        .zip(&rps)
                        .filter_map(|(v, rp)| rp.1.then_some(*v))
                        .collect();
                    for LArg::Term { t } in evidence.to_mut() {
                        let mut values = Vec::new();
                        for (id, name) in t.holes(self.st) {
                            if let Some(i) =
                                name.as_deref().and_then(|x| x.strip_prefix("$release"))
                            {
                                let Some(v) = i.parse::<usize>().ok().and_then(|j| mutable.get(j))
                                else {
                                    fail!(
                                        Rule::CheckReturn,
                                        "no mutable result for this release binder"
                                    )
                                };
                                values.push((id, *v));
                            }
                        }
                        if !values.is_empty() {
                            *t = t.fill(self.st, &values);
                            self.fills.extend(values);
                        }
                    }
                }
                let tuple_ty = Ty::tuple(cs.iter().map(|c| c.1.clone()).collect());
                let inst0 = Inst {
                    types: vec![],
                    terms: vec![
                        (final_name(&sig.result), self.result_term(&tuple_ty, finals)),
                        (sig.result.clone(), self.result_term(&tuple_ty, ts)),
                    ],
                    params: vec![],
                    evidence: vec![],
                };
                self.leaves(sig, &s2, inst0, &evidence).map(|()| None)
            }
            Stmt::Absurd { t } => {
                let f = k.false_prop(self.st);
                let t = self.term_here(&s, t, &f)?;
                need!(
                    k.has_type(self.st, &s.logic, &t, &f),
                    Rule::CheckAbsurd,
                    "the term does not prove False"
                );
                Ok(None)
            }
            Stmt::EndE { x, rest } => {
                let Some(l) = s.lookup(x) else {
                    fail!(Rule::CheckEnd, "no local {x}")
                };
                need!(
                    l.access == Access::Owned,
                    Rule::CheckEnd,
                    "{x} is not an owned local"
                );
                self.let_go(&l.ty, &l.content, Rule::CheckEnd, x)?;
                need!(!s.holds_on(x), Rule::CheckEnd, "a hold is in force on {x}");
                Ok(Some((s.remove_local(x), rest)))
            }
            Stmt::Labels { points, rest } => {
                let mut names: Vec<&String> = points.iter().map(|(l, _)| &l.name).collect();
                names.sort_unstable();
                need!(
                    names.windows(2).all(|w| w[0] != w[1]),
                    Rule::AsmLabel,
                    "two labels of a group have one name"
                );
                let outer: Vec<Vec<Jump>> = points
                    .iter()
                    .map(|(l, _)| self.take_jumps(&l.name))
                    .collect();
                let mut sigs = vec![];
                // a local that is gone and could not merge as unavailable
                // has to be moved-out on every way in
                let mut moved: Vec<Vec<String>> = vec![];
                for (l, _) in points {
                    let sig = JoinSig {
                        listed: l.listed.clone(),
                        params: self.params_here(&s, &l.listed, &l.params)?,
                        base: s.clone(),
                    };
                    sigs.push((l.name.clone(), sig));
                    let gone = l.gone.iter().filter(|x| !self.mergeable(&s, x));
                    moved.push(gone.cloned().collect());
                }
                let inner = Joins::Group(&sigs, &j);
                self.check_stmt(sig, inner, s.clone(), rest)
                    .map_err(|e| e.here().child(0))?;
                for (i, ((l, body), (_, js))) in points.iter().zip(&sigs).enumerate() {
                    let sb = self.enters(&s, &js.listed, &js.params, &l.gone, &moved[i], &[])?;
                    self.check_stmt(sig, inner, sb, body)
                        .map_err(|e| e.here().child(i as u32 + 1))?;
                }
                for ((l, _), moved) in points.iter().zip(&moved) {
                    for way in self.take_jumps(&l.name) {
                        need!(
                            way.differ.iter().all(|x| l.gone.contains(x)),
                            Rule::CheckJoin,
                            "a place changed on the way to {} is not listed there",
                            l.name
                        );
                        need!(
                            moved.iter().all(|x| way.moved.contains(x)),
                            Rule::CheckJoin,
                            "a place that is gone at {} is not moved-out on every way in",
                            l.name
                        );
                    }
                }
                for ((l, _), jumps) in points.iter().zip(outer) {
                    self.put_jumps(&l.name, jumps);
                }
                Ok(None)
            }
            Stmt::Branch { r, h, taken, rest } => {
                let (t, v, s1) = self.rval(s, &Ty::Bool, r)?;
                need!(
                    k.conv_ty(self.st, &s1.logic, &t, &Ty::Bool),
                    Rule::AsmJump,
                    "the result of a conditional jump is not a bool"
                );
                need!(!s1.has_name(h), Rule::AsmJump, "the name {h} is not fresh");
                let mut way = |jumps: &str| {
                    let e = k.enum_at(self.st, &Ty::Bool);
                    s1.clone()
                        .add_logic(arm_facts(k, self.st, e, &v, h, jumps, &[]))
                };
                let (yes, no) = (way("true"), way("false"));
                self.check_stmt(sig, j, yes, taken)
                    .map_err(|e| e.here().child(0))?;
                Ok(Some((no, rest)))
            }
            Stmt::Goto { r, taken } => {
                let (t, _, s1) = self.rval(s, &Ty::Never, r)?;
                need!(
                    k.conv_ty(self.st, &s1.logic, &t, &Ty::Never),
                    Rule::AsmJump,
                    "the result of an unconditional jump is not `!`"
                );
                self.check_stmt(sig, j, s1, taken)
                    .map_err(|e| e.here().child(0))
                    .map(|()| None)
            }
            // what may stand in asm code, and where a block may start and
            // end, is `asm::asm_code`'s to say
            Stmt::Asm {
                inputs, new, rest, ..
            } => {
                need!(
                    inputs.iter().all(|x| s
                        .lookup(x)
                        .is_some_and(|l| matches!(l.content, Content::Whole(_)))),
                    Rule::AsmInput,
                    "an input of a block has no value"
                );
                let mut fresh = vec![];
                for (y, w) in new.iter().zip(self.fresh_names(&s, new.len())?) {
                    let Some(l) = s.lookup(y) else {
                        fail!(Rule::Ctx, "no local {y}")
                    };
                    need!(
                        l.access == Access::Owned && matches!(l.content, Content::Moved),
                        Rule::AsmReg,
                        "a register that is no input of a block has a value before it"
                    );
                    let ty = k.snap(self.st, &l.ty);
                    fresh.push((y, w, ty));
                }
                let mut s1 = s.add_logic(fresh.iter().map(|(_, w, ty)| (w.clone(), ty.clone())));
                for (y, w, _) in &fresh {
                    let value = mk::var(self.st, w);
                    s1 = self.writes(
                        s1,
                        &RPlace::root(Root::Loc((*y).clone())),
                        Content::Whole(value),
                    )?;
                }
                Ok(Some((s1, rest)))
            }
            Stmt::EndAsm { gone, rest } => {
                let mut s = s;
                for x in gone {
                    let Some(l) = s.lookup(x).cloned() else {
                        fail!(Rule::Ctx, "no local {x}")
                    };
                    need!(
                        l.access == Access::Owned,
                        Rule::AsmBlock,
                        "a register that ends with a block is not plain"
                    );
                    self.let_go(&l.ty, &l.content, Rule::AsmBlock, x)?;
                    let place = RPlace::root(Root::Loc(x.clone()));
                    need!(
                        self.can_write(&s, &place),
                        Rule::CheckHold,
                        "a register that ends with a block is held"
                    );
                    s = self.writes(s, &place, Content::Moved)?;
                }
                Ok(Some((s, rest)))
            }
            Stmt::Clear { p, rest } => {
                let (rp, t, c) = self.place(&s, p)?;
                need!(
                    rp.clearable(),
                    Rule::CheckClear,
                    "the place is not a local or a field of one"
                );
                self.let_go(&t, &c, Rule::CheckClear, "the place")?;
                need!(
                    self.can_write(&s, &rp),
                    Rule::CheckHold,
                    "the place is held, or is not exclusive"
                );
                let s1 = self.writes(s, &rp, Content::Moved)?;
                Ok(Some((s1, rest)))
            }
            Stmt::Bind { x, p, rest } => {
                need!(
                    !s.has_name(x),
                    Rule::SyntaxStatements,
                    "the name {x} is not fresh"
                );
                let (rp, t, c) = self.place(&s, p)?;
                need!(
                    self.can_read(&s, &rp),
                    Rule::CheckHold,
                    "the place is held exclusively"
                );
                let a = match t {
                    Ty::Logical { ty: a } => a,
                    _ => fail!(Rule::CheckBind, "the place does not hold a logical value"),
                };
                let Content::Whole(value) = c else {
                    fail!(Rule::CheckBind, "the place is moved-out or open")
                };
                // `core.ctx`: the entry keeps the place's value, which a
                // logical value shares, so the place stays as it was
                let ty = LogicalTy::Defined {
                    r#type: std::sync::Arc::new(a),
                    value,
                };
                let s = s.add_logic([(x.clone(), ty)]);
                Ok(Some((s, rest)))
            }
            Stmt::Hold {
                x,
                exclusive,
                p,
                apart,
                rest,
            } => {
                let (rp, t, c) = self.place(&s, p)?;
                let Content::Whole(v) = c else {
                    return Err(self.no_value(Rule::CheckHold, "the place is not whole", &t, &c));
                };
                need!(
                    !*exclusive || !matches!(rp.root, Root::Stat(_)),
                    Rule::CheckStatic,
                    "a static is not held by &mut"
                );
                need!(
                    !*exclusive || Self::exclusive(&s, &rp),
                    Rule::CheckHold,
                    "a &mut hold of a place that is not exclusive"
                );
                let left = self.apart_from(&s, (&rp, mode_of(*exclusive)), s.held(), apart)?;
                need!(
                    left.is_empty(),
                    Rule::CheckApart,
                    "a proof is given for no pair"
                );
                need!(!s.has_name(x), Rule::CheckHold, "the name {x} is not fresh");
                let mut s1 = s;
                s1.locals.push((
                    x.clone(),
                    Local {
                        ty: t,
                        access: Access::Lent(*exclusive),
                        content: Content::Whole(v),
                    },
                ));
                s1.holds
                    .push(Hold::new(x.clone(), vec![(rp, mode_of(*exclusive))]));
                Ok(Some((s1, rest)))
            }
            Stmt::HoldCall {
                x,
                f,
                args,
                largs,
                binds,
                apart,
                rest,
            } => {
                let (fs, inst, s2, ws, used) = self.passes(s, f, args, largs, apart)?;
                need!(
                    !self.k.scope_enter(self.st, &f.callee)
                        && !self.k.scope_exit(self.st, &f.callee),
                    Rule::CheckEnter,
                    "a scope function is not called as an accessor"
                );
                let FnResult::Places { components: cs } = &fs.ret else {
                    fail!(Rule::CheckAccessor, "the function does not yield places")
                };
                need!(
                    !cs.is_empty(),
                    Rule::CheckAccessor,
                    "the accessor yields no place"
                );
                need!(
                    !s2.has_name(x),
                    Rule::CheckAccessor,
                    "the name {x} is not fresh"
                );
                let es = self.fresh_names(&s2, cs.len())?;
                need!(!es.contains(x), Rule::Ctx, "the name {x} is taken");
                let snaps: Vec<(String, LogicalTy)> = es
                    .iter()
                    .zip(cs)
                    .map(|(e, c)| {
                        let u = k.subst_ty(self.st, &inst, &c.1);
                        (e.clone(), k.snap(self.st, &u))
                    })
                    .collect();
                let s2b = s2.add_logic(snaps);
                let ty = self.yielded_local(&inst, cs, &es).ty;
                let vs = es.iter().map(|e| var(self.st, e)).collect();
                let result = self.result_term(&ty, vs);
                let (finals, plain): (Vec<_>, Vec<_>) = fs
                    .gives
                    .iter()
                    .cloned()
                    .partition(|g| k.mentions_final(self.st, &g.1));
                let (mut s3, inst2) =
                    self.gives(s2b, inst.bind(&fs.result, result), binds, &plain)?;
                need!(
                    !binds.contains(x),
                    Rule::CheckAccessor,
                    "the name {x} is bound twice"
                );
                s3.locals
                    .push((x.clone(), self.yielded_local(&inst, cs, &es)));
                s3.holds.push(Hold {
                    held: used.into_iter().filter(|e| e.1 != Mode::Val).collect(),
                    kind: HoldKind::Accessor {
                        inst: inst2,
                        finals,
                        writes: ws,
                        result: fs.result.clone(),
                    },
                    ..Hold::new(x.clone(), vec![])
                });
                Ok(Some((s3, rest)))
            }
            Stmt::Release { x, binds, rest } => {
                let s1 = self.releases(s, x, binds)?;
                Ok(Some((s1, rest)))
            }
            Stmt::Enter {
                v,
                f,
                x,
                key,
                facts,
                rest,
            } => {
                let Some(fs) = k.sig(self.st, &f.callee, &f.evidence) else {
                    fail!(Rule::CheckEnter, "no such function")
                };
                need!(
                    k.scope_enter(self.st, &f.callee),
                    Rule::CheckEnter,
                    "the function does not implement Scope::enter"
                );
                need!(
                    fs.results == 1,
                    Rule::CheckEnter,
                    "enter returns one logical key"
                );
                let inst0 = self.instantiate(&s.logic, &fs.type_params, &fs.generic, f)?;
                self.closed_args(&s, &fs, f)?;
                let Some(h) = s.holds.iter().find(|h| h.name == *x) else {
                    fail!(Rule::CheckEnter, "{x} is not bound by a hold")
                };
                need!(!h.entered, Rule::CheckEnter, "the hold was entered before");
                let Some(l) = s.lookup(x) else {
                    fail!(Rule::Ctx, "no local {x}")
                };
                let exclusive = matches!(fs.params.as_slice(), [(_, (Mode::Mut, _))]);
                need!(
                    l.access == Access::Lent(exclusive),
                    Rule::CheckEnter,
                    "the hold is not of the mode enter takes"
                );
                let Content::Whole(t) = &l.content else {
                    fail!(Rule::CheckEnter, "the held place is not whole")
                };
                let [(this, (Mode::Shr | Mode::Mut, p))] = fs.params.as_slice() else {
                    fail!(Rule::CheckEnter, "enter takes &self alone")
                };
                need!(
                    {
                        let w = k.subst_ty(self.st, &inst0, p);
                        k.conv_ty(self.st, &s.logic, &l.ty, &w)
                    },
                    Rule::CheckEnter,
                    "the held place has another type"
                );
                let own = RPlace::root(Root::Loc(x.clone()));
                need!(
                    if exclusive {
                        self.can_write(&s, &own)
                    } else {
                        self.can_read(&s, &own)
                    },
                    Rule::CheckHold,
                    "the place {x} entered is itself held"
                );
                need!(
                    fs.needs.is_empty(),
                    Rule::CheckEnter,
                    "enter has a needs block"
                );
                let FnResult::Owned { ty: r } = &fs.ret else {
                    fail!(Rule::CheckEnter, "enter yields places")
                };
                let n = fs.gives.len().min(1);
                let mut inst0 = inst0.bind(this, *t);
                let mut held = s.clone();
                // `enter(&mut self)` may write the place it holds
                if exclusive {
                    let ty = l.ty.clone();
                    let (s1, w) = self.rewritten(held, x, &ty)?;
                    held = s1;
                    inst0 = inst0.bind(&final_name(this), w);
                }
                let (mut s0, inst) =
                    self.gives(held, inst0, std::slice::from_ref(key), &fs.gives[..n])?;
                need!(
                    !s0.has_name(v),
                    Rule::CheckEnter,
                    "the name {v} is not fresh"
                );
                let r = k.subst_ty(self.st, &inst, r);
                let inst = inst.bind(&fs.result, var(self.st, v));
                s0.locals.push((
                    v.clone(),
                    Local {
                        ty: r.clone(),
                        access: Access::Owned,
                        content: Content::Whole(var(self.st, v)),
                    },
                ));
                s0.logic.push((v.clone(), k.snap(self.st, &r)));
                let (mut s1, _) = self.gives(s0, inst, facts, &fs.gives[n..])?;
                let key_tm = var(self.st, key);
                let Some(target) = k.exit_of(f, key_tm) else {
                    fail!(Rule::CheckEnterPinned, "the implementation names no exit")
                };
                for h in s1.holds.iter_mut() {
                    if h.name == *x {
                        h.entered = true;
                        h.exit_fn = Some(target.clone());
                        h.own = exclusive.then(|| own.clone());
                    }
                }
                Ok(Some((s1, rest)))
            }
        }
    }

    /// The held place `x`, of type `ty`, after a function that takes it by
    /// `&mut` may have written it: its content is a new variable
    /// (`State.rewritten`, `core.check.enter.exclusive`).
    fn rewritten(&mut self, mut s: State, x: &str, ty: &Ty) -> Chk<(State, Tm)> {
        let w = self.fresh(&s)?;
        s.logic.push((w.clone(), self.k.snap(self.st, ty)));
        let w = var(self.st, &w);
        Ok((s.set_content(x, Content::Whole(w)), w))
    }

    /// The name a hold of an accessor call binds.
    fn yielded_local(&mut self, inst: &Inst, cs: &[(bool, Ty)], es: &[String]) -> Local {
        let k = self.k;
        match (cs, es) {
            ([(ex, t)], [e]) => Local {
                ty: k.subst_ty(self.st, inst, t),
                access: Access::Lent(*ex),
                content: Content::Whole(var(self.st, e)),
            },
            _ => Local {
                ty: Ty::tuple(cs.iter().map(|c| k.subst_ty(self.st, inst, &c.1)).collect()),
                access: Access::Yielded(cs.iter().map(|c| c.0).collect()),
                content: Content::Opened(
                    cs.iter()
                        .zip(es)
                        .enumerate()
                        .map(|(i, (c, e))| {
                            (
                                i.to_string(),
                                k.subst_ty(self.st, inst, &c.1),
                                Content::Whole(var(self.st, e)),
                            )
                        })
                        .collect(),
                    false,
                ),
            },
        }
    }
}

/// `FnChecks`.
pub fn check_fn(k: &Kernel<'_>, st: &mut Store, sig: &FnSig, body: &Stmt) -> Chk<()> {
    check_fn_with(k, st, sig, body, None).map(|_| ())
}

/// `check_fn`, filling the body's holes and current values where they
/// stand when elaboration's `search` is given (`elab.hole`): what each id
/// resolved to after checking the resulting body without search.
pub fn check_fn_with<'k>(
    k: &'k Kernel<'_>,
    st: &mut Store,
    sig: &FnSig,
    body: &Stmt,
    search: Option<&'k dyn Search>,
) -> Chk<Vec<(u32, Tm)>> {
    check_recorded(k, st, sig, body, search).map(|r| r.fills.terms)
}

fn check_recorded<'k>(
    k: &'k Kernel<'_>,
    st: &mut Store,
    sig: &FnSig,
    body: &Stmt,
    search: Option<&'k dyn Search>,
) -> Chk<BodyResult> {
    let mut result = check_pass(k, st, sig, body, search)?;
    if !result.fills.is_empty() {
        // Search checks each proposed proof in its local context. Only
        // checking the materialized body also validates the substitution
        // across occurrences, including join parameters and jump arguments.
        // Do this before a worker publishes solutions for session reuse.
        let mut filled = body.clone();
        result.fills.apply(st, k.snaps(), &mut filled);
        let checked = check_pass(k, st, sig, &filled, None)?;
        // The job's signature log already spans both passes. A search can
        // consult statics that the explicit proof no longer mentions.
        for index in checked.reads.statics {
            if !result.reads.statics.contains(&index) {
                result.reads.statics.push(index);
            }
        }
    }
    Ok(result)
}

fn check_pass<'k>(
    k: &'k Kernel<'_>,
    st: &mut Store,
    sig: &FnSig,
    body: &Stmt,
    search: Option<&'k dyn Search>,
) -> Chk<BodyResult> {
    if sig.erased {
        erase::erased_sig(k, st, sig)?;
        erase::erased_body(k, st, body)?;
    }
    asm::asm_code(k, st, body)?;
    let entry = entry_state(k, st, sig);
    let logic = entry.logic.clone();
    let mut c = Checker::new(k, st);
    c.module = sig.module.clone();
    c.search = search;
    c.pointers_named(&entry).map_err(|e| e.here())?;
    if let Err(mut e) = c.check_stmt(sig, Joins::Nil, entry, body) {
        // every kernel check under an entry context the kernel cannot
        // take fails; name the entry, so the error points at its cause
        if let Some((x, why)) = k.context_error(c.st, &logic) {
            e.detail = format!("{} (the context entry {x} does not check: {why})", e.detail);
        }
        return Err(e.here());
    }
    Ok(BodyResult {
        fills: BodyFills {
            terms: c.fills,
            splices: c.splices,
            defines: c.defines,
        },
        reads: c.reads,
    })
}

/// Two types of the same form that differ, if at all, in logical indices.
fn apart_from_indices(a: &Ty, b: &Ty) -> bool {
    let all = |xs: &[Ty], ys: &[Ty]| {
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| apart_from_indices(x, y))
    };
    match (a, b) {
        (
            Ty::Named { name, args, .. },
            Ty::Named {
                name: n, args: ys, ..
            },
        ) => name == n && all(args, ys),
        (
            Ty::Assoc {
                r#trait,
                name,
                args,
                ..
            },
            Ty::Assoc {
                r#trait: t,
                name: n,
                args: ys,
                ..
            },
        ) => r#trait == t && name == n && all(args, ys),
        (Ty::Tuple { elems, .. }, Ty::Tuple { elems: ys, .. }) => all(elems, ys),
        _ => a == b,
    }
}

/// The state a function body is checked from (`FnChecks`).
fn entry_logic(k: &Kernel<'_>, st: &mut Store, sig: &FnSig) -> Vec<(String, LogicalTy)> {
    let mut logic = sig.generic.clone();
    logic.extend(sig.params.iter().map(|q| (q.0.clone(), k.snap(st, &q.1.1))));
    logic.extend(sig.needs.iter().map(|q| (q.name.clone(), q.ty.clone())));
    logic
}

fn entry_state(k: &Kernel<'_>, st: &mut Store, sig: &FnSig) -> State {
    let logic = entry_logic(k, st, sig);
    // the pointers that the signature names, each with its place
    let ptrs: Vec<(RPlace, String)> = (sig.needs.iter())
        .filter_map(|q| {
            let (x, w) = q.place.as_ref()?;
            let path = w.iter().map(|f| RProj::Field(f.clone())).collect();
            let root = Root::Loc(x.clone());
            Some((RPlace { root, path }, q.name.clone()))
        })
        .collect();
    let located: Vec<String> = ptrs.iter().map(|e| e.1.clone()).collect();
    State {
        locals: sig
            .params
            .iter()
            .map(|q| {
                (
                    q.0.clone(),
                    Local {
                        ty: q.1.1.clone(),
                        access: match q.1.0 {
                            Mode::Val => Access::Owned,
                            Mode::Shr => Access::Lent(false),
                            Mode::Mut => Access::Lent(true),
                        },
                        content: Content::Whole(var(st, &q.0)),
                    },
                )
            })
            .collect(),
        holds: Shared::default(),
        logic: logic.into(),
        known: Shared::default(),
        payloads: Shared::default(),
        opened: Shared::default(),
        open_params: sig
            .type_params
            .iter()
            .map(|q| &q.name)
            .chain(sig.generic.iter().map(|q| &q.0))
            .filter(|x| !sig.closed.contains(x))
            .cloned()
            .collect(),
        closed_vars: sig.closed.clone().into(),
        ptrs: ptrs.into(),
        located: located.into(),
    }
}

/// The message for a callee with no signature (`Exec.noSig`).
pub fn no_sig(f: &super::Callee) -> CoreError {
    match f {
        super::Callee::Fn { .. } => CoreError::new(Rule::CheckCall, "no such function"),
        super::Callee::Member { r#trait, m, .. } => CoreError::new(
            Rule::CheckTrait,
            format!("{trait}::{m} has no implementation for this receiver"),
        ),
    }
}

/// Recover the associated type fixed by a hidden method parameter: its
/// projection, by the evidence `evs` has for its receiver, else by `given`,
/// and what `given` then has to prove, its receiver and bound.
/// Earlier projections are already in `types`, so the same operation
/// handles a chain of bindings rooted at Self or a trait argument.
fn projected_param(
    default: &FnSig,
    param: &str,
    types: &[(String, Ty)],
    evs: &[(String, Vec<super::Ev>)],
    given: Option<&super::Ev>,
) -> Option<(Ty, Option<(Ty, super::Bound)>)> {
    if !param.starts_with("$where") {
        return None;
    }
    let mut value = None;
    for q in &default.type_params {
        let Some(recv) = lookup(types, q.name.as_str()) else {
            continue;
        };
        for (k, b) in q.bounds.iter().enumerate() {
            for (name, ty) in &b.bindings {
                if !matches!(ty, Ty::Param {name} if name == param) {
                    continue;
                }
                let args: Vec<Ty> = b.args.iter().map(|a| a.subst_types(types)).collect();
                let own = lookup(evs, q.name.as_str()).and_then(|es| es.get(k));
                let proves = (own.is_none() && given.is_some()).then(|| {
                    let bound = super::Bound {
                        r#trait: b.r#trait.clone(),
                        args: args.clone(),
                        indices: vec![],
                        bindings: vec![],
                    };
                    (recv.clone(), bound)
                });
                let ty = Ty::Assoc {
                    r#trait: b.r#trait.clone(),
                    name: name.clone(),
                    args: std::iter::once(recv.clone()).chain(args).collect(),
                    indices: vec![],
                    evidence: super::Evidence(own.or(given).cloned().into_iter().collect()),
                };
                value = Some((ty, proves));
            }
        }
    }
    value
}

/// The rules for trait declarations and their defaults (`core.check.trait`),
/// except for the defaults of the checked prefix. [`impl_ok`] has those for
/// implementations.
fn traits_ok(k: &Kernel<'_>, st: &mut Store, base: Option<&Program>) -> Chk<()> {
    let p = k.program;
    // A default body is a function over `Self: I` and the trait's
    // parameters, then the member's own, with the member's signature.
    for t in p.traits.iter().skip(base.map_or(0, |b| b.traits.len())) {
        need!(
            t.maybe_linear_assocs.iter().all(|n| t.assocs.contains(n)),
            Rule::CheckTrait,
            "unknown associated type marked ?Discard in {}",
            t.name
        );
        need!(
            t.copy_assocs.iter().all(|n| t.assocs.contains(n)),
            Rule::CheckTrait,
            "unknown associated type marked Copy in {}",
            t.name
        );
        for (m, f) in &t.defaults {
            (|st: &mut Store| -> Chk<()> {
                let Some(msig) = lookup(&t.members, m.as_str()) else {
                    fail!(
                        Rule::CheckTrait,
                        "{} has a default for {m}, which is not a member",
                        t.name
                    )
                };
                let Some(fs) = k.sig(st, &super::Callee::Fn { g: f.clone() }, &[]) else {
                    fail!(Rule::CheckTrait, "no function {f}")
                };
                let lead = super::kernel::lead(st, t);
                let params = |st: &mut Store, s: &FnSig| -> Vec<(Mode, Ty)> {
                    s.params
                        .iter()
                        .map(|(_, (m, t))| (*m, k.norm_ty(st, t)))
                        .collect()
                };
                let ret = |st: &mut Store, s: &FnSig| match &s.ret {
                    FnResult::Owned { ty } => Some(k.norm_ty(st, ty)),
                    _ => None,
                };
                // and the trait's indices first among its logical parameters
                let n = t.indices.len();
                let ok = fs.type_params.len() == lead.len() + msig.type_params.len()
                    && fs.type_params[lead.len()..] == msig.type_params[..]
                    && fs.type_params.iter().zip(&lead).all(|(q, r)| {
                        q.name == r.name
                            && q.r#const == r.r#const
                            && q.copy == r.copy
                            && q.maybe_linear == r.maybe_linear
                            && q.phantom == r.phantom
                            // the trait's own bounds first: a call's
                            // evidence gives them first
                            && q.bounds.len() >= r.bounds.len()
                            && r.bounds.iter().zip(&q.bounds).all(|(b, a)| {
                                a.r#trait == b.r#trait
                                    && a.args == b.args
                                    && a.indices == b.indices
                            })
                    })
                    && fs.generic.len() == n + msig.generic.len()
                    && fs.generic[..n] == t.indices[..]
                    && params(st, &fs) == params(st, msig)
                    && ret(st, &fs).is_some()
                    && ret(st, &fs) == ret(st, msig)
                    && fs.erased == msig.erased;
                if !ok {
                    fail!(
                        Rule::CheckTrait,
                        Cause::TraitSignature,
                        "{f} does not have the signature of {}::{m} over Self",
                        t.name
                    )
                }
                Ok(())
            })(st)
            .map_err(|e| e.or_decl(f))?;
        }
    }
    for t in &p.traits {
        (|st: &mut Store| -> Chk<()> {
            for (n, b) in &t.assoc_bounds {
                need!(
                    t.assocs.contains(n)
                        && p.traits.iter().any(|j| {
                            j.name == b.r#trait
                                && j.params.len() == b.args.len()
                                && j.indices.len() == b.indices.len()
                        }),
                    Rule::CheckTrait,
                    "invalid bound {} on {}::{n}",
                    b.r#trait,
                    t.name
                );
            }
            for s in &t.supers {
                if !p.traits.iter().any(|u| u.name == s.r#trait) {
                    fail!(
                        Rule::CheckTrait,
                        "no trait {}, a supertrait of {}",
                        super::print::bound(st, s),
                        t.name
                    )
                }
                if k.bound_closure(st, &s.r#trait).contains(&t.name) {
                    fail!(Rule::CheckTrait, "{} is its own supertrait", t.name)
                }
            }
            // the dictionaries its interface takes are of its supertraits
            let me = Ty::Param {
                name: "Self".to_string(),
            };
            let closure: Vec<String> = t
                .supers
                .iter()
                .flat_map(|s| k.impls().closure_at(st, &me, s))
                .map(|b| b.r#trait)
                .collect();
            for s in &t.super_dicts {
                if !closure.contains(&s.r#trait) {
                    fail!(
                        Rule::CheckTrait,
                        "{}'s interface takes a dictionary of {}, which is not its supertrait",
                        t.name,
                        s.r#trait
                    )
                }
            }
            Ok(())
        })(st)
        .map_err(|e| e.or_decl(&t.name))?;
    }
    Ok(())
}

/// The implementations of a program, by trait, and those that are still
/// to be checked. Each check reads the others only to compare heads, so
/// they are as independent as function bodies.
struct Impls<'p> {
    traits: crate::intern::FxMap<&'p str, &'p super::TraitDecl>,
    of_trait: crate::intern::FxMap<&'p str, Vec<&'p super::Impl>>,
    unchecked: Vec<&'p super::Impl>,
}

impl<'p> Impls<'p> {
    fn new(p: &'p Program, unchecked: Vec<&'p super::Impl>) -> Self {
        let mut impls = Impls {
            traits: Default::default(),
            of_trait: Default::default(),
            unchecked,
        };
        if impls.unchecked.is_empty() {
            return impls;
        }
        for t in &p.traits {
            impls.traits.entry(t.name.as_str()).or_insert(t);
        }
        for i in &p.impls {
            let same = impls.of_trait.entry(i.r#trait.as_str()).or_default();
            same.push(i);
        }
        impls
    }
}

/// The name an error in an implementation is reported under.
fn impl_owner(i: &super::Impl) -> &str {
    i.members
        .first()
        .map_or(i.r#trait.as_str(), |(_, f)| f.as_str())
}

/// One implementation is the unique one for its type and trait arguments,
/// gives every associated type, and names for each runtime member a function
/// whose signature is the member's (`Kernel.Program.implsOk`,
/// `core.check.trait`).
fn impl_ok(k: &Kernel<'_>, st: &mut Store, impls: &Impls<'_>, i: &super::Impl) -> Chk<()> {
    (|st: &mut Store| -> Chk<()> {
        let Some(&t) = impls.traits.get(i.r#trait.as_str()) else {
            fail!(Rule::CheckTrait, "no trait {}", i.r#trait)
        };
        let vars: Vec<String> = i
            .type_params
            .iter()
            .filter(|q| !q.r#const)
            .map(|q| q.name.clone())
            .collect();
        let (mut head, mut const_head) = (vec![], vec![]);
        for t in std::iter::once(&i.ty).chain(&i.args) {
            super::kernel::ty_params_in(st, &vars, t, &mut head);
            super::kernel::const_params_of(t, &mut const_head);
        }
        let placed = |q: &TyParam| match q.r#const {
            true => const_head.contains(&q.name),
            false => head.contains(&q.name),
        };
        if !i.type_params.iter().all(placed)
            && let fixed = super::founded::fixed_params(st, i)
            && !(i.type_params.iter()).all(|q| placed(q) || fixed.contains(&q.name))
        {
            fail!(
                Rule::CheckTrait,
                "a parameter of an implementation of {} is not in its type or arguments",
                i.r#trait
            )
        }
        if i.trait_indices.len() != t.indices.len() {
            fail!(
                Rule::CheckTrait,
                "the implementation of {} gives the wrong number of indices",
                i.r#trait
            )
        }
        // each index is fixed where the head stands (`kernel::impl_indices`)
        let mut positions = vec![];
        for h in std::iter::once(&i.ty).chain(&i.args) {
            super::kernel::index_pairs(h, h, &mut positions);
        }
        let stands = |st: &Store, p: Tm, x: &str| super::terms::mk::as_var(st, p) == Some(x);
        let by_types: Vec<&str> = i
            .indices
            .iter()
            .map(|(x, _)| x.as_str())
            .filter(|x| positions.iter().any(|(p, _)| stands(st, *p, x)))
            .collect();
        if !i.indices.iter().all(|(x, _)| {
            by_types.contains(&x.as_str()) || i.trait_indices.iter().any(|p| stands(st, *p, x))
        }) {
            fail!(
                Rule::CheckTrait,
                "an index of an implementation of {} is not an index of its type, arguments or trait",
                i.r#trait
            )
        }
        // The witness may name an index the types fix, which selecting the
        // implementation there gives (`Kernel::witness_of`). One only the
        // trait's indices fix is not known there.
        if i.witness.any_var(st, &|v| {
            i.indices.iter().any(|(x, _)| x == v) && !by_types.contains(&v)
        }) {
            fail!(
                Rule::CheckTrait,
                "the witness of the implementation of {} mentions an index only the trait's indices fix; a logical member takes the trait's indices as its own first arguments",
                i.r#trait
            )
        }
        let same = impls.of_trait[i.r#trait.as_str()]
            .iter()
            .filter(|j| super::kernel::impls_overlap(j, i))
            .count();
        if same != 1 {
            fail!(
                Rule::CheckTrait,
                "two implementations of {} for one type",
                i.r#trait
            )
        }
        // Its evidence proves each supertrait at its head, under its own
        // parameters and bounds (`core.check.evidence`).
        need!(
            i.supers.len() == t.supers.len(),
            Rule::CheckEvidence,
            "the implementation of {} gives the wrong number of pieces of supertrait evidence",
            i.r#trait
        );
        if !t.supers.is_empty() {
            let under = k.scoped(i.type_params.clone());
            let mut sigma = vec![("Self".to_string(), i.ty.clone())];
            sigma.extend(t.params.iter().cloned().zip(i.args.iter().cloned()));
            let iota = super::kernel::index_names(&t.indices, &i.trait_indices);
            // the receiver's logical variables become the implementation's
            // type's: a binding may name its snapshot type (`core.ty.assoc`)
            let terms = under.type_model_terms(st, &sigma, &[]);
            // `Self` meets the trait by this implementation, so an
            // associated type of a trait above it is the one this evidence
            // leads to
            let lead = super::kernel::lead(st, t);
            let evs = [("Self".to_string(), vec![super::kernel::self_ev(st, i)])];
            let at = |st: &mut Store, u: &Ty| {
                under.impls().subst_ty_ev(st, &sigma, &terms, &evs, &lead, u)
            };
            for (s, e) in t.supers.iter().zip(&i.supers) {
                let s = super::Bound {
                    r#trait: s.r#trait.clone(),
                    args: s.args.iter().map(|u| at(st, u)).collect(),
                    indices: (s.indices.iter())
                        .map(|x| x.subst(st, &terms).subst(st, &iota))
                        .collect(),
                    bindings: (s.bindings.iter())
                        .map(|(n, u)| (n.clone(), at(st, u)))
                        .collect(),
                };
                if !under.impls().check_evidence(st, e, &i.ty, &s) {
                    fail!(
                        Rule::CheckEvidence,
                        "the evidence of the implementation of {} does not prove its supertrait {}",
                        i.r#trait,
                        s.r#trait
                    )
                }
            }
        }
        if i.args.len() != t.params.len() {
            fail!(
                Rule::CheckTrait,
                "the implementation of {} gives the wrong number of arguments",
                i.r#trait
            )
        }
        let under = k.scoped(i.type_params.clone());
        for n in &t.assocs {
            let Some(value) = lookup(&i.assoc_tys, n.as_str()) else {
                fail!(
                    Rule::CheckTrait,
                    "the implementation of {} gives no type {n}",
                    i.r#trait
                )
            };
            need!(
                t.maybe_linear_assocs.contains(n) || under.discard(st, 64, value),
                Rule::CheckTrait,
                "the associated type {}::{n} requires Discard", i.r#trait
            );
            need!(
                !t.copy_assocs.contains(n) || under.copy(st, value),
                Rule::CheckTrait,
                "the associated type {}::{n} requires Copy", i.r#trait
            );
            let reqs = under.impls().assoc_requirements(st, t, n, &i.ty, &i.args, &i.trait_indices);
            let evs = lookup(&i.assoc_evidence, n.as_str()).map(|v| v.as_slice()).unwrap_or(&[]);
            need!(
                evs.len() == reqs.len(),
                Rule::CheckEvidence,
                "the implementation of {} gives the wrong number of pieces of evidence for {n}",
                i.r#trait
            );
            for (b, e) in reqs.iter().zip(evs) {
                need!(under.impls().check_evidence(st, e, value, b), Rule::CheckEvidence,
                    "the associated type {}::{n} requires {}, which its evidence does not prove", i.r#trait, b.r#trait);
            }
        }
        // The witness has the trait's interface type at the implementation's
        // receiver, arguments and associated types, under its parameters
        // and indices.
        {
            // an associated type with logical parameters is a function of
            // them
            let own = super::kernel::self_ev(st, i);
            let assocs = t
                .assocs
                .iter()
                .map(|n| {
                    let u = lookup(&i.assoc_tys, n.as_str()).unwrap_or(&Ty::Never);
                    let as_: Vec<Tm> = under
                        .impls()
                        .assoc_index_tys(st, t, n, &i.ty, &i.args, Some(&own))
                        .iter()
                        .map(|a| under.model_image(st, a))
                        .collect();
                    let bs = lookup(&i.assoc_binders, n.as_str()).cloned().unwrap_or_default();
                    let sigma: Vec<(String, Tm)> = bs
                        .iter()
                        .enumerate()
                        .map(|(j, b)| (b.clone(), mk::bound(st, (bs.len() - 1 - j) as u32)))
                        .collect();
                    let u = u.subst(st, &[], &sigma);
                    let m = under.model_image(st, &u);
                    as_.iter().rev().fold(m, |body, d| mk::lam(st, *d, body))
                })
                .collect();
            let args = i.args.iter().map(|u| under.model_image(st, u)).collect();
            let mut dicts = vec![];
            // each supertrait dictionary the interface takes is the one its
            // evidence gives, followed from the trait's own supertraits
            for s in super::kernel::super_dicts_at(t, &i.ty, &i.args) {
                let w = under.super_dict(st, i, &s);
                let Some(w) = w else {
                    fail!(
                        Rule::CheckEvidence,
                        "the implementation of {} has no evidence for its supertrait {}",
                        i.r#trait,
                        s.r#trait
                    )
                };
                dicts.push(w);
            }
            let me = under.model_image(st, &i.ty);
            let want = super::kernel::dict_ty(st, t, me, args, assocs, dicts);
            let mut scope = under.scope_context(st);
            scope.extend(i.indices.iter().cloned());
            if under
                .check(st, &scope, &i.witness, &LogicalTy::Ty { r#type: want })
                .is_err()
            {
                fail!(
                    Rule::CheckTrait,
                    "the witness of the implementation of {} does not have the trait's interface type",
                    i.r#trait
                )
            }
        }
        for (m, msig) in &t.members {
            let Some(f) = lookup(&i.members, m.as_str()) else {
                if lookup(&t.defaults, m.as_str()).is_some() {
                    continue;
                }
                fail!(
                    Rule::CheckTrait,
                    "the implementation of {} names no function for {m}",
                    i.r#trait
                )
            };
            (|st: &mut Store| -> Chk<()> {
            let Some(mut fs) = k.sig(st, &super::Callee::Fn { g: f.clone() }, &[]) else {
                fail!(Rule::CheckTrait, "no function {f}")
            };
            // The function takes the implementation's parameters first, as
            // it declares them, and its indices first among its logical
            // parameters.
            if !fs.type_params.starts_with(&i.type_params)
                || fs.generic.len() < i.indices.len()
                || fs.generic[..i.indices.len()] != i.indices[..]
            {
                fail!(
                    Rule::CheckTrait,
                    "{f} does not take the parameters of its implementation first"
                )
            }
            fs.type_params.drain(..i.type_params.len());
            fs.generic.drain(..i.indices.len());
            let mut types = vec![("Self".to_string(), i.ty.clone())];
            types.extend(t.params.iter().cloned().zip(i.args.iter().cloned()));
            // The member's own type parameters are compared by position:
            // the function may name them differently.
            // `Self` meets the trait by this implementation, at its own
            // parameters; the member's own parameters by their bounds
            // (`core.check.evidence`)
            let mut evs = vec![("Self".to_string(), vec![super::kernel::self_ev(st, i)])];
            evs.extend(msig.type_params.iter().zip(&fs.type_params).map(|(u, v)| {
                (u.name.clone(), super::kernel::bound_evs(v))
            }));
            let default = lookup(&t.defaults, m.as_str())
                .and_then(|g| k.sig(st, &super::Callee::Fn { g: g.clone() }, &[]));
            // Substitution also selects conditional witnesses, so the
            // implementation's bounds must already be in scope here.
            let under = k.scoped([i.type_params.clone(), fs.type_params.clone()].concat());
            let given = lookup(&i.member_evidence, m.as_str());
            for (u, v) in msig.type_params.iter().zip(&fs.type_params) {
                let given = given.and_then(|es| lookup(es, u.name.as_str()));
                let fixed = default.as_ref()
                    .and_then(|d| projected_param(d, &u.name, &types, &evs, given));
                let value = match fixed {
                    None => v.arg(),
                    Some((value, proves)) => {
                        if let (Some(e), Some((recv, b))) = (given, &proves) {
                            let recv = under.norm_ty(st, recv);
                            need!(under.impls().check_evidence(st, e, &recv, b), Rule::CheckEvidence,
                                "the evidence of {f} for a projection does not prove {}", b.r#trait);
                        }
                        value
                    }
                };
                types.push((u.name.clone(), value));
            }
            let mut lead = super::kernel::lead(st, t);
            lead.extend(msig.type_params.iter().cloned());
            let exp = under.subst_sig(
                st,
                &types,
                &lead,
                msig,
                &super::kernel::index_names(&t.indices, &i.trait_indices),
                &evs,
            );
            // parameter and result types are compared, up to conversion, by
            // `entries_convert`
            let signature = if fs.params.len() == exp.params.len()
                && fs.type_params.iter().map(|q| q.r#const).eq(exp.type_params.iter().map(|q| q.r#const))
                && fs.results == exp.results
            {
                entries_convert(&under, st, &i.indices, &fs, &exp)
            } else {
                Err(Cause::TraitSignature)
            };
            if let Err(cause) = signature {
                fail!(
                    Rule::CheckTrait,
                    cause,
                    "{f} does not have the signature of {}::{m}",
                    i.r#trait
                )
            }
            if fs.erased != msig.erased {
                fail!(
                    Rule::FnErase,
                    "{f} is erased exactly when {}::{m} is",
                    i.r#trait
                )
            }
            if fs.instruction.is_some() {
                fail!(
                    Rule::AsmInstr,
                    "{f} is an instruction, which implements no member"
                )
            }
            Ok(())
            })(st)
            .map_err(|e| e.or_decl(f))?;
        }
        Ok(())
        })(st)
        .map_err(|e| e.or_decl(impl_owner(i)))
}

/// A signature's logical entries match another's (`core.check.trait`,
/// `Kernel.entriesConvert`): the generic parameters, the `needs` entries and
/// the `gives` entries pairwise, each convertible to the other's under what
/// comes before it in `sig`, so an implementation may write its contract
/// with logic fns unfolded (`gen.trait.contract.restate`).
fn entries_convert(
    k: &Kernel,
    st: &mut Store,
    lead: &[(String, LogicalTy)],
    sig: &FnSig,
    other: &FnSig,
) -> Result<(), Cause> {
    if sig.generic.len() != other.generic.len()
        || sig.needs.len() != other.needs.len()
        || sig.gives.len() != other.gives.len()
    {
        return Err(Cause::TraitSignature);
    }
    // the implementation's indices are in scope
    let mut l: Vec<(String, LogicalTy)> = lead.to_vec();
    // Compare in the implementation's context. Align each binder only
    // after its domain. Substitution is simultaneous, including for swaps.
    let mut rename = vec![];
    let bind = |st: &mut Store, names: &mut Vec<(String, Tm)>, from: &str, to: &str| {
        if from != to {
            names.push((from.to_owned(), super::terms::mk::var(st, to)));
        }
    };
    for (g, h) in sig.generic.iter().zip(&other.generic) {
        let expected = h.1.subst(st, &rename);
        if !k.conv(st, &l, &g.1, &expected) {
            return Err(Cause::TraitSignature);
        }
        l.push(g.clone());
        bind(st, &mut rename, &h.0, &g.0);
    }
    // a parameter's type and the result's are compared up to conversion of
    // their logical parts, under the entries before them (`Logic.convTy`)
    for ((x, (m, t)), (y, (n, u))) in sig.params.iter().zip(&other.params) {
        let u = u.subst(st, &[], &rename);
        if m != n || !k.conv_ty(st, &l, t, &u) {
            return Err(Cause::TraitSignature);
        }
        bind(st, &mut rename, y, x);
        l.push((x.clone(), k.snap(st, t)));
    }
    for (n, m) in sig.needs.iter().zip(&other.needs) {
        let expected = m.ty.subst(st, &rename);
        // and the pointer of the same field of the same parameter
        let nth = |sig: &FnSig, q: &super::NeedsParam| {
            let (x, w) = q.place.clone()?;
            Some((sig.params.iter().position(|p| p.0 == x), w))
        };
        if !k.conv(st, &l, &n.ty, &expected) || nth(sig, n) != nth(other, m) {
            return Err(Cause::TraitSignature);
        }
        l.push((n.name.clone(), n.ty.clone()));
        bind(st, &mut rename, &m.name, &n.name);
    }
    // the result's type also names the logical results, the first `gives`
    let results = sig.results.min(sig.gives.len());
    let mut under = l.clone();
    let mut named = rename.clone();
    for (g, h) in sig.gives[..results].iter().zip(&other.gives) {
        under.push(g.clone());
        bind(st, &mut named, &h.0, &g.0);
    }
    match (&sig.ret, &other.ret) {
        (FnResult::Owned { ty }, FnResult::Owned { ty: u }) => {
            let u = u.subst(st, &[], &named);
            if !k.conv_ty(st, &under, ty, &u) {
                return Err(Cause::TraitSignature);
            }
            bind(st, &mut rename, &other.result, &sig.result);
            l.push((sig.result.clone(), k.snap(st, ty)));
        }
        (FnResult::Places { components: cs }, FnResult::Places { components: ds }) => {
            if cs.len() != ds.len() {
                return Err(Cause::TraitSignature);
            }
            for ((b, t), (c, u)) in cs.iter().zip(ds) {
                let u = u.subst(st, &[], &named);
                if b != c || !k.conv_ty(st, &under, t, &u) {
                    return Err(Cause::TraitSignature);
                }
            }
            // A body binds the first and last snapshots of the places it
            // returns: one place's as they are, several as a tuple.
            let ty = match cs.as_slice() {
                [(_, ty)] => ty.clone(),
                _ => Ty::tuple(cs.iter().map(|(_, ty)| ty.clone()).collect()),
            };
            let snap = k.snap(st, &ty);
            let end = super::kernel::final_name(&sig.result);
            let theirs = super::kernel::final_name(&other.result);
            bind(st, &mut rename, &other.result, &sig.result);
            bind(st, &mut rename, &theirs, &end);
            l.push((sig.result.clone(), snap.clone()));
            l.push((end, snap));
        }
        _ => return Err(Cause::TraitSignature),
    }
    for ((x, (m, t)), (y, _)) in sig.params.iter().zip(&other.params) {
        if *m == Mode::Mut {
            bind(
                st,
                &mut rename,
                &super::kernel::final_name(y),
                &super::kernel::final_name(x),
            );
            l.push((super::kernel::final_name(x), k.snap(st, t)));
        }
    }
    for (index, (g, h)) in sig.gives.iter().zip(&other.gives).enumerate() {
        let expected = h.1.subst(st, &rename);
        if !k.conv(st, &l, &g.1, &expected) {
            return Err(Cause::TraitGuarantee(index));
        }
        l.push(g.clone());
        bind(st, &mut rename, &h.0, &g.0);
    }
    Ok(())
}

/// Every erased function has a body unless it is trusted, the erased
/// functions call each other with no cycle, and every body checks
/// (`Kernel.Program.check`).
/// A payload's values in the order of its types: the runtime values and
/// the logical values, each in its own order (`Context.mergePayload`).
fn merge_payload(us: &[Ty], ts: Vec<Tm>, lts: &[Tm]) -> Vec<Tm> {
    let (mut ts, mut lts) = (ts.into_iter(), lts.iter().cloned());
    let mut out = vec![];
    for u in us {
        let next = if u.is_logical() {
            lts.next()
        } else {
            ts.next()
        };
        let Some(t) = next else { break };
        out.push(t);
    }
    out
}

/// The width and signedness of an integer type.
fn int_of(t: &Ty) -> Option<(u32, bool)> {
    match t {
        Ty::Int { width, signed, .. } => Some((*width, *signed)),
        _ => None,
    }
}

/// `a` and `b` are one scalar type that has an order (`Exec.sameScalar`).
fn same_scalar(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (Ty::Int { .. }, Ty::Int { .. }) => int_of(a) == int_of(b),
        (Ty::Bool, Ty::Bool) | (Ty::Char, Ty::Char) => true,
        _ => false,
    }
}

/// The signature has the shape of the primitive operation
/// (`Exec.intrinsicOk`, `core.check.prim`).
/// The signature has the runtime shape of the memory operation
/// (`Exec.memOpOk`, `mach.model`); its contract is its declaration's.
fn mem_op_ok(op: super::MemOp, sig: &FnSig, phantom: &mut dyn FnMut(&Ty) -> bool) -> bool {
    use super::MemOp as M;
    let is_param = |t: &Ty, n: &str| matches!(t, Ty::Param { name } if name == n);
    let ptr = |t: &Ty, n: &str| matches!(t, Ty::Ptr { target } if is_param(target, n));
    let usize = |t: &Ty| {
        matches!(
            t,
            Ty::Int {
                signed: false,
                size: true,
                ..
            }
        )
    };
    let unit = matches!(&sig.ret, FnResult::Owned { ty } if *ty == Ty::unit());
    let by_val = sig.params.iter().all(|q| q.1.0 == Mode::Val);
    let tps: Vec<&str> = sig.type_params.iter().map(|t| t.name.as_str()).collect();
    let ps: Vec<(Mode, &Ty)> = sig.params.iter().map(|q| (q.1.0, &q.1.1)).collect();
    let place = |mutable: bool, t: &str| {
        matches!(&sig.ret, FnResult::Places { components }
            if matches!(components.as_slice(), [(m, r)] if *m == mutable && is_param(r, t)))
    };
    if sig.erased || sig.c_abi {
        return false;
    }
    // A fresh block is its pointer: the rest of the tuple is logical or has
    // no run-time part.
    let block = |ty: &Ty, phantom: &mut dyn FnMut(&Ty) -> bool| {
        let Ty::Tuple { elems, .. } = ty else {
            return false;
        };
        elems.iter().any(|t| matches!(t, Ty::Ptr { .. }))
            && elems.iter().filter(|t| !phantom(t)).count() == 1
    };
    // A load, take or store through a Corp's Share (`corp.trait`) takes the
    // Share by value after its run-time parameters and gives it back with
    // its result: Phantom parameters and results, which erase, beside the
    // operation's own. Its other type parameters (the Corp and its stake
    // type) have no run-time part.
    let target = match ps.first() {
        Some((Mode::Val, Ty::Ptr { target })) => match &**target {
            Ty::Param { name } if tps.contains(&name.as_str()) => Some(name.as_str()),
            _ => None,
        },
        _ => None,
    };
    let runtime = match op {
        M::Store => 2,
        _ => 1,
    };
    let shares_ok = |phantom: &mut dyn FnMut(&Ty) -> bool| {
        ps.len() >= runtime
            && ps[runtime..]
                .iter()
                .all(|(m, t)| *m == Mode::Val && phantom(t))
    };
    if let (M::Load | M::Take | M::Store, Some(t)) = (op, target) {
        if sig.erased || sig.c_abi || !shares_ok(phantom) {
            return false;
        }
        let FnResult::Owned { ty } = &sig.ret else {
            return false;
        };
        return match op {
            M::Store => is_param(ps[1].1, t) && ps[1].0 == Mode::Val && (unit || phantom(ty)),
            _ => {
                is_param(ty, t)
                    || matches!(ty, Ty::Tuple { elems, proofs }
                        if proofs.is_empty()
                            && elems.len() >= 2
                            && is_param(&elems[0], t)
                            && elems[1..].iter().all(phantom))
            }
        };
    }
    match (op, tps.as_slice(), ps.as_slice()) {
        (M::ReserveSystem, [], [(Mode::Val, size), (Mode::Val, align)]) => {
            usize(size)
                && size == align
                && matches!(&sig.ret, FnResult::Owned { ty: Ty::Named { args, .. } }
                    if matches!(args.as_slice(), [data] if block(data, phantom)))
        }
        (M::ReturnSystem, [], [(Mode::Val, _), (Mode::Val, fresh)]) => unit && phantom(fresh),
        (M::EnterInline, _, [(Mode::Mut, _)]) => {
            let bytes = |t: &Ty| {
                matches!(t, Ty::Ptr { target } if matches!(**target,
                    Ty::Int { width: 8, signed: false, size: false }))
            };
            matches!(&sig.ret, FnResult::Owned { ty: ty @ Ty::Tuple { elems, .. } }
                if elems.iter().any(bytes) && block(ty, phantom))
        }
        (M::LeaveInline, _, [(Mode::Mut, _), (Mode::Val, fresh)]) => unit && phantom(fresh),
        (M::FreshEmpty, [], []) => {
            matches!(&sig.ret, FnResult::Owned { ty } if block(ty, phantom))
        }
        (M::PtrCast, [t, u], [(Mode::Val, p)]) => {
            ptr(p, t) && matches!(&sig.ret,FnResult::Owned{ty} if ptr(ty,u))
        }
        (M::Copy | M::Move, [t], [(_, s), (_, d), (_, n)]) => {
            by_val && ptr(s, t) && ptr(d, t) && usize(n) && unit
        }
        (M::WriteBytes, [t], [(_, d), (_, b), (_, n)]) => {
            by_val
                && ptr(d, t)
                && **b
                    == Ty::Int {
                        width: 8,
                        signed: false,
                        size: false,
                    }
                && usize(n)
                && unit
        }
        (M::Offset, [t, ..], [(Mode::Val, p), (Mode::Shr, claim), (Mode::Val, i)]) => {
            ptr(p, t)
                && phantom(claim)
                && usize(i)
                && matches!(&sig.ret, FnResult::Owned{ty} if ptr(ty,t))
        }
        (M::Via, [t, ..], [(Mode::Val, q), (Mode::Shr, claim)]) => {
            ptr(q, t) && phantom(claim) && place(false, t)
        }
        (M::ViaMut, [t, ..], [(Mode::Val, q), (Mode::Mut, claim)]) => {
            ptr(q, t) && phantom(claim) && place(true, t)
        }
        (M::SizeOf | M::AlignOf, [_], []) => {
            matches!(&sig.ret, FnResult::Owned { ty } if usize(ty))
        }
        _ => false,
    }
}

/// `phantom` says whether a type has no run-time part (`types.class.phantom`).
pub fn intrinsic_ok(
    i: super::Intrinsic,
    sig: &FnSig,
    phantom: &mut dyn FnMut(&Ty) -> bool,
) -> bool {
    use super::{ArithOp as A, BitsOp as B, BytesOp, Intrinsic as I, Len, OpMode};
    // A memory operation (`mach.model`) is checked for its runtime shape.
    if let I::Mem { op } = i {
        return mem_op_ok(op, sig, phantom);
    }
    let proofs = |m: OpMode| usize::from(m == OpMode::Proved);
    if i == I::Abort {
        return sig.type_params.is_empty()
            && sig.generic.is_empty()
            && matches!(sig.params.as_slice(), [(_, (Mode::Shr, _))])
            && sig.needs.is_empty()
            && sig.gives.is_empty()
            && !sig.erased
            && matches!(&sig.ret, FnResult::Owned { ty: Ty::Never });
    }
    let ins: Vec<&Ty> = sig.params.iter().map(|q| &q.1.1).collect();
    // A proved operation's proof is a `needs` entry, after the parameters
    // its proposition mentions.
    if !sig.params.iter().all(|q| q.1.0 == Mode::Val)
        || sig.erased
        || !sig.generic.is_empty()
        // what the operation gives is its result's content, not a trusted
        // statement
        || !sig.gives.is_empty()
    {
        return false;
    }
    let FnResult::Owned { ty: r } = &sig.ret else {
        return false;
    };
    if i == I::Drop {
        return match (sig.type_params.as_slice(), ins.as_slice()) {
            ([t], [Ty::Param { name }]) => {
                *name == t.name
                    && t.bounds.is_empty()
                    && sig.needs.is_empty()
                    && sig.gives.is_empty()
                    && *r == Ty::unit()
            }
            _ => false,
        };
    }
    if !sig.type_params.is_empty() {
        return false;
    }
    let logicals = sig.needs.len();
    // An overflowing operation returns its wrapped result and a `bool`.
    let result = |m: OpMode, a: &Ty, r: &Ty| match (m, r) {
        (OpMode::Overflowing, Ty::Tuple { elems, .. }) => {
            matches!(elems.as_slice(), [v, Ty::Bool] if same_scalar(v, a))
        }
        (OpMode::Overflowing, _) => false,
        _ => same_scalar(r, a),
    };
    match (i, ins.as_slice()) {
        // `&`, `|` and `^` on `bool` (`ops.int.bits`), exact
        (I::Arith { op, mode }, [Ty::Bool, Ty::Bool]) => {
            matches!(op, A::And | A::Or | A::Xor)
                && mode == OpMode::Wrapping
                && *r == Ty::Bool
                && logicals == 0
        }
        (I::Arith { op, mode }, [a, b]) => {
            int_of(a).is_some()
                && result(mode, a, r)
                && logicals == proofs(mode)
                // A shift's amount is any unsigned integer type (RFC 0033).
                && if matches!(op, A::Shl | A::Shr) {
                    int_of(b).is_some_and(|x| !x.1)
                } else {
                    same_scalar(a, b)
                }
                // Division has no wrapped result for a zero divisor, and the
                // bitwise operations and `>>` never leave the type.
                && match op {
                    A::Add | A::Sub | A::Mul | A::Shl => true,
                    A::Div | A::Rem => mode == OpMode::Proved,
                    A::And | A::Or | A::Xor | A::Shr => mode == OpMode::Wrapping,
                }
        }
        (I::Cmp { .. }, [a, b]) => *r == Ty::Bool && same_scalar(a, b) && logicals == 0,
        (
            I::CharFrom,
            [
                Ty::Int {
                    width: 32,
                    signed: false,
                    size: false,
                },
            ],
        ) => *r == Ty::Char && logicals == 1,
        (I::CharCode, [Ty::Char]) => {
            matches!(
                r,
                Ty::Int {
                    width: 32,
                    signed: false,
                    size: false
                }
            ) && logicals == 0
        }
        (I::FloatBits, [a]) => {
            logicals == 0
                && match (*a, r) {
                    (
                        Ty::Float { width: w },
                        Ty::Int {
                            width: v,
                            signed: false,
                            size: false,
                        },
                    )
                    | (
                        Ty::Int {
                            width: v,
                            signed: false,
                            size: false,
                        },
                        Ty::Float { width: w },
                    ) => w == v && matches!(w, 32 | 64),
                    _ => false,
                }
        }
        (I::Not, [a]) => {
            same_scalar(r, a) && (int_of(a).is_some() || **a == Ty::Bool) && logicals == 0
        }
        (I::Neg { mode }, [a]) => {
            result(mode, a, r) && int_of(a).map(|x| x.1) == Some(true) && logicals == proofs(mode)
        }
        (I::Convert { mode }, [a]) => {
            let v = match (mode, r) {
                (OpMode::Overflowing, Ty::Tuple { elems, .. }) => match elems.as_slice() {
                    [v, Ty::Bool] => Some(v),
                    _ => None,
                },
                (OpMode::Overflowing, _) => None,
                _ => Some(r),
            };
            int_of(a).is_some()
                && v.is_some_and(|v| int_of(v).is_some())
                && logicals == proofs(mode)
        }
        // Total: counts give `u32`; a rotation takes a `u32` count.
        (I::Bits { op }, ins) => {
            let u32t = Ty::Int {
                width: 32,
                signed: false,
                size: false,
            };
            logicals == 0
                && match (op, ins) {
                    (B::CountOnes | B::CountZeros | B::LeadingZeros | B::TrailingZeros, [a]) => {
                        int_of(a).is_some() && *r == u32t
                    }
                    (B::RotateLeft | B::RotateRight, [a, n]) => {
                        int_of(a).is_some() && same_scalar(r, a) && **n == u32t
                    }
                    (B::SwapBytes, [a]) => int_of(a).is_some() && same_scalar(r, a),
                    _ => false,
                }
        }
        // `[u8; W/8]` and the integer of width `W`.
        (I::Bytes { op }, [a]) => {
            let bytes = |t: &Ty, w: u32| {
                matches!(t, Ty::Array { elem, len: Len::Lit { n } }
                    if **elem == Ty::Int { width: 8, signed: false, size: false } && u64::from(w / 8) == *n)
            };
            logicals == 0
                && match op {
                    BytesOp::ToLe | BytesOp::ToBe => int_of(a).is_some_and(|(w, _)| bytes(r, w)),
                    BytesOp::FromLe | BytesOp::FromBe => {
                        int_of(r).is_some_and(|(w, _)| bytes(a, w))
                    }
                }
        }
        _ => false,
    }
}

/// A comparison's decider over its operands' models, and `Bool.not` for `!`
/// on a `bool` (`Kernel.primValue`, `core.check.prim`): the value of the
/// result of a primitive operation where the logic states one. A proved
/// `+`, `*` or `<<` on unsigned operands gives the snapshot of its exact
/// result `e`, whose fit `e <= 2^W - 1` comes from the proof parameter
/// through `Nat.ble.complete` and `Nat.ble.sound`.
///
/// A shift is stated with the prelude's `pow2`, as `x * pow2 n` and
/// `x / pow2 n`.
/// `2^(W-1) - 1`, the largest magnitude a signed `W`-bit snapshot holds.
pub(super) fn signed_max(w: u32) -> u128 {
    u128::MAX >> (129 - w.clamp(1, 128))
}

/// The content of a primitive operation's result (`Kernel.primValue`), in
/// the store.
pub fn prim_value(
    st: &mut Store,
    i: super::Intrinsic,
    types: &[&str],
    ins: &[(&str, &Ty)],
    ret: &Ty,
    proofs: &[&str],
) -> Option<Tm> {
    prim_value_tree(i, types, ins, ret, proofs).map(|t| super::tree::id(st, &t))
}

/// The obligation of a proved primitive operation (`Kernel.primBound`), in
/// the store.
pub fn prim_bound(
    st: &mut Store,
    i: super::Intrinsic,
    ins: &[(&str, &Ty)],
    ret: &Ty,
) -> Option<Tm> {
    prim_bound_tree(i, ins, ret).map(|t| super::tree::id(st, &t))
}

fn prim_value_tree(
    i: super::Intrinsic,
    types: &[&str],
    ins: &[(&str, &Ty)],
    ret: &Ty,
    proofs: &[&str],
) -> Option<TT> {
    use super::tree::{app, apps, c, embed, int_min, int_model, int_of_nat, nat, pow2};
    let two = super::tree::pow2_of;
    use super::{
        ArithOp as A, CmpOp as C, Intrinsic as I, OpMode::Overflowing, OpMode::Proved,
        OpMode::Wrapping,
    };
    // The value `e` of a `W`-bit unsigned result, from `pf : e + 1 <= 2^W`,
    // `e` bound once by a `let` (its fit mentions it twice more): `pf` has
    // no loose bound variables.
    let fitting = |w: u32, e: TT, pf: TT| -> Option<TT> {
        let (domain, range) = super::kernel::int_parts(w, false).ok()?;
        let lim = pow2(w);
        let below = nat(u128::MAX >> (128 - w.min(128)));
        let e0 = TT::Bound { i: 0 };
        let fits = apps(
            c("Nat.ble.sound", &[]),
            [
                e0.clone(),
                below,
                apps(
                    c("Nat.ble.complete", &[]),
                    [app(c("Nat.succ", &[]), e0.clone()), lim, pf],
                ),
            ],
        );
        Some(TT::LetE {
            ty: Box::new(c("Nat", &[])),
            value: Box::new(e),
            body: Box::new(apps(
                c("PSigma.mk", &[1, 0]),
                [embed(&domain), embed(&range), e0, fits],
            )),
        })
    };

    let exactly = |w: u32, e: TT, pf: &str| fitting(w, e, super::tree::var(pf));
    // `s mod 2^W`, which fits by `Nat.mod_lt` at `1 <= 2^W`, decided.
    let wrapped = |w: u32, s: TT| -> Option<TT> {
        let lim = pow2(w);
        let one = nat(1);
        let positive = apps(
            c("Nat.ble.sound", &[]),
            [
                one.clone(),
                lim.clone(),
                apps(c("Eq.refl", &[1]), [c("Bool", &[]), c("Bool.true", &[])]),
            ],
        );
        let e = apps(c("Nat.mod", &[]), [s.clone(), lim.clone()]);
        let pf = apps(c("Nat.mod_lt", &[]), [s, lim, positive]);
        fitting(w, e, pf)
    };
    let unsigned = |t: &Ty| match t {
        Ty::Int {
            width,
            signed: false,
            ..
        } => Some(*width),
        _ => None,
    };
    // `f x y`, at most `x` by `lemma x y`, so below `2^W` as `x` is.
    let under = |w: u32, a: &str, f: &str, lemma: &str, y: TT| -> Option<TT> {
        let (domain, range) = super::kernel::int_parts(w, false).ok()?;
        let x = int_model(w, false, a);
        let e = apps(c(f, &[]), [x.clone(), y.clone()]);
        let fits = apps(
            c("Nat.le_trans", &[]),
            [
                e.clone(),
                x.clone(),
                nat(u128::MAX >> (128 - w.min(128))),
                apps(c(lemma, &[]), [x, y]),
                apps(
                    c("PSigma.snd", &[1, 0]),
                    [embed(&domain), embed(&range), super::tree::var(a)],
                ),
            ],
        );
        Some(apps(
            c("PSigma.mk", &[1, 0]),
            [embed(&domain), embed(&range), e, fits],
        ))
    };
    // The snapshot of a signed `e` from `pf : -2^(W-1) <= e && e < 2^(W-1)`
    // (`Int.fits_of_bounds`).
    let signed_exact = |w: u32, e: TT, pf: &str| -> Option<TT> {
        let (domain, range) = super::kernel::int_parts(w, true).ok()?;
        let half = pow2(w - 1);
        let lo = apps(c("Int.le", &[]), [int_min(w), e.clone()]);
        let hi = apps(c("Int.lt", &[]), [e.clone(), int_of_nat(half.clone())]);
        let fits = apps(
            c("Int.fits_of_bounds", &[]),
            [
                half,
                e.clone(),
                apps(
                    c("And.left", &[]),
                    [lo.clone(), hi.clone(), super::tree::var(pf)],
                ),
                apps(c("And.right", &[]), [lo, hi, super::tree::var(pf)]),
            ],
        );
        Some(apps(
            c("PSigma.mk", &[1, 0]),
            [embed(&domain), embed(&range), e, fits],
        ))
    };
    // The snapshot of `e` of type `int(w, s)` from a proof `fits` of its range.
    let snap = |w: u32, s: bool, e: TT, fits: TT| -> Option<TT> {
        let (domain, range) = super::kernel::int_parts(w, s).ok()?;
        Some(apps(
            c("PSigma.mk", &[1, 0]),
            [embed(&domain), embed(&range), e, fits],
        ))
    };
    // The range proof `v` carries: `mag x <= 2^(W-1) - 1` signed, `x <= 2^W - 1`
    // unsigned.
    let snd_of = |w: u32, s: bool, v: &str| -> Option<TT> {
        let (domain, range) = super::kernel::int_parts(w, s).ok()?;
        Some(apps(
            c("PSigma.snd", &[1, 0]),
            [embed(&domain), embed(&range), super::tree::var(v)],
        ))
    };
    // The largest magnitude of `int(w, s)`, the bound its range states.
    let cap = |w: u32, s: bool| -> u128 {
        if s {
            signed_max(w)
        } else {
            u128::MAX >> (128 - w.min(128))
        }
    };
    // `a <= b` for numerals, decided.
    let decided = |a: u128, b: u128| {
        apps(
            c("Nat.ble.sound", &[]),
            [
                nat(a),
                nat(b),
                apps(c("Eq.refl", &[1]), [c("Bool", &[]), c("Bool.true", &[])]),
            ],
        )
    };
    match (i, ins, ret) {
        // `size_of<T>()` and `align_of<T>()` at pointer width `W`: the size
        // and alignment of `T`'s layout at the target's `isize::MAX`,
        // which fit `usize` by `Layout.fits` (`mach.value`,
        // layout-bound-by-target)
        (
            I::Mem {
                op: op @ (super::MemOp::SizeOf | super::MemOp::AlignOf),
            },
            [],
            &Ty::Int {
                width: w,
                signed: false,
                size: true,
            },
        ) if w > 0 => {
            let [t] = types else { return None };
            let max = signed_max(w);
            let at = |f: &str| {
                apps(
                    c(f, &[]),
                    [nat(max), super::tree::var(&super::kernel::layout_name(t))],
                )
            };
            let (size, align) = (at("Layout.size"), at("Layout.align"));
            let size_fits = apps(c("Nat.le", &[]), [size.clone(), nat(max)]);
            let align_fits = apps(
                c("Nat.le", &[]),
                [align.clone(), app(c("Nat.succ", &[]), nat(max))],
            );
            let fits = at("Layout.fits");
            let (e, bound, part) = if op == super::MemOp::SizeOf {
                (size, max, "And.left")
            } else {
                (align, max + 1, "And.right")
            };
            let proof = apps(
                c("Nat.le_trans", &[]),
                [
                    e.clone(),
                    nat(bound),
                    nat(cap(w, false)),
                    apps(c(part, &[]), [size_fits, align_fits, fits]),
                    decided(bound, cap(w, false)),
                ],
            );
            return snap(w, false, e, proof);
        }
        // Both directions preserve the complete bounded bit snapshot.
        (
            I::FloatBits,
            [(a, Ty::Float { width: w })],
            Ty::Int {
                width: v,
                signed: false,
                size: false,
            },
        )
        | (
            I::FloatBits,
            [
                (
                    a,
                    Ty::Int {
                        width: v,
                        signed: false,
                        size: false,
                    },
                ),
            ],
            Ty::Float { width: w },
        ) if w == v && matches!(w, 32 | 64) => return Some(super::tree::var(a)),
        (
            I::CharFrom,
            [
                (
                    a,
                    Ty::Int {
                        width: 32,
                        signed: false,
                        size: false,
                    },
                ),
            ],
            Ty::Char,
        ) => {
            let [pf] = proofs else { return None };
            return Some(super::tree::char_snap(
                int_model(32, false, a),
                super::tree::var(pf),
            ));
        }
        (
            I::CharCode,
            [(a, Ty::Char)],
            Ty::Int {
                width: 32,
                signed: false,
                size: false,
            },
        ) => {
            use super::tree as tr;
            let x = tr::char_model(tr::var(a));
            let valid = apps(
                c("PSigma.snd", &[1, 0]),
                [c("Nat", &[]), tr::char_range(), tr::var(a)],
            );
            let upper = apps(
                c("And.left", &[]),
                [
                    tr::nat_le(x.clone(), nat(0x10FFFF)),
                    tr::scalar_side(x.clone()),
                    valid,
                ],
            );
            let max = u128::from(u32::MAX);
            let fits = apps(
                c("Nat.le_trans", &[]),
                [
                    x.clone(),
                    nat(0x10FFFF),
                    nat(max),
                    upper,
                    decided(0x10FFFF, max),
                ],
            );
            return snap(32, false, x, fits);
        }
        _ => {}
    }
    // A conversion between integers that cannot fail keeps the value: it
    // fits the wider range as it fits its own (`Nat.le_trans` at the decided
    // bounds). A proved narrowing keeps it too, fitting by the proof it
    // takes. From signed to unsigned, and a wrapping one that can fail, stay
    // fresh variables.
    if let (I::Convert { mode }, [(a, ta)], Some((wt, st))) = (i, ins, int_of(ret)) {
        let (ws, sa) = int_of(ta)?;
        if ws == 0 || wt == 0 {
            return None;
        }
        let x = int_model(ws, sa, a);
        // `le` at `x`'s magnitude `m`, widened from `x`'s cap to the target's.
        let widened = |m: TT| -> Option<TT> {
            Some(apps(
                c("Nat.le_trans", &[]),
                [
                    m,
                    nat(cap(ws, sa)),
                    nat(cap(wt, st)),
                    snd_of(ws, sa, a)?,
                    decided(cap(ws, sa), cap(wt, st)),
                ],
            ))
        };
        // A wrapping conversion keeps the low `W` bits of the source's two's
        // complement, read in the target's signedness: to unsigned, `u % 2^W`
        // of the source's bits `u` at the wider of the two widths
        // (`Int.toBits`); to signed, the source's `Int` value wrapped into the
        // target (`Int.wrap_fits`). Where every value of the source fits the
        // target, that is the value itself, stated as such below.
        let wrapping = || -> Option<TT> {
            if st {
                let e = if sa { x.clone() } else { int_of_nat(x.clone()) };
                let (lim, half) = (pow2(wt), pow2(wt - 1));
                let z = apps(c("Int.add", &[]), [e, int_of_nat(half.clone())]);
                let mod_m = |t: TT| apps(c("Int.tmod", &[]), [t, int_of_nat(lim.clone())]);
                let value = apps(
                    c("Int.sub", &[]),
                    [
                        mod_m(apps(
                            c("Int.add", &[]),
                            [mod_m(z.clone()), int_of_nat(lim.clone())],
                        )),
                        int_of_nat(half.clone()),
                    ],
                );
                let one = apps(
                    c("Nat.ble.sound", &[]),
                    [
                        nat(1),
                        half.clone(),
                        apps(c("Eq.refl", &[1]), [c("Bool", &[]), c("Bool.true", &[])]),
                    ],
                );
                let fits = apps(
                    c("Int.wrap_fits", &[]),
                    [
                        half,
                        lim.clone(),
                        apps(c("Eq.refl", &[1]), [c("Nat", &[]), lim]),
                        one,
                        z,
                    ],
                );
                snap(wt, true, value, fits)
            } else {
                let u = if sa {
                    apps(c("Int.toBits", &[]), [pow2(ws.max(wt)), x.clone()])
                } else {
                    x.clone()
                };
                wrapped(wt, u)
            }
        };
        return match (sa, st, mode, proofs) {
            (false, false, Wrapping, _) if wt >= ws => snap(wt, false, x.clone(), widened(x)?),
            (false, true, Wrapping, _) if wt > ws => {
                snap(wt, true, int_of_nat(x.clone()), widened(x)?)
            }
            (true, true, Wrapping, _) if wt >= ws => {
                let mag = apps(
                    c("Int.rec", &[1]),
                    [
                        super::tree::lam(c("Int", &[]), c("Nat", &[])),
                        super::tree::lam(c("Nat", &[]), TT::Bound { i: 0 }),
                        super::tree::lam(c("Nat", &[]), TT::Bound { i: 0 }),
                        x.clone(),
                    ],
                );
                snap(wt, true, x, widened(mag)?)
            }
            (false, false, Proved, [pf]) if wt < ws => exactly(wt, x, pf),
            (false, true, Proved, [pf]) if wt <= ws => {
                let fits = apps(
                    c("Nat.ble.sound", &[]),
                    [
                        x.clone(),
                        nat(cap(wt, true)),
                        apps(
                            c("Nat.ble.complete", &[]),
                            [
                                app(c("Nat.succ", &[]), x.clone()),
                                pow2(wt - 1),
                                super::tree::var(pf),
                            ],
                        ),
                    ],
                );
                snap(wt, true, int_of_nat(x), fits)
            }
            (_, _, Wrapping, _) => wrapping(),
            (true, true, Proved, [pf]) if wt < ws => signed_exact(wt, x, pf),
            _ => None,
        };
    }
    // A proved signed `/` or `%` is the prelude's `Int.tdiv` or `Int.tmod`,
    // which keep the bound the dividend meets (`Int.tmod_fits`), except
    // `MIN / -1`, which the right half of the proof rules out
    // (`Int.tdiv_fits`).
    if let (
        I::Arith {
            op: op @ (A::Div | A::Rem),
            mode: Proved,
        },
        [(a, ta), (b, tb)],
        [pf],
    ) = (i, ins, proofs)
        && let (Some((w, true)), Some((wb, true))) = (int_of(ta), int_of(tb))
    {
        if w != wb || w == 0 {
            return None;
        }
        let (x, y) = (int_model(w, true, a), int_model(w, true, b));
        if op == A::Rem {
            let fits = apps(
                c("Int.tmod_fits", &[]),
                [nat(cap(w, true)), x.clone(), y.clone(), snd_of(w, true, a)?],
            );
            return snap(w, true, apps(c("Int.tmod", &[]), [x, y]), fits);
        }
        use super::tree::{and_prop, eq, int_lit, not_prop};
        let nonzero = not_prop(eq(c("Int", &[]), y.clone(), int_lit(0)));
        let not_min = not_prop(and_prop(
            eq(c("Int", &[]), x.clone(), int_min(w)),
            eq(c("Int", &[]), y.clone(), int_lit(-1)),
        ));
        let fits = apps(
            c("Int.tdiv_fits", &[]),
            [
                nat(cap(w, true)),
                x.clone(),
                y.clone(),
                snd_of(w, true, a)?,
                apps(
                    c("And.right", &[]),
                    [nonzero, not_min, super::tree::var(pf)],
                ),
            ],
        );
        return snap(w, true, apps(c("Int.tdiv", &[]), [x, y]), fits);
    }
    // A proved `-x` is `Int.neg x`, which keeps the bound `x` meets except at
    // `MIN`, which the proof rules out (`Int.neg_fits`).
    if let (I::Neg { mode: Proved }, [(a, ta)], [pf]) = (i, ins, proofs) {
        let (w, s) = int_of(ta)?;
        if !s || w == 0 {
            return None;
        }
        let x = int_model(w, true, a);
        let fits = apps(
            c("Int.neg_fits", &[]),
            [
                nat(cap(w, true)),
                x.clone(),
                snd_of(w, true, a)?,
                super::tree::var(pf),
            ],
        );
        return snap(w, true, app(c("Int.neg", &[]), x), fits);
    }
    if let (I::Arith { op, mode: Proved }, [(a, ta), (b, tb)], [pf]) = (i, ins, proofs) {
        if let (
            Ty::Int {
                width: w,
                signed: true,
                ..
            },
            Some((wb, sb)),
        ) = (ta, int_of(tb))
        {
            let w = *w;
            if w == 0 {
                return None;
            }
            let (x, y) = (int_model(w, true, a), int_model(wb, sb, b));
            let same = w == wb && sb;
            return match op {
                A::Add if same => signed_exact(w, apps(c("Int.add", &[]), [x, y]), pf),
                A::Sub if same => signed_exact(w, apps(c("Int.sub", &[]), [x, y]), pf),
                A::Mul if same => signed_exact(w, apps(c("Int.mul", &[]), [x, y]), pf),
                A::Shl if !sb => {
                    signed_exact(w, apps(c("Int.mul", &[]), [x, int_of_nat(two(y))]), pf)
                }
                _ => None,
            };
        }
        let w = unsigned(ta)?;
        let wb = unsigned(tb)?;
        let (x, y) = (int_model(w, false, a), int_model(wb, false, b));
        return match op {
            A::Add if w == wb => exactly(w, apps(c("Nat.add", &[]), [x, y]), pf),
            A::Mul if w == wb => exactly(w, apps(c("Nat.mul", &[]), [x, y]), pf),
            A::Shl => exactly(w, apps(c("Nat.mul", &[]), [x, two(y)]), pf),
            // `x - y`, `x / y` and `x % y` are at most `x`, so they fit as
            // `x` does.
            A::Sub if w == wb => under(w, a, "Nat.sub", "Nat.sub_le", y),
            A::Div if w == wb => under(w, a, "Nat.div", "Nat.div_le", y),
            A::Rem if w == wb => under(w, a, "Nat.mod", "Nat.mod_le", y),
            _ => None,
        };
    }
    // Signed, `x & y`, `x | y` and `x ^ y` are the prelude's `Int.land`,
    // `Int.lor` and `Int.xor` of the operands, and `x >> n` is the floor
    // `Int.fdivNat x (pow 2 n)`; each keeps the magnitude within the bound
    // the operands meet (`Int.land_fits` and the rest).
    if let (
        I::Arith {
            op: op @ (A::And | A::Or | A::Xor | A::Shr),
            mode: Wrapping,
        },
        [
            (
                a,
                Ty::Int {
                    width: w,
                    signed: true,
                    ..
                },
            ),
            (b, tb),
        ],
    ) = (i, ins)
    {
        let w = *w;
        if w == 0 {
            return None;
        }
        let (wb, sb) = int_of(tb)?;
        let (domain, range) = super::kernel::int_parts(w, true).ok()?;
        let snd = |v: &str| {
            apps(
                c("PSigma.snd", &[1, 0]),
                [embed(&domain), embed(&range), super::tree::var(v)],
            )
        };
        let x = int_model(w, true, a);
        let bits = |f: &str, lemma: &str| -> Option<(TT, TT)> {
            if wb != w || !sb {
                return None;
            }
            let y = int_model(w, true, b);
            Some((
                apps(c(f, &[]), [x.clone(), y.clone()]),
                apps(
                    c(lemma, &[]),
                    [nat(u128::from(w - 1)), x.clone(), y, snd(a), snd(b)],
                ),
            ))
        };
        let (e, fits) = match op {
            A::And => bits("Int.land", "Int.land_fits")?,
            A::Or => bits("Int.lor", "Int.lor_fits")?,
            A::Xor => bits("Int.xor", "Int.xor_fits")?,
            _ if !sb => {
                let q = two(int_model(wb, false, b));
                (
                    apps(c("Int.fdivNat", &[]), [x.clone(), q.clone()]),
                    apps(
                        c("Int.fdivNat_fits", &[]),
                        [nat(signed_max(w)), q, x, snd(a)],
                    ),
                )
            }
            _ => return None,
        };
        return Some(apps(
            c("PSigma.mk", &[1, 0]),
            [embed(&domain), embed(&range), e, fits],
        ));
    }
    // Signed, the result is the mathematical one `e` wrapped into the type,
    // `((e + h) % 2h + 2h) % 2h - h` with `h = 2^(W-1)`, as the `ops.int`
    // wrapping rules state it, which fits by `Int.wrap_fits`; it overflows
    // when `e` is outside the type.
    if let (
        I::Arith {
            op,
            mode: mode @ (Wrapping | Overflowing),
        },
        [
            (
                a,
                Ty::Int {
                    width: w,
                    signed: true,
                    ..
                },
            ),
            (b, tb),
        ],
    ) = (i, ins)
    {
        let w = *w;
        if w == 0 {
            return None;
        }
        let (wb, sb) = int_of(tb)?;
        let lim = pow2(w);
        let half = pow2(w - 1);
        let (x, y) = (int_model(w, true, a), int_model(wb, sb, b));
        let same = wb == w && sb;
        let exact = match op {
            A::Add if same => apps(c("Int.add", &[]), [x, y]),
            A::Sub if same => apps(c("Int.sub", &[]), [x, y]),
            A::Mul if same => apps(c("Int.mul", &[]), [x, y]),
            A::Shl if !sb => apps(c("Int.mul", &[]), [x, int_of_nat(two(y))]),
            _ => return None,
        };
        let (domain, range) = super::kernel::int_parts(w, true).ok()?;
        let z = apps(c("Int.add", &[]), [exact.clone(), int_of_nat(half.clone())]);
        let mod_m = |t: TT| apps(c("Int.tmod", &[]), [t, int_of_nat(lim.clone())]);
        let wrapped = apps(
            c("Int.sub", &[]),
            [
                mod_m(apps(
                    c("Int.add", &[]),
                    [mod_m(z.clone()), int_of_nat(lim.clone())],
                )),
                int_of_nat(half.clone()),
            ],
        );
        let one = apps(
            c("Nat.ble.sound", &[]),
            [
                nat(1),
                half.clone(),
                apps(c("Eq.refl", &[1]), [c("Bool", &[]), c("Bool.true", &[])]),
            ],
        );
        let value = apps(
            c("PSigma.mk", &[1, 0]),
            [
                embed(&domain),
                embed(&range),
                wrapped,
                apps(
                    c("Int.wrap_fits", &[]),
                    [
                        half.clone(),
                        lim.clone(),
                        apps(c("Eq.refl", &[1]), [c("Nat", &[]), lim]),
                        one,
                        z,
                    ],
                ),
            ],
        );
        if mode == Wrapping {
            return Some(value);
        }
        let over = apps(
            c("Bool.or", &[]),
            [
                apps(c("Int.blt", &[]), [exact.clone(), int_min(w)]),
                apps(c("Int.ble", &[]), [int_of_nat(half), exact]),
            ],
        );
        let shape = super::tree::positional(
            "()",
            vec![
                super::ShapeTree::Scalar {
                    r#type: Box::new(super::tree::int_ty(w, true)),
                },
                super::ShapeTree::Scalar {
                    r#type: Box::new(super::tree::bool_ty()),
                },
            ],
        );
        return Some(TT::Record {
            s: shape,
            values: vec![value, over],
        });
    }
    // On `bool`, `&`, `|` and `^` are `Bool.and`, `Bool.or` and `Bool.xor`.
    if let (
        I::Arith {
            op: op @ (A::And | A::Or | A::Xor),
            mode: Wrapping,
        },
        [(a, Ty::Bool), (b, Ty::Bool)],
    ) = (i, ins)
    {
        let f = match op {
            A::And => "Bool.and",
            A::Or => "Bool.or",
            _ => "Bool.xor",
        };
        return Some(apps(c(f, &[]), [super::tree::var(a), super::tree::var(b)]));
    }
    // `x & y`, `x | y` and `x ^ y` are `Nat.land`, `Nat.lor` and `Nat.xor`
    // of the operands, below `2^W` as both operands are (`Nat.land_lt` and
    // the rest).
    if let (
        I::Arith {
            op: op @ (A::And | A::Or | A::Xor),
            mode: Wrapping,
        },
        [(a, ta), (b, tb)],
    ) = (i, ins)
    {
        let w = unsigned(ta)?;
        if unsigned(tb)? != w {
            return None;
        }
        let (f, lemma) = match op {
            A::And => ("Nat.land", "Nat.land_lt"),
            A::Or => ("Nat.lor", "Nat.lor_lt"),
            _ => ("Nat.xor", "Nat.xor_lt"),
        };
        let (domain, range) = super::kernel::int_parts(w, false).ok()?;
        let below = |v: &str| {
            let m = int_model(w, false, v);
            apps(
                c("Nat.ble.sound", &[]),
                [
                    app(c("Nat.succ", &[]), m.clone()),
                    pow2(w),
                    apps(
                        c("Nat.ble.complete", &[]),
                        [
                            m,
                            nat(u128::MAX >> (128 - w.min(128))),
                            apps(
                                c("PSigma.snd", &[1, 0]),
                                [embed(&domain), embed(&range), super::tree::var(v)],
                            ),
                        ],
                    ),
                ],
            )
        };
        let (x, y) = (int_model(w, false, a), int_model(w, false, b));
        let e = apps(c(f, &[]), [x.clone(), y.clone()]);
        let pf = apps(c(lemma, &[]), [nat(w as u128), x, y, below(a), below(b)]);
        return fitting(w, e, pf);
    }
    // `x >> n` is `x / 2^n`, which fits as `x` does (`Nat.div_le`).
    if let (
        I::Arith {
            op: A::Shr,
            mode: Wrapping,
        },
        [(a, ta), (n, tn)],
    ) = (i, ins)
    {
        let w = unsigned(ta)?;
        let wn = unsigned(tn)?;
        let (domain, range) = super::kernel::int_parts(w, false).ok()?;
        let x = int_model(w, false, a);
        let p = two(int_model(wn, false, n));
        let e = apps(c("Nat.div", &[]), [x.clone(), p.clone()]);
        let fits = apps(
            c("Nat.le_trans", &[]),
            [
                e.clone(),
                x.clone(),
                nat(u128::MAX >> (128 - w.min(128))),
                apps(c("Nat.div_le", &[]), [x, p]),
                apps(
                    c("PSigma.snd", &[1, 0]),
                    [embed(&domain), embed(&range), super::tree::var(a)],
                ),
            ],
        );
        return Some(apps(
            c("PSigma.mk", &[1, 0]),
            [embed(&domain), embed(&range), e, fits],
        ));
    }
    // A wrapping operation's result is the mathematical one modulo `2^W`;
    // an overflowing one's is that with whether it differs from the
    // mathematical one.
    if let (
        I::Arith {
            op,
            mode: mode @ (Wrapping | Overflowing),
        },
        [(a, ta), (b, tb)],
    ) = (i, ins)
    {
        let w = unsigned(ta)?;
        let wb = unsigned(tb)?;
        let (x, y) = (int_model(w, false, a), int_model(wb, false, b));
        let lim = pow2(w);
        let past = |s: &TT| apps(c("Nat.ble", &[]), [lim.clone(), s.clone()]);
        let (s, over) = match op {
            A::Add if w == wb => {
                let s = apps(c("Nat.add", &[]), [x, y]);
                let over = past(&s);
                (s, over)
            }
            // `x - y` modulo `2^W` is `(x + 2^W) - y`, as `y < 2^W`.
            A::Sub if w == wb => {
                let over = apps(
                    c("Nat.ble", &[]),
                    [app(c("Nat.succ", &[]), x.clone()), y.clone()],
                );
                let s = apps(
                    c("Nat.sub", &[]),
                    [apps(c("Nat.add", &[]), [x, lim.clone()]), y],
                );
                (s, over)
            }
            A::Mul if w == wb => {
                let s = apps(c("Nat.mul", &[]), [x, y]);
                let over = past(&s);
                (s, over)
            }
            A::Shl => {
                let s = apps(c("Nat.mul", &[]), [x, two(y)]);
                let over = past(&s);
                (s, over)
            }
            _ => return None,
        };
        let value = wrapped(w, s)?;
        if mode == Wrapping {
            return Some(value);
        }
        let shape = super::tree::positional(
            "()",
            vec![
                super::ShapeTree::Scalar {
                    r#type: Box::new(super::tree::int_ty(w, false)),
                },
                super::ShapeTree::Scalar {
                    r#type: Box::new(super::tree::bool_ty()),
                },
            ],
        );
        return Some(TT::Record {
            s: shape,
            values: vec![value, over],
        });
    }
    match (i, ins) {
        // A comparison of `bool`s, `false` below `true`, by the prelude's
        // `Bool.not`, `Bool.xor`, `Bool.and` and `Bool.or`.
        (I::Cmp { op }, [(a, Ty::Bool), (b, Ty::Bool)]) => {
            let not = |x| app(c("Bool.not", &[]), x);
            let lt = |x, y| apps(c("Bool.and", &[]), [not(x), y]);
            let le = |x, y| apps(c("Bool.or", &[]), [not(x), y]);
            let (x, y) = (super::tree::var(a), super::tree::var(b));
            Some(match op {
                C::Eq => not(apps(c("Bool.xor", &[]), [x, y])),
                C::Ne => apps(c("Bool.xor", &[]), [x, y]),
                C::Lt => lt(x, y),
                C::Le => le(x, y),
                C::Gt => lt(y, x),
                C::Ge => le(y, x),
            })
        }
        // Compare the code points projected from the scalar snapshots.
        (I::Cmp { op }, [(a, Ty::Char), (b, Ty::Char)]) => {
            let model = |n| super::tree::char_model(super::tree::var(n));
            let (x, y) = (model(a), model(b));
            let beq = |x, y| apps(c("Nat.beq", &[]), [x, y]);
            let ble = |x, y| apps(c("Nat.ble", &[]), [x, y]);
            let blt = |x, y| apps(c("Nat.ble", &[]), [app(c("Nat.succ", &[]), x), y]);
            Some(match op {
                C::Eq => beq(x, y),
                C::Ne => app(c("Bool.not", &[]), beq(x, y)),
                C::Lt => blt(x, y),
                C::Le => ble(x, y),
                C::Gt => blt(y, x),
                C::Ge => ble(y, x),
            })
        }
        (I::Cmp { op }, [(a, ta), (b, tb)]) => {
            let (w, s) = int_of(ta)?;
            if int_of(tb)? != (w, s) {
                return None;
            }
            let (x, y) = (int_model(w, s, a), int_model(w, s, b));
            let beq = |x, y| apps(c(if s { "Int.beq" } else { "Nat.beq" }, &[]), [x, y]);
            let ble = |x, y| apps(c(if s { "Int.ble" } else { "Nat.ble" }, &[]), [x, y]);
            let blt = |x, y| {
                if s {
                    apps(c("Int.blt", &[]), [x, y])
                } else {
                    apps(c("Nat.ble", &[]), [app(c("Nat.succ", &[]), x), y])
                }
            };
            Some(match op {
                C::Eq => beq(x, y),
                C::Ne => app(c("Bool.not", &[]), beq(x, y)),
                C::Lt => blt(x, y),
                C::Le => ble(x, y),
                C::Gt => blt(y, x),
                C::Ge => ble(y, x),
            })
        }
        (I::Not, [(a, Ty::Bool)]) => Some(app(c("Bool.not", &[]), super::tree::var(a))),
        // `!x` is `Int.lnot x` signed, which keeps the magnitude
        // (`Int.lnot_fits`), and `x ^ (2^W - 1)` unsigned, below `2^W` as
        // both operands are (`Nat.xor_lt`).
        (I::Not, [(a, ta)]) => {
            let (w, s) = int_of(ta)?;
            if w == 0 {
                return None;
            }
            let (domain, range) = super::kernel::int_parts(w, s).ok()?;
            let snd = apps(
                c("PSigma.snd", &[1, 0]),
                [embed(&domain), embed(&range), super::tree::var(a)],
            );
            let x = int_model(w, s, a);
            if s {
                return Some(apps(
                    c("PSigma.mk", &[1, 0]),
                    [
                        embed(&domain),
                        embed(&range),
                        app(c("Int.lnot", &[]), x.clone()),
                        apps(c("Int.lnot_fits", &[]), [nat(signed_max(w)), x, snd]),
                    ],
                ));
            }
            let lim = pow2(w);
            let ones = nat(u128::MAX >> (128 - w.min(128)));
            let yes = apps(c("Eq.refl", &[1]), [c("Bool", &[]), c("Bool.true", &[])]);
            let below = apps(
                c("Nat.ble.sound", &[]),
                [
                    app(c("Nat.succ", &[]), x.clone()),
                    lim.clone(),
                    apps(c("Nat.ble.complete", &[]), [x.clone(), ones.clone(), snd]),
                ],
            );
            let e = apps(c("Nat.xor", &[]), [x.clone(), ones.clone()]);
            let pf = apps(
                c("Nat.xor_lt", &[]),
                [
                    nat(u128::from(w)),
                    x,
                    ones.clone(),
                    below,
                    apps(
                        c("Nat.ble.sound", &[]),
                        [app(c("Nat.succ", &[]), ones), lim, yes],
                    ),
                ],
            );
            fitting(w, e, pf)
        }
        // A count of the bits of `x` (`ops.int.bit-methods`) is the
        // prelude's count on the `W`-bit unsigned value `u` of its bits
        // (`Int.toBits` of a signed `x`), a `u32` as it is at most `W`
        // (`Nat.countOnes_le` and the rest, or `Nat.sub_le`).
        (I::Bits { op }, [(a, ta)]) => {
            use super::BitsOp as B;
            let (w, s) = int_of(ta)?;
            let u = if s {
                apps(c("Int.toBits", &[]), [pow2(w), int_model(w, true, a)])
            } else {
                int_model(w, false, a)
            };
            let width = nat(u128::from(w));
            let less = |n: TT| {
                (
                    apps(c("Nat.sub", &[]), [width.clone(), n.clone()]),
                    apps(c("Nat.sub_le", &[]), [width.clone(), n]),
                )
            };
            let (e, le) = match op {
                B::CountOnes => (
                    apps(c("Nat.countOnes", &[]), [width.clone(), u.clone()]),
                    apps(c("Nat.countOnes_le", &[]), [width.clone(), u]),
                ),
                B::CountZeros => less(apps(c("Nat.countOnes", &[]), [width.clone(), u])),
                B::LeadingZeros => less(apps(c("Nat.bitLength", &[]), [width.clone(), u])),
                B::TrailingZeros => (
                    apps(c("Nat.trailingZeros", &[]), [width.clone(), u.clone()]),
                    apps(c("Nat.trailingZeros_le", &[]), [width.clone(), u]),
                ),
                _ => return None,
            };
            let (domain, range) = super::kernel::int_parts(32, false).ok()?;
            let max = nat(u128::from(u32::MAX));
            let small = apps(
                c("Nat.ble.sound", &[]),
                [
                    width.clone(),
                    max.clone(),
                    apps(c("Eq.refl", &[1]), [c("Bool", &[]), c("Bool.true", &[])]),
                ],
            );
            Some(apps(
                c("PSigma.mk", &[1, 0]),
                [
                    embed(&domain),
                    embed(&range),
                    e.clone(),
                    apps(c("Nat.le_trans", &[]), [e, width, max, le, small]),
                ],
            ))
        }
        _ => None,
    }
}

/// The proposition a proved primitive owes, over its operands' models
/// (`Kernel.primBound`, `ops.by.prop`, RFC 0036), or `None` when the core
/// cannot state it: a conversion that cannot fail owes nothing and so is
/// not proved. A shift is stated with the prelude's `pow2`.
fn prim_bound_tree(i: super::Intrinsic, ins: &[(&str, &Ty)], ret: &Ty) -> Option<TT> {
    prim_bound_with_limit(i, ins, ret, None)
}

/// Also used by source elaboration to check the bound with an abstract
/// pointer width. Core admission always uses the concrete target above.
pub fn prim_bound_with_limit(
    i: super::Intrinsic,
    ins: &[(&str, &Ty)],
    ret: &Ty,
    limit: Option<&TT>,
) -> Option<TT> {
    use super::tree::{
        self, and_prop, c, eq, int_lit, int_model, int_of_nat, nat, nat_le, nat_lt, nat_op,
        not_prop, pow2_of,
    };
    let pow2 = |n| limit.cloned().unwrap_or_else(|| tree::pow2(n));
    let int_min = |w| match limit {
        None => tree::int_min(w),
        Some(m) => tree::app(c("Int.neg", &[]), int_of_nat(m.clone())),
    };
    let signed_fits = |w, x| tree::signed_between(int_min(w), x, int_of_nat(pow2(w - 1)));
    use super::{ArithOp as A, Intrinsic as I, OpMode::Proved};
    match (i, ins) {
        (
            I::CharFrom,
            [
                (
                    a,
                    Ty::Int {
                        width: 32,
                        signed: false,
                        size: false,
                    },
                ),
            ],
        ) if *ret == Ty::Char => Some(tree::scalar_prop(int_model(32, false, a))),
        // A shift's amount is unsigned, and its model is a `Nat`.
        (
            I::Arith {
                op: A::Shl,
                mode: Proved,
            },
            [(a, ta), (n, tn)],
        ) => {
            let (w, signed) = int_of(ta)?;
            let (wn, false) = int_of(tn)? else {
                return None;
            };
            let p = pow2_of(int_model(wn, false, n));
            let x = int_model(w, signed, a);
            Some(if signed {
                signed_fits(w, nat_op("Int.mul", x, int_of_nat(p)))
            } else {
                nat_lt(nat_op("Nat.mul", x, p), pow2(w))
            })
        }
        (I::Arith { op, mode: Proved }, [(a, ta), (b, tb)]) => {
            let (w, signed) = int_of(ta)?;
            if int_of(tb)? != (w, signed) {
                return None;
            }
            let (x, y) = (int_model(w, signed, a), int_model(w, signed, b));
            match (op, signed) {
                (A::Add, false) => Some(nat_lt(nat_op("Nat.add", x, y), pow2(w))),
                (A::Sub, false) => Some(nat_le(y, x)),
                (A::Mul, false) => Some(nat_lt(nat_op("Nat.mul", x, y), pow2(w))),
                (A::Div | A::Rem, false) => Some(not_prop(eq(c("Nat", &[]), y, nat(0)))),
                (A::Add, true) => Some(signed_fits(w, nat_op("Int.add", x, y))),
                (A::Sub, true) => Some(signed_fits(w, nat_op("Int.sub", x, y))),
                (A::Mul, true) => Some(signed_fits(w, nat_op("Int.mul", x, y))),
                (A::Div | A::Rem, true) => Some(and_prop(
                    not_prop(eq(c("Int", &[]), y.clone(), int_lit(0))),
                    not_prop(and_prop(
                        eq(c("Int", &[]), x, int_min(w)),
                        eq(c("Int", &[]), y, int_lit(-1)),
                    )),
                )),
                _ => None,
            }
        }
        (I::Neg { mode: Proved }, [(a, ta)]) => match int_of(ta)? {
            (w, true) => Some(not_prop(eq(
                c("Int", &[]),
                int_model(w, true, a),
                int_min(w),
            ))),
            _ => None,
        },
        (I::Convert { mode: Proved }, [(a, ta)]) => {
            let (ws, from_signed) = int_of(ta)?;
            let x = int_model(ws, from_signed, a);
            match (from_signed, int_of(ret)?) {
                (false, (wt, false)) if wt < ws => Some(nat_lt(x, pow2(wt))),
                (false, (wt, true)) if wt <= ws => Some(nat_lt(x, pow2(wt - 1))),
                (true, (wt, false)) => {
                    let non_neg = nat_op("Int.le", int_lit(0), x.clone());
                    Some(if wt >= ws {
                        non_neg
                    } else {
                        and_prop(non_neg, nat_op("Int.lt", x, int_of_nat(pow2(wt))))
                    })
                }
                (true, (wt, true)) if wt < ws => Some(signed_fits(wt, x)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// A proved primitive's proof parameter has exactly the obligation the core
/// states for it, so the kernel checks what `ops.by.prop` owes.
fn prim_bound_ok(k: &Kernel, st: &mut Store, i: super::Intrinsic, sig: &FnSig) -> Chk<()> {
    let ins: Vec<(&str, &Ty)> = sig.params.iter().map(|q| (q.0.as_str(), &q.1.1)).collect();
    let bound = match &sig.ret {
        FnResult::Owned { ty } => prim_bound(st, i, &ins, ty),
        _ => None,
    };
    let Some(bound) = bound else {
        return Err(CoreError::new(
            Rule::CheckPrim,
            "the operation owes nothing to prove, so it is not written proved",
        ));
    };
    let l: Vec<(String, LogicalTy)> = sig
        .params
        .iter()
        .map(|q| (q.0.clone(), k.snap(st, &q.1.1)))
        .collect();
    let bound = LogicalTy::Ty { r#type: bound };
    for q in &sig.needs {
        if !k.conv(st, &l, &q.ty, &bound) {
            return Err(CoreError::new(
                Rule::CheckPrim,
                "the proof parameter does not have the operation's obligation",
            ));
        }
    }
    Ok(())
}

/// Each library declaration bound to a prelude declaration is that
/// declaration exactly (`Program.boundOk`, `core.check.bound`): an inductive
/// type with the same parameters, type, and constructors with their names
/// and types; a trait with the same interface, parameters, indices,
/// associated types, supertraits and members. The prelude's is the one the
/// program uses; the library's is its readable source.
fn bound_ok(p: &Program) -> Chk<()> {
    for (name, b) in p.bound.iter() {
        let same = match b {
            super::BoundDecl::Inductive { d } if name == "Or" => is_disjunction(d),
            super::BoundDecl::Inductive { d } => {
                p.inductives.iter().find(|i| i.name == *name) == Some(d)
            }
            super::BoundDecl::Trait { d } => p.traits.iter().find(|t| t.name == *name) == Some(d),
        };
        if !same {
            return Err(CoreError::new(
                Rule::CheckBound,
                "the library's declaration is not the prelude's",
            )
            .in_decl(name));
        }
    }
    Ok(())
}

/// Whether `d` declares the kernel's own disjunction `Or`, its two
/// constructors by position: each arm's name is the source's
/// (`Kernel.isDisjunction`).
fn is_disjunction(d: &crate::proof_kernel::Inductive) -> bool {
    use super::tree::{apps, bound, c, lower_under, pi};
    let prop = || TT::Sort { u: 0 };
    let over = |body| lower_under(&[], &pi(prop(), pi(prop(), body)));
    // under `p`, `q` and a proof of the side
    let side = |i| pi(bound(i), apps(c("Or", &[]), [bound(2), bound(1)]));
    let [left, right] = &d.ctors[..] else {
        return false;
    };
    d.params == 2
        && d.after.is_none()
        && over(prop()).is_ok_and(|t| d.r#type == t)
        && over(side(1)).is_ok_and(|t| left.r#type == t)
        && over(side(0)).is_ok_and(|t| right.r#type == t)
}

/// A Copy type has no cleanup: no `Drop`, not `!Discard`
/// (`types.class.copy`); a type parameter bounded `Copy` is not `?Discard`.
/// `types.class.phantom`: a struct declared `Phantom` has only Phantom
/// fields, and an enum declared `Phantom` has at most one variant, whose
/// payloads are Phantom (two variants need a tag at run time), each under
/// the declaration's own type parameters.
/// `perm.struct`: an unpack or destruct of a sealed struct outside its
/// module.
const OPENED_SEALED: &str = "the struct is sealed: its fields are opened only in its own module";

fn phantom_decls_ok(k: &Kernel<'_>, st: &mut Store) -> Chk<()> {
    let p = k.program;
    let bad = |name: &str, detail: &str| {
        Err(CoreError::new(Rule::TypesClassPhantom, detail).in_decl(name))
    };
    for d in p.structs.iter().filter(|d| d.phantom) {
        let under = k.scoped(d.type_params.clone());
        if !d.fields.iter().all(|f| under.phantom(st, &f.1)) {
            return bad(
                &d.name,
                "a field of a type declared Phantom has a runtime representation",
            );
        }
    }
    for d in p.enums.iter().filter(|d| d.phantom) {
        if d.union || d.variants.len() > 1 {
            return bad(
                &d.name,
                "an enum declared Phantom has more than one variant",
            );
        }
        let under = k.scoped(d.type_params.clone());
        if !d
            .variants
            .iter()
            .all(|v| v.1.iter().all(|t| under.phantom(st, t)))
        {
            return bad(
                &d.name,
                "a payload of a type declared Phantom has a runtime representation",
            );
        }
    }
    Ok(())
}

/// Only an instruction takes a place in memory, a part of a register or an
/// address (`core.asm.mem`, `core.asm.part`, `core.asm.addr`).
fn ordinary_args(args: &[Arg]) -> Chk<()> {
    match args.iter().find_map(Arg::instruction_only) {
        Some(rule) => fail!(rule, "an argument that only an instruction takes"),
        None => Ok(()),
    }
}

fn copy_decls_ok(p: &Program, functions: &Functions) -> Chk<()> {
    let cleanup = |name: &str| {
        Err(CoreError::new(Rule::CheckCopy, "a type declared Copy has cleanup").in_decl(name))
    };
    for d in &p.structs {
        if d.copy && (!d.plain || d.linear) {
            return cleanup(&d.name);
        }
    }
    for d in &p.enums {
        if d.linear && d.plain {
            return Err(
                CoreError::new(Rule::CheckDropDef, "a linear enum cannot be plain")
                    .in_decl(&d.name),
            );
        }
        if d.copy && (!d.plain || d.linear) {
            return cleanup(&d.name);
        }
    }
    // A `Drop` implementation's `drop` (`core.check.drop-def`): a function
    // written `fn drop(self: &mut T)` for the type at its own parameters,
    // with the same bounds, of a type declared with cleanup
    // (`Kernel.Program.check`).
    let drops = p
        .structs
        .iter()
        .map(|d| (&d.name, &d.type_params, &d.drop, d.plain))
        .chain(
            p.enums
                .iter()
                .map(|d| (&d.name, &d.type_params, &d.drop, d.plain)),
        );
    for (name, ps, drop, plain) in drops {
        let Some(f) = drop else { continue };
        let bad = |detail: &str| Err(CoreError::new(Rule::CheckDropDef, detail).in_decl(name));
        if plain {
            return bad("a type with a Drop implementation is declared with no cleanup");
        }
        let Some(sig) = functions.ordinary_by_name(f).map(|r| r.sig) else {
            return bad("its drop is not a function of the program");
        };
        let this = Ty::Named {
            name: name.clone(),
            args: ps.iter().map(TyParam::arg).collect(),
            indices: vec![],
            evidence: super::Evidence(ps.iter().flat_map(super::kernel::bound_evs).collect()),
        };
        let unit =
            matches!(&sig.ret, FnResult::Owned { ty: Ty::Tuple { elems, .. } } if elems.is_empty());
        if &sig.type_params != ps {
            return bad(
                "its drop does not take the type's own type parameters, with the bounds the type declares",
            );
        }
        if !(sig.drop_def
            && sig.intrinsic.is_none()
            && !sig.erased
            && sig.params.len() == 1
            && sig.params.iter().all(|q| q.1 == (Mode::Mut, this.clone()))
            && sig.needs.is_empty()
            && sig.gives.is_empty()
            && unit)
        {
            return bad("its drop is not written `fn drop(self: &mut Self)`");
        }
    }
    // A permission record's functions have no type parameters.
    let params = p
        .structs
        .iter()
        .map(|d| (d.name.as_str(), &d.type_params))
        .chain(p.enums.iter().map(|d| (d.name.as_str(), &d.type_params)))
        .chain(functions.signatures().map(|(n, s)| (n, &s.type_params)));
    for (name, ps) in params {
        if ps.iter().any(|q| q.copy && q.maybe_linear) {
            return Err(CoreError::new(
                Rule::CheckCopy,
                "a type parameter is both Copy and ?Discard",
            )
            .in_decl(name));
        }
    }
    Ok(())
}

pub fn check_program(st: &mut Store, p: &Program) -> Chk<()> {
    check_program_with(st, p, None).map(|_| ())
}

/// With elaboration's `search`, return term solutions by function and ID
/// after validating each rewritten body without search. For a program
/// needing join splices, use [`check_and_fill`] to publish those too.
pub fn check_program_with(
    st: &mut Store,
    p: &Program,
    search: Option<&dyn Search>,
) -> Chk<super::Fills> {
    check_parallel(st, p, search, None, 1)
}

/// Check a program that extends a checked library in its original
/// store. Only declarations in the validated prefix get skipped.
pub fn check_program_over(
    st: &mut Store,
    p: &Program,
    search: Option<&dyn Search>,
    library: &super::kernel::LibraryKernel,
) -> Chk<super::Fills> {
    check_parallel(st, p, search, Some(library), 1)
}

/// Every judgement that checking `p`, a finished library that no other
/// precedes, rests on besides its definitions: what the kernel is asked
/// for the bodies and implementations. `logic` is what `p` was admitted
/// to. Nothing is searched for, so `p` has every proof written.
pub fn judgements(
    st: &mut Store,
    p: &Program,
    logic: CheckedLogicEnv,
) -> Chk<crate::proof_kernel::Judgements> {
    Ok(recorded(st, p, None, logic)?.1)
}

/// [`judgements`] for a finished program after `library`, with what it was
/// admitted to. The library's own judgements are left out.
pub fn judgements_over(
    st: &mut Store,
    p: &Program,
    library: &super::kernel::LibraryKernel,
) -> Chk<(CheckedLogicEnv, crate::proof_kernel::Judgements)> {
    let logic = library.extended(st, p).map_err(unadmitted)?;
    recorded(st, p, Some(library), logic)
}

fn recorded(
    st: &mut Store,
    p: &Program,
    library: Option<&super::kernel::LibraryKernel>,
    mut logic: CheckedLogicEnv,
) -> Chk<(CheckedLogicEnv, crate::proof_kernel::Judgements)> {
    logic.record();
    let mut logic = Some(logic);
    check_program_bodies(st, p, None, library, 1.into(), None, Some(&mut logic))?;
    let logic = logic.expect("a checked program is admitted");
    let judgements = logic.recorded();
    Ok((logic, judgements))
}

/// Route a source body's proof obligations by its declaration identity.
/// Elaborators can supply this mapping from their origins. Synthetic or
/// hand-written Core without a source identity uses its canonical name.
/// The identity only affects scheduling, never admission or proof reuse.
#[derive(Clone, Copy)]
pub struct BodySchedule<'a> {
    pub schedule: proverb_work::Schedule<'a>,
    pub identity: &'a dyn Fn(&str) -> Option<[u8; 32]>,
}

impl BodySchedule<'_> {
    /// Route a declaration and its runtime instances together. This key
    /// only schedules work. It never identifies an artifact for reuse.
    pub fn key(&self, name: &str) -> [u8; 32] {
        (self.identity)(name).unwrap_or_else(|| *blake3::hash(name.as_bytes()).as_bytes())
    }
}

impl From<usize> for BodySchedule<'_> {
    fn from(threads: usize) -> Self {
        Self {
            schedule: threads.into(),
            identity: &|_| None,
        }
    }
}

/// The same global admission and body obligations as check_program_over.
/// Only the final independent function judgments may run concurrently.
pub fn check_parallel<'a>(
    st: &mut Store,
    p: &Program,
    search: Option<&dyn Search>,
    library: Option<&super::kernel::LibraryKernel>,
    schedule: impl Into<BodySchedule<'a>>,
) -> Chk<super::Fills> {
    let fills = check_program_bodies(st, p, search, library, schedule.into(), None, None)?;
    Ok(named(p, fills))
}

type Answers = Vec<(Slot, BodyFills)>;

fn named(p: &Program, fills: Answers) -> super::Fills {
    fills
        .into_iter()
        .map(|(slot, fills)| {
            // What a join point's arrivals share (`elab.join.common`) is
            // written only in place (`check_and_fill`): checking a program
            // that leaves it with a search gives the verdict and the terms
            // for its holes, not the splices.
            (slot.name(p).to_owned(), fills.terms)
        })
        .collect()
}

/// Write proofs into exactly the bodies that produced the obligations.
/// On any error the input program remains unchanged. No name search or
/// mutation of an already checked library prefix is needed.
pub fn check_and_fill(
    st: &mut Store,
    p: &mut Program,
    search: &dyn Search,
    library: Option<&super::kernel::LibraryKernel>,
    threads: usize,
) -> Chk<()> {
    let fills = check_program_bodies(st, p, Some(search), library, threads.into(), None, None)?;
    apply_fills(st, p, fills);
    Ok(())
}

/// [`check_and_fill`] a library that no other precedes, and keep the
/// logic it was admitted to, so that storing the library
/// ([`Program::stored_library`]) does not admit it again. `logic` is what
/// elaborating the library left ([`super::kernel::Admission::logic`]).
/// The definitions it has checked are not checked again.
pub fn check_and_fill_library(
    st: &mut Store,
    p: &mut Program,
    search: &dyn Search,
    threads: usize,
    mut logic: Option<CheckedLogicEnv>,
) -> Chk<CheckedLogicEnv> {
    let fills = check_program_bodies(
        st,
        p,
        Some(search),
        None,
        threads.into(),
        None,
        Some(&mut logic),
    )?;
    apply_fills(st, p, fills);
    Ok(logic.expect("a checked program is admitted"))
}

fn apply_fills(st: &mut Store, p: &mut Program, fills: Answers) {
    let snaps = p.snaps.clone();
    for (slot, terms) in fills {
        terms.apply(st, &snaps, slot.body_mut(p));
    }
}

struct BodyIndex<'a> {
    functions: Functions<'a>,
    jobs: Vec<Body<'a>>,
    /// One bit per ordinary signature, in declaration order.
    defined: Vec<bool>,
}

fn function_bodies<'a>(p: &'a Program, base: Option<&Program>) -> Chk<BodyIndex<'a>> {
    need!(
        matches!(p.pointer_width, None | Some(32 | 64)),
        Rule::SyntaxDecls,
        "unsupported pointer width"
    );
    need!(
        p.scalar_align.valid(p.pointer_width.unwrap_or(64)),
        Rule::SyntaxDecls,
        "unsupported scalar alignment"
    );
    let functions = Functions::new(p);
    if let Some(name) = &functions.duplicate {
        return Err(
            CoreError::new(Rule::SyntaxFunctions, "duplicate function signature").in_decl(name),
        );
    }
    // A signature's types and entries name what it binds, and a call or an
    // implementation puts arguments in by name, so each name is bound once:
    // a member's apart from its trait's too (`Program.check`).
    let twice = |outer: &[&str], sig: &FnSig| -> Option<CoreError> {
        let names: Vec<&str> = (outer.iter().copied())
            .chain(super::kernel::binders(sig).map(String::as_str))
            .collect();
        let x = (names.iter().enumerate())
            .find(|(i, x)| names[..*i].contains(x))?
            .1;
        Some(CoreError::new(
            Rule::SyntaxFunctions,
            format!("the signature binds {x} twice"),
        ))
    };
    for (name, sig) in functions.signatures() {
        if let Some(e) = twice(&[], sig) {
            return Err(e.in_decl(name));
        }
    }
    for t in &p.traits {
        let outer: Vec<&str> = ["Self"]
            .into_iter()
            .chain(t.params.iter().map(String::as_str))
            .chain(t.indices.iter().map(|(x, _)| x.as_str()))
            .collect();
        for (m, sig) in &t.members {
            if let Some(e) = twice(&outer, sig) {
                return Err(e.in_decl(&format!("{}::{m}", t.name)));
            }
        }
    }
    let defined = functions.ordinary().map(|(_, _, b)| b).collect();
    for (name, sig, body) in functions.erased() {
        if !sig.erased {
            return Err(CoreError::new(
                Rule::SyntaxFunctions,
                "an erased declaration has a runtime signature",
            )
            .in_decl(name));
        }
        if body.is_none() {
            return Err(CoreError::new(
                Rule::SyntaxFunctions,
                "no body, and not a trusted declaration",
            )
            .in_decl(name));
        }
    }
    if let Some((name, message)) = functions.body_error {
        return Err(CoreError::new(Rule::SyntaxFunctions, message).in_decl(name));
    }
    let bodies = functions.jobs(base).collect();
    Ok(BodyIndex {
        functions,
        jobs: bodies,
        defined,
    })
}

/// Last successful check of fully elaborated Core in a live store. A
/// session never imports verdicts from disk. Compare the declarations
/// visible after admission, including generated logic and equations.
#[derive(Default)]
pub struct Session {
    previous: Option<Snapshot>,
    changed: Option<Changes>,
    admission_reused: bool,
    definition_reuse: (usize, usize),
    reused: usize,
}

/// Erasure inputs changed since the last successful check in this store.
/// A scalar initializer changes linked data even if no function mentions it.
/// Proof definitions can invalidate checks without changing any filled body.
#[derive(Default)]
pub struct Changes {
    /// Previous ordinary signatures at the listed positions. Only supplied
    /// when the ordered namespace agrees. Consumers must validate the
    /// projections they use before retaining any runtime product.
    pub previous_signatures: Vec<(usize, FnSig)>,
    pub bodies: std::collections::HashSet<String>,
    /// Changed scalar positions, in source order. Valid only for the
    /// paired snapshots whose static identities and types matched.
    pub initializers: Vec<usize>,
    /// Declaration checks were retained after admission and comparison
    /// of the visible environment and the presence of ordinary definitions.
    pub declarations_reused: bool,
    /// All inputs to erased-call expansion match a successful check.
    pub erased_graph_reused: bool,
}

struct EnvironmentChanges {
    signatures: Vec<usize>,
    initializers: Vec<usize>,
    definitions: bool,
    /// The opaque definitions with another body, where no other changed.
    edited: Vec<String>,
}

impl EnvironmentChanges {
    fn unchanged(&self) -> bool {
        self.signatures.is_empty() && self.initializers.is_empty() && !self.definitions
    }

    fn affects(&self, job: &Body<'_>, reads: &Dependencies) -> bool {
        if self.definitions || (self.unchanged() && self.edited.is_empty()) {
            return self.definitions;
        }
        let changed = |i: &usize| self.signatures.binary_search(i).is_ok();
        job.signature.as_ref().is_some_and(changed)
            || reads.get(job.name).is_some_and(|r| {
                r.signatures.iter().any(changed)
                    || self.edited.iter().any(|name| r.ran.contains(name))
                    || r.statics
                        .iter()
                        .any(|i| self.initializers.binary_search(i).is_ok())
            })
    }
}

struct Snapshot {
    lineage: Vec<proverb_store::terms::Layer>,
    environment: Program,
    admission: crate::proof_kernel::CheckedLogicEnv,
    // Body presence matters to primitive signatures and logical results
    // even when all declaration rows are identical.
    defined: Vec<bool>,
    reads: Dependencies,
    bodies: crate::intern::FxMap<String, Stmt>,
    // Sparse. Store only solutions that escaped checking, keyed by
    // declaration name. Hole numbers and body positions are both local.
    solutions: crate::intern::FxMap<String, BodyFills>,
}

/// Live checking of elaborated programs with proof holes. Keep search and
/// the admitted library fixed for the lifetime of these results. The inner
/// session is private so a strict check can never reuse an unfilled input.
/// Use a deterministic search whose choices depend on the checked context.
pub struct FillingSession<'lib, S> {
    session: Session,
    search: S,
    library: Option<&'lib super::kernel::LibraryKernel>,
}

impl<'lib, S: Search> FillingSession<'lib, S> {
    pub fn new(search: S, library: Option<&'lib super::kernel::LibraryKernel>) -> Self {
        Self {
            session: Session::default(),
            search,
            library,
        }
    }

    /// Supply the unfilled revision each time. On success, write both
    /// retained and fresh solutions into this revision's own body slots.
    pub fn check_and_fill<'a>(
        &mut self,
        st: &mut Store,
        p: &mut Program,
        schedule: impl Into<BodySchedule<'a>>,
    ) -> Chk<usize> {
        let fills = check_program_bodies(
            st,
            p,
            Some(&self.search),
            self.library,
            schedule.into(),
            Some(&mut self.session),
            None,
        )?;
        apply_fills(st, p, fills);
        Ok(self.session.reused)
    }

    pub fn definition_reuse(&self) -> (usize, usize) {
        self.session.definition_reuse()
    }

    pub fn admission_reused(&self) -> bool {
        self.session.admission_reused()
    }

    pub fn changes(&self) -> Option<&Changes> {
        self.session.changes()
    }
}

impl Session {
    /// Retained and freshly checked definitions outside the pinned library.
    pub fn definition_reuse(&self) -> (usize, usize) {
        self.definition_reuse
    }

    /// Whether the last successful check reused the exact admitted logic.
    /// This survives a change of runtime interface that invalidates bodies.
    pub fn admission_reused(&self) -> bool {
        self.admission_reused
    }

    /// Changes since the last successful check. None requires full
    /// invalidation, including on a namespace or store ancestry change.
    /// A delta can include modified signatures even with no changed bodies.
    pub fn changes(&self) -> Option<&Changes> {
        self.changed.as_ref()
    }

    /// Recheck the namespace and validate the inputs to retained judgments
    /// on every revision. Only a successful check replaces the snapshot. This entry has
    /// neither an external library prefix nor a proof-search callback.
    pub fn check<'a>(
        &mut self,
        st: &mut Store,
        p: &Program,
        schedule: impl Into<BodySchedule<'a>>,
    ) -> Chk<usize> {
        check_program_bodies(st, p, None, None, schedule.into(), Some(self), None)?;
        Ok(self.reused)
    }
}

impl Snapshot {
    fn capture(
        st: &Store,
        p: &Program,
        prefix: usize,
        defined: Vec<bool>,
        admission: crate::proof_kernel::CheckedLogicEnv,
    ) -> Self {
        // Each body lives in the name index, each logical definition in
        // the admitted environment. Keep only the frozen layer's identity
        // to skip comparisons of a shared prefix.
        let environment = Program {
            pointer_width: p.pointer_width,
            scalar_align: p.scalar_align,
            inductives: p.inductives.clone(),
            definitions: p.definitions.frozen_prefix(),
            snaps: p.snaps.clone(),
            structs: p.structs.clone(),
            enums: p.enums.clone(),
            traits: p.traits.clone(),
            impls: p.impls.clone(),
            fns: p.fns.clone(),
            erased_fns: p.erased_fns.clone(),
            bodies: Default::default(),
            statics: p.statics.clone(),
            bound: p.bound.clone(),
            reserved: p.reserved.clone(),
            scope_trait: p.scope_trait.clone(),
            scope_trait_mut: p.scope_trait_mut.clone(),
        };
        let bodies = p.bodies.iter().skip(prefix).cloned().collect();
        Self {
            lineage: st.lineage(),
            environment,
            admission,
            defined,
            reads: Dependencies::default(),
            bodies,
            solutions: Default::default(),
        }
    }

    /// Common prerequisites for both admission and body reuse. The
    /// library prefix is separately verified and fixed by FillingSession.
    fn same_base(&self, st: &Store, p: &Program) -> bool {
        // Store layers only grow. Equal numeric IDs in sibling layers
        // cannot stand for one another.
        st.lineage()
            .iter()
            .map(|l| l.serial)
            .take(self.lineage.len())
            .eq(self.lineage.iter().map(|l| l.serial))
            && self.environment.inductives == p.inductives
            && self.environment.reserved == p.reserved
    }

    fn environment_changes(
        &self,
        p: &Program,
        logic: &AdmissionReuse,
    ) -> Option<EnvironmentChanges> {
        // Compare borrowed declarations. The exhaustive pattern makes
        // adding a Program field without deciding its role a build error.
        macro_rules! same_environment {
            ($($field:ident),+ $(,)?) => {{
                let Program { bodies: _, fns: _, statics: _, definitions: _, inductives: _, reserved: _, $($field),+ } = p;
                true $(&& $field == &self.environment.$field)+
            }};
        }
        if !same_environment!(
            pointer_width,
            scalar_align,
            snaps,
            structs,
            enums,
            traits,
            impls,
            erased_fns,
            bound,
            scope_trait,
            scope_trait_mut,
        ) || p.statics.len() != self.environment.statics.len()
        {
            return None;
        }
        // Ordinary signatures have stable positions only within matching
        // namespaces. Every other callable table is compared above.
        if p.fns.len() != self.environment.fns.len() {
            return None;
        }
        let mut signatures = Vec::new();
        if p.fns != self.environment.fns {
            for (i, ((old_name, old), (name, new))) in
                self.environment.fns.iter().zip(&p.fns).enumerate()
            {
                if old_name != name {
                    return None;
                }
                if old != new {
                    signatures.push(i);
                }
            }
        }
        let mut initializers = Vec::new();
        for (index, (old, new)) in self
            .environment
            .statics
            .iter()
            .zip(p.statics.iter())
            .enumerate()
        {
            if old == new {
                continue;
            }
            // A string's byte length enters lowering. Keep non-scalar
            // storage and any change in identity or type on the cold path.
            let scalar = |d: &super::StaticDecl| {
                !d.mutable
                    && matches!(
                        d.init,
                        Const::Bool { .. } | Const::Int { .. } | Const::Char { .. } | Const::Unit
                    )
            };
            if old.name != new.name || old.ty != new.ty || !scalar(old) || !scalar(new) {
                return None;
            }
            initializers.push(index);
        }
        // Logical equations affect admission, conversion and search. The
        // eraser sees only structural types, indices and the filled program.
        Some(EnvironmentChanges {
            signatures,
            initializers,
            definitions: !logic.same_interface,
            edited: logic.edited.clone(),
        })
    }
}

/// Validate the complete type, including fields that erasure removes.
/// The memo also rejects a by-value cycle without revisiting a subtree.
pub(super) fn foreign_value(
    p: &Program,
    t: &Ty,
    known: &mut std::collections::HashMap<String, bool>,
) -> bool {
    match t {
        Ty::Int { width, .. } => matches!(width, 8 | 16 | 32 | 64 | 128),
        Ty::Float { width } => matches!(width, 32 | 64),
        Ty::Bool => true,
        Ty::Named {
            name,
            args,
            indices,
            ..
        } if args.is_empty() && indices.is_empty() => {
            if let Some(ok) = known.get(name) {
                return *ok;
            }
            known.insert(name.clone(), false);
            let ok = p.structs.iter().find(|s| &s.name == name).is_some_and(|s| {
                s.c_abi
                    && s.type_params.is_empty()
                    && s.indices.is_empty()
                    && s.copy
                    && s.plain
                    && !s.linear
                    && s.drop.is_none()
                    && !s.fields.is_empty()
                    && s.fields.iter().all(|(_, t)| foreign_value(p, t, known))
            });
            known.insert(name.clone(), ok);
            ok
        }
        _ => false,
    }
}

fn check_foreign(k: &Kernel<'_>, st: &mut Store, sig: &FnSig) -> Chk<()> {
    need!(
        sig.type_params.is_empty() && sig.generic.is_empty(),
        Rule::CheckForeign,
        "defined extern functions cannot have generic parameters"
    );
    need!(
        sig.needs.is_empty(),
        Rule::CheckForeign,
        "defined extern functions cannot have a nonempty needs block"
    );
    let mut known = std::collections::HashMap::new();
    need!(
        sig.params
            .iter()
            .all(|(_, (m, t))| *m == Mode::Val && foreign_value(k.program, t, &mut known)),
        Rule::CheckForeign,
        "an extern parameter is not a conservative by-value type"
    );
    let FnResult::Owned { ty } = &sig.ret else {
        fail!(Rule::CheckForeign, "an extern result cannot be a place")
    };
    need!(
        matches!(ty,Ty::Tuple {elems, .. } if elems.is_empty())
            || foreign_value(k.program, ty, &mut known),
        Rule::CheckForeign,
        "an extern result is not a conservative value type"
    );
    if !sig.gives.is_empty() {
        let mut logic: Vec<_> = sig
            .params
            .iter()
            .map(|(x, (_, t))| (x.clone(), k.snap(st, t)))
            .collect();
        logic.push((sig.result.clone(), k.snap(st, ty)));
        let prop = LogicalTy::Ty {
            r#type: super::terms::mk::sort(st, 0),
        };
        for (x, a) in &sig.gives {
            need!(
                matches!(a, LogicalTy::Ty { r#type: t } if k.has_type(st,&logic,t,&prop)),
                Rule::CheckForeign,
                "an extern function gives only propositions"
            );
            logic.push((x.clone(), a.clone()));
        }
    }
    Ok(())
}

/// A represented tuple's snapshot binds each component at the universe
/// selected by its proof position. Check that telescope even for an unused
/// parameter or a function without a body. Only preceding binders are in scope.
fn check_tuple_signature(k: &Kernel<'_>, st: &mut Store, sig: &FnSig) -> Chk<()> {
    fn dependent(t: &Ty) -> bool {
        matches!(t, Ty::Tuple { elems, .. } if elems.iter().any(|u| u.is_logical() || dependent(u)))
    }
    if !sig.signature_types().any(dependent) {
        return Ok(());
    }
    let k = k.scoped(sig.type_params.clone());
    let mut logic = entry_logic(&k, st, sig);
    logic.extend(sig.gives.iter().take(sig.results).cloned());
    let sort = LogicalTy::Ty {
        r#type: mk::sort(st, 1),
    };
    for (i, t) in sig.signature_types().enumerate() {
        if !dependent(t) {
            continue;
        }
        let (ctx, snap) = if i < sig.params.len() {
            let n = sig.generic.len() + i;
            (&logic[..n], logic[n].1.clone())
        } else {
            (&logic[..], k.snap(st, t))
        };
        if let LogicalTy::Snap { s } = snap {
            let image = mk::shape_ty(st, s);
            need!(
                k.has_type(st, ctx, &image, &sort),
                Rule::TypesTupleDependent,
                "the dependent tuple's snapshot is ill-typed at its listed proof positions"
            );
        }
    }
    Ok(())
}

/// Checks decided by the declaration environment, initializers and
/// body-presence bits. Ordinary body contents must never be consulted
/// here: their judgments and the erased call graph have separate inputs.
///
/// `base` is the checked library the program extends, whose functions
/// come first. The laws its primitives rest on were proved when it was
/// built and are not proved again here: a stored library may hide the
/// definitions those proofs read.
fn declaration_checks(k: &Kernel<'_>, st: &mut Store, base: Option<&Program>) -> Chk<()> {
    let p = k.program;
    // termination by form (RFC 0044) and finite types (RFC 0045)
    super::founded::founded_ok(st, p)?;
    super::founded::finite_ok(p)?;
    bound_ok(p)?;
    copy_decls_ok(p, k.functions())?;
    phantom_decls_ok(k, st)?;
    let library = base.map_or(0, |b| b.fns.len());
    for (index, (name, sig, defined)) in k.functions().ordinary().enumerate() {
        if let Some(i) = sig.intrinsic {
            if defined {
                return Err(
                    CoreError::new(Rule::CheckPrim, "a primitive operation has a body")
                        .in_decl(name),
                );
            }
            if index < library {
                continue;
            }
            let under = k.scoped(sig.type_params.clone());
            if !intrinsic_ok(i, sig, &mut |t| under.phantom(st, t)) {
                return Err(CoreError::new(
                    Rule::CheckPrim,
                    "the signature is not the primitive operation's",
                )
                .in_decl(name));
            }
            if i.proved() {
                prim_bound_ok(k, st, i, sig).map_err(|e| e.in_decl(name))?;
            }
        }
    }
    // `types.logical.model.replace`: a struct's own model is its definition
    // read at its type parameters' logical variables and a snapshot, of the
    // model type, which names no model function
    for d in &p.structs {
        let Some(o) = &d.own else { continue };
        let fail = |detail: &str| Err(CoreError::new(Rule::CheckTrait, detail).in_decl(&d.name));
        let fns: Vec<String> = d
            .type_params
            .iter()
            .map(|a| super::kernel::model_fn_name(&a.name))
            .collect();
        if o.ty.any_var(st, &|x| fns.iter().any(|f| f == x)) {
            return fail("the model type names a model function");
        }
        let under = k.scoped(d.type_params.clone());
        let me = Ty::Named {
            name: d.name.clone(),
            args: d.type_params.iter().map(TyParam::arg).collect(),
            indices: d.indices.iter().map(|(x, _)| mk::var(st, x)).collect(),
            evidence: super::Evidence(
                (d.type_params.iter())
                    .flat_map(super::kernel::bound_evs)
                    .collect(),
            ),
        };
        let Some(shape) = under.shape_of_ty(st, &me) else {
            return fail("the struct has no snapshot type");
        };
        let mut xs = vec![];
        for a in &d.type_params {
            xs.push(mk::var(st, &a.name));
            if a.r#const {
                xs.push(mk::var(st, &super::kernel::fits_var(&a.name)));
                continue;
            }
            xs.push(mk::var(st, &super::kernel::model_name(&a.name)));
            xs.push(mk::var(st, &super::kernel::model_fn_name(&a.name)));
            xs.push(mk::var(st, &super::kernel::layout_name(&a.name)));
        }
        xs.push(mk::var(st, "s"));
        let f = super::kernel::c(st, &o.r#fn, &[]);
        let read = super::kernel::apps(st, f, xs);
        let l = [("s".to_string(), LogicalTy::Snap { s: shape })];
        if under
            .check(st, &l, &read, &LogicalTy::Ty { r#type: o.ty })
            .is_err()
        {
            return fail(
                "the model definition does not read the struct's snapshot into its model type",
            );
        }
    }
    for (name, sig) in p
        .fns
        .iter()
        .map(|(n, s)| (n, s))
        .chain(p.erased_fns.iter().map(|(n, (s, _))| (n, s)))
    {
        check_tuple_signature(k, st, sig).map_err(|e| e.in_decl(name))?;
    }
    for (name, (sig, body)) in &p.erased_fns {
        asm::instruction_sig(sig, body.is_some()).map_err(|e| e.in_decl(name))?;
        asm::forms_sig(k, st, sig).map_err(|e| e.in_decl(name))?;
    }
    for t in &p.traits {
        for (_, sig) in &t.members {
            asm::forms_sig(k, st, sig).map_err(|e| e.in_decl(&t.name))?;
        }
        if t.members.iter().any(|(_, sig)| sig.instruction.is_some()) {
            return Err(
                CoreError::new(Rule::AsmInstr, "a member of a trait is an instruction")
                    .in_decl(&t.name),
            );
        }
    }
    // `core.check.logical-results`: the logical results are among the gives
    for (name, sig, defined) in k.functions().ordinary() {
        asm::instruction_sig(sig, defined).map_err(|e| e.in_decl(name))?;
        asm::forms_sig(k, st, sig).map_err(|e| e.in_decl(name))?;
        if sig.c_abi && defined {
            check_foreign(k, st, sig).map_err(|e| e.in_decl(name))?;
        }
        if sig.results > sig.gives.len() {
            return Err(
                CoreError::new(Rule::CheckCall, "more logical results than gives").in_decl(name),
            );
        }
    }
    for d in &p.statics {
        let t = const_ty(&d.init)?;
        if k.norm_ty(st, &t) != k.norm_ty(st, &d.ty) {
            return Err(
                CoreError::new(Rule::CheckStatic, "the initializer has another type")
                    .in_decl(&d.name),
            );
        }
    }
    Ok(())
}

fn unadmitted(e: super::kernel::Unadmitted) -> CoreError {
    use crate::proof_kernel::FailedBinding;
    let error = CoreError::new(Rule::SyntaxDecls, e.why).in_decl(&e.decl);
    match e.binding {
        None => error,
        Some(FailedBinding::Leading(index, _)) => error.because(Cause::LogicalBinding(index)),
        Some(FailedBinding::Nested(term)) => error.because(Cause::NestedBinding(term)),
    }
}

fn check_program_bodies(
    st: &mut Store,
    p: &Program,
    search: Option<&dyn Search>,
    library: Option<&super::kernel::LibraryKernel>,
    plan: BodySchedule<'_>,
    session: Option<&mut Session>,
    // Going in, logic to start from. Coming out, the program's.
    kept_logic: Option<&mut Option<CheckedLogicEnv>>,
) -> Chk<Answers> {
    let base = match library {
        None => None,
        Some(lib) => Some(lib.prefix(st, p).ok_or_else(|| {
            CoreError::new(
                Rule::SyntaxDecls,
                "the program does not extend this checked library in its store",
            )
        })?),
    };
    let BodyIndex {
        functions,
        jobs: mut bodies,
        defined,
    } = function_bodies(p, base)?;
    super::names::none_reserved(&functions, p)?;
    super::consts::consts_ok(&functions, st, p, base)?;
    let p = &*super::any::prepare_types(&functions, st, p)?;
    // Match only after generating the trait-value declarations: a
    // body edit can change that set without changing a written signature.
    let old = session
        .as_deref()
        .and_then(|s| s.previous.as_ref())
        .filter(|old| old.same_base(st, p));
    let pinned = base.map_or(0, |lib| lib.definitions.len());
    let retained = old.map(|old| {
        let shared = old
            .environment
            .definitions
            .shared_prefix_len(&p.definitions);
        (&old.admission, pinned.max(shared))
    });
    // Elaboration is not trusted to say what its logic was made from, or
    // which definitions it only assumed.
    let left = kept_logic.as_ref().and_then(|l| l.as_ref()).filter(|l| {
        retained.is_none() && l.declared_after(st, p.inductives.iter(), p.reserved.iter())
    });
    if let Some(l) = left
        && l.assumed() > pinned
    {
        super::kernel::admit_prefix(st, p, l.assumed()).map_err(unadmitted)?;
    }
    let retained = retained.or(left.map(|l| (l, pinned)));
    let (k, logic) = Kernel::new_over(st, p, library, retained, functions);
    let admission_reused = logic.exact;
    if let Some(e) = k.admission_error() {
        return Err(unadmitted(e));
    }
    super::snaps::checked(&k, st, p, base.map_or(0, |lib| lib.snaps.len()))?;
    // Capture before declaration and body checks populate local caches.
    // Publish only if every remaining check succeeds.
    let admission = (session.is_some() && !admission_reused).then(|| k.fork_logic());
    if let Some(out) = kept_logic {
        *out = Some(k.fork_logic());
    }
    let changes = old.and_then(|old| {
        let delta = old.environment_changes(p, &logic)?;
        // A signature change can change erased status or call expansion.
        // Recheck declarations and cycles even if no body reads the edit.
        let same_set = old.defined == defined;
        let declarations = same_set && delta.unchanged();
        // Permission steps can also live in ordinary body storage.
        let graph = same_set
            && delta.signatures.is_empty()
            && bodies.iter().all(|b| {
                b.checked
                    || !b.sig.erased
                    || matches!(b.slot, Slot::Erased(_))
                    || old.bodies.get(b.name) == Some(b.body)
            });
        Some((delta, declarations, graph))
    });
    let declarations_reused = changes.as_ref().is_some_and(|(_, reuse, _)| *reuse);
    if !declarations_reused {
        declaration_checks(&k, st, base)?;
    }
    let erased_graph_reused = changes.as_ref().is_some_and(|(_, _, graph)| *graph);
    if !erased_graph_reused {
        let erased_bodies: Vec<_> = bodies
            .iter()
            .filter(|b| b.sig.erased)
            .map(|b| (b.name, b.body))
            .collect();
        erase::erased_acyclic(&p.traits, &p.impls, &erased_bodies)?;
    }
    // Implementation checking reads signatures, witnesses and the
    // pinned library prefix. Preserve its position after cycle diagnostics.
    let mut unchecked = vec![];
    if !declarations_reused {
        traits_ok(&k, st, base)?;
        unchecked = p
            .impls
            .iter()
            .skip(base.map_or(0, |b| b.impls.len()))
            .collect();
    }
    let impls = Impls::new(p, unchecked);
    if let Some(session) = session {
        // A partial, diagnostic-only pass must never publish judgments.
        let prefix = base.map_or(0, |b| b.bodies.len());
        let previous = session
            .previous
            .as_mut()
            .zip(changes.map(|(delta, _, _)| delta));
        let mut invalidated = Vec::new();
        let mut reads = Dependencies::default();
        let mut changed = Vec::new();
        let mut replay = Answers::new();
        let mut reused = 0;
        if let Some((old, delta)) = &previous {
            for job in &mut bodies {
                if job.checked {
                    continue; // the validated library prefix is never a client result
                }
                // The matching environment includes the entire erased_fns
                // row, including its body. Ordinary bodies compare by name.
                if matches!(job.slot, Slot::Erased(_))
                    || (erased_graph_reused && job.sig.erased)
                    || old.bodies.get(job.name) == Some(job.body)
                {
                    if delta.affects(job, &old.reads) {
                        invalidated.push(job.name);
                        continue;
                    }
                    job.checked = true;
                    reused += 1;
                    if let Some(terms) = old.solutions.get(job.name) {
                        replay.push((job.slot, terms.clone()));
                    }
                } else {
                    changed.push((job.name, job.body));
                }
            }
        }
        let mut fills = check_local(st, k, &impls, bodies, search, plan, Some(&mut reads))?;
        // Commit only after success. A changed body can refer to a new
        // layer, so even partial updates must advance the store lineage.
        if let Some((old, delta)) = previous {
            old.defined = defined;
            let mut edits = std::collections::HashSet::new();
            if let Some(logic) = admission {
                old.admission = logic;
                old.environment.definitions = p.definitions.frozen_prefix();
            }
            let previous_signatures = delta
                .signatures
                .iter()
                .map(|&i| {
                    let old_sig = &mut old.environment.fns[i].1;
                    (i, std::mem::replace(old_sig, p.fns[i].1.clone()))
                })
                .collect();
            if !delta.initializers.is_empty() {
                old.environment.statics = p.statics.clone();
            }
            if !invalidated.is_empty() {
                // A fresh judgment for the same syntax can keep its
                // lowering when all filled terms are unchanged too.
                let fresh: crate::intern::FxMap<_, _> = fills
                    .iter()
                    .map(|(slot, terms)| (slot.name(p), terms))
                    .collect();
                for name in invalidated {
                    old.reads.remove(name);
                    if old.solutions.get(name) != fresh.get(name).copied() {
                        edits.insert(name.to_owned());
                    }
                }
            }
            if !admission_reused || !delta.unchanged() || !changed.is_empty() {
                old.lineage = st.lineage();
                for (name, body) in changed {
                    edits.insert(name.to_owned());
                    old.bodies.insert(name.to_owned(), body.clone());
                }
            }
            if old.bodies.len() != p.bodies.len() - prefix {
                let live: std::collections::HashSet<_> = p
                    .bodies
                    .iter()
                    .skip(prefix)
                    .map(|(n, _)| n.as_str())
                    .collect();
                old.bodies.retain(|name, _| {
                    if live.contains(name.as_str()) {
                        true
                    } else {
                        edits.insert(name.clone());
                        false
                    }
                });
            }
            // A body can lose its last hole or disappear altogether.
            for name in &edits {
                old.solutions.remove(name);
                old.reads.remove(name);
            }
            session.changed = Some(Changes {
                previous_signatures,
                bodies: edits,
                initializers: delta.initializers,
                declarations_reused,
                erased_graph_reused,
            });
        } else {
            session.changed = None;
            session.previous = Some(Snapshot::capture(
                st,
                p,
                prefix,
                defined,
                admission.unwrap_or_else(|| {
                    session
                        .previous
                        .take()
                        .expect("retained admission")
                        .admission
                }),
            ));
        }
        let snapshot = session.previous.as_mut().unwrap();
        snapshot.reads.extend(reads);
        for (slot, terms) in &fills {
            snapshot
                .solutions
                .insert(slot.name(p).to_owned(), terms.clone());
        }
        session.admission_reused = admission_reused;
        session.definition_reuse = (logic.count - pinned, p.definitions.len() - logic.count);
        session.reused = reused;
        fills.append(&mut replay);
        return Ok(fills);
    }
    check_local(st, k, &impls, bodies, search, plan, None)
}

// Only the outer scheduled check owns the signature log. A search may
// itself call check_fn_with on the same kernel or one of its scoped views.
fn check_job(
    k: &Kernel<'_>,
    st: &mut Store,
    name: &str,
    sig: &FnSig,
    body: &Stmt,
    search: Option<&dyn Search>,
) -> Chk<BodyResult> {
    k.checking(name);
    let result = check_recorded(k, st, sig, body, search);
    let (signatures, ran) = k.take_reads();
    let mut result = result?;
    result.reads.signatures = signatures;
    result.reads.ran = ran;
    Ok(result)
}

/// Check the implementations, then the bodies. All of them are
/// independent jobs of one pass, so that no worker waits between the two.
/// The first error is that of the earliest job.
fn check_local(
    st: &mut Store,
    mut k: Kernel<'_>,
    impls: &Impls<'_>,
    bodies: Vec<Body<'_>>,
    search: Option<&dyn Search>,
    plan: BodySchedule<'_>,
    mut dependencies: Option<&mut Dependencies>,
) -> Chk<Answers> {
    let tracking = dependencies.is_some();
    let mut record = |name: &str, reads: BodyReads| {
        if !reads.is_empty()
            && let Some(map) = &mut dependencies
        {
            map.insert(name.to_owned(), reads);
        }
    };
    let mut out = vec![];
    let schedule = plan.schedule;
    let reorder = schedule.requests.is_some() || proverb_work::workers(schedule.threads) > 1;
    let first = impls.unchecked.len();
    if reorder && first + bodies.iter().filter(|b| !b.checked).take(2).count() > 1 {
        use super::ids::{Ids, Moved};
        use std::sync::Arc;
        let parent = Arc::new(std::mem::take(st));
        *st = Store::over_sealed(parent.clone());
        let mut jobs = bodies;
        // Record dense pending positions during compaction. Library and
        // replayed judgments own no work. A declaration may own multiple
        // pending bodies, including generated ones.
        let mut positions = crate::intern::JobPositions::default();
        let mut keys = Vec::new();
        jobs.retain(|b| {
            if b.checked {
                return false;
            }
            if schedule.requests.is_some() {
                let key = plan.key(b.name);
                positions.insert(key, first + keys.len());
                keys.push(key);
            }
            true
        });
        let locate = |key: &[u8; 32], offset| positions.get(key, offset);
        let jobs = &jobs;
        let shared = &parent;
        // Each worker copies the admitted logic once. Its cached
        // judgments and telescope never leave its own term store.
        let logic = k.shared();
        let result = schedule.ordered_with_index(
            first + jobs.len(),
            |i| match i.checked_sub(first) {
                None => plan.key(impl_owner(impls.unchecked[i])),
                Some(i) => keys
                    .get(i)
                    .copied()
                    .unwrap_or_else(|| plan.key(jobs[i].name)),
            },
            Some(&locate),
            || {
                let worker = logic.worker();
                move || {
                    let mut kernel = worker();
                    if tracking {
                        kernel.record_reads();
                    }
                    move |i: usize| {
                        // A declaration's own terms, most of them its proofs
                        // unfolded and reduced, go when it is checked, and
                        // with them what the kernel kept about them.
                        let mut local = Store::over_sealed(shared.clone());
                        let Some(i) = i.checked_sub(first) else {
                            kernel.scope.clear();
                            kernel.checking(impl_owner(impls.unchecked[i]));
                            impl_ok(&kernel, &mut local, impls, impls.unchecked[i])?;
                            // Only bodies record what they read.
                            kernel.take_reads();
                            return Ok(None);
                        };
                        let job = &jobs[i];
                        kernel.scope = super::any::fn_scope(&mut local, job.sig, job.body);
                        let BodyResult { mut fills, reads } =
                            check_job(&kernel, &mut local, job.name, job.sig, job.body, search)?;
                        if fills.is_empty() {
                            return Ok(Some((reads, None)));
                        }
                        // Only escaping terms need to leave the worker.
                        // Keep checking other bodies while the reducer
                        // interns these terms in declaration order.
                        let mut terms = Store::over_sealed(shared.clone());
                        let mut moved = Moved::new(&local, &mut terms);
                        for term in fills.terms_mut() {
                            *term = moved.tm(*term);
                        }
                        Ok(Some((reads, Some((terms, fills)))))
                    }
                }
            },
            |i, result: Chk<_>| {
                let Some(i) = i.checked_sub(first) else {
                    return result.map(|_| ());
                };
                let job = &jobs[i];
                match result.map(|done| done.expect("a body has a result")) {
                    Ok((reads, Some((terms, mut fills)))) => {
                        record(job.name, reads);
                        let mut moved = Moved::new(&terms, st);
                        for term in fills.terms_mut() {
                            *term = moved.tm(*term);
                        }
                        out.push((job.slot, fills));
                    }
                    Ok((reads, None)) => record(job.name, reads),
                    Err(e) => return Err(e.in_decl(job.name)),
                }
                Ok::<_, CoreError>(())
            },
        );
        // A failed worker pass must not grow the next revision's lineage either.
        if tracking {
            st.rejoin(parent);
        }
        result?;
        return Ok(out);
    }
    for i in &impls.unchecked {
        k.checking(impl_owner(i));
        impl_ok(&k, st, impls, i)?;
    }
    if tracking {
        k.record_reads();
    }
    for Body {
        signature: _,
        slot,
        name,
        sig,
        body,
        checked,
    } in bodies
    {
        if checked {
            continue;
        }
        k.scope = super::any::fn_scope(st, sig, body);
        match check_job(&k, st, name, sig, body, search) {
            Ok(BodyResult { fills, reads }) => {
                record(name, reads);
                if !fills.is_empty() {
                    out.push((slot, fills));
                }
            }
            Err(e) => return Err(e.in_decl(name)),
        }
    }
    Ok(out)
}

/// The logical indices of a type, at any depth, in order: those of each
/// named and associated type, after those of its arguments
/// (`logic.transport`).
fn indices_of(t: &Ty) -> Vec<Tm> {
    let mut out = vec![];
    collect_indices(t, &mut out);
    out
}

fn collect_indices(t: &Ty, out: &mut Vec<Tm>) {
    match t {
        Ty::Ptr { target: e } | Ty::Array { elem: e, .. } | Ty::Slice { elem: e } => {
            collect_indices(e, out)
        }
        Ty::Tuple { elems, .. } => elems.iter().for_each(|e| collect_indices(e, out)),
        Ty::Named { args, indices, .. } | Ty::Assoc { args, indices, .. } => {
            args.iter().for_each(|e| collect_indices(e, out));
            out.extend(indices.iter().copied());
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
            params.iter().for_each(|e| collect_indices(e, out));
            collect_indices(ret, out);
        }
        _ => {}
    }
}

/// `t` with its logical indices, in the order of [`indices_of`], replaced
/// by `vs`; the indices past the end of `vs` are kept.
fn with_indices(t: &Ty, vs: &[Tm]) -> Ty {
    let mut it = vs.iter().copied();
    put_indices(t, &mut it)
}

fn put_indices(t: &Ty, vs: &mut dyn Iterator<Item = Tm>) -> Ty {
    let each = |ts: &[Ty], vs: &mut dyn Iterator<Item = Tm>| -> Vec<Ty> {
        ts.iter().map(|e| put_indices(e, vs)).collect()
    };
    match t {
        Ty::Ptr { target } => Ty::Ptr {
            target: Box::new(put_indices(target, vs)),
        },
        Ty::Array { elem, len } => Ty::Array {
            elem: Box::new(put_indices(elem, vs)),
            len: len.clone(),
        },
        Ty::Slice { elem } => Ty::Slice {
            elem: Box::new(put_indices(elem, vs)),
        },
        Ty::Tuple { elems, proofs } => Ty::Tuple {
            elems: each(elems, vs),
            proofs: proofs.clone(),
        },
        Ty::Named {
            name,
            args,
            indices,
            ..
        } => {
            let args = each(args, vs);
            Ty::Named {
                name: name.clone(),
                args,
                indices: indices.iter().map(|i| vs.next().unwrap_or(*i)).collect(),
                evidence: Default::default(),
            }
        }
        Ty::Assoc {
            r#trait,
            name,
            args,
            indices,
            ..
        } => {
            let args = each(args, vs);
            Ty::Assoc {
                r#trait: r#trait.clone(),
                name: name.clone(),
                args,
                indices: indices.iter().map(|i| vs.next().unwrap_or(*i)).collect(),
                evidence: Default::default(),
            }
        }
        Ty::FnPtr { modes, params, ret } => {
            let params = each(params, vs);
            Ty::FnPtr {
                modes: modes.clone(),
                params,
                ret: Box::new(put_indices(ret, vs)),
            }
        }
        Ty::ExternFn { params, ret } => {
            let params = each(params, vs);
            Ty::ExternFn {
                params,
                ret: Box::new(put_indices(ret, vs)),
            }
        }
        _ => t.clone(),
    }
}
