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
mod readers;

use super::conditions::SNAPSHOT;
use super::context::{
    Access, Content, Hold, HoldKind, JoinSig, Joins, Local, RPlace, RProj, Root, Sep, Shared, State,
};
use super::erase;
use super::fill::{found_index, found_param};
use super::followed::Logic;
use super::snaps::SnapDecl;
use super::terms::{Terms, View, mk};
use crate::layered::LayeredVec;
use proverb_store::terms::Store;
use readers::Readers;
use std::borrow::Cow;
use std::sync::Arc;
type TT = super::TmTree;
use super::kernel::{EnumAt, Inst, Kernel, Lookups, covers, field_name, final_name, lookup};
use super::lookup::declared;
use super::names;
use super::naming::{Naming, Row, Table};
use super::retyped::{Retyped, Revision};
use super::{
    AddrSum, Arg, BodyRow, Callee, Const, EnumDecl, FnResult, FnSig, Join, LArg, LEFT_SIDE, List,
    Listed, LogicalTy, MemAddr, Mode, Name, Operand, OperandForm, Place, Program, RIGHT_SIDE, RVal,
    Register, Stmt, Target, Tm, Ty, TyParam, exactly, other_side,
};
use crate::proof_kernel::{AdmissionReuse, CheckedLogicEnv, LogicRows};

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
pub(super) fn const_ty(c: &Const) -> Chk<Ty> {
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

/// The proofs found for the holes of a body.
#[derive(Default)]
struct Filled {
    /// Each with its hole, in the order they were found.
    terms: Vec<(u32, Tm)>,
    /// By hole, the first one found for it.
    of: proverb_store::fx::FxMap<u32, Tm>,
}

impl Filled {
    fn get(&self, hole: u32) -> Option<Tm> {
        self.of.get(&hole).copied()
    }

    /// Take `term` for `hole`, in place of any that was found for it.
    fn replace(&mut self, hole: u32, term: Tm) {
        self.terms.retain(|e| e.0 != hole);
        self.of.insert(hole, term);
        self.terms.push((hole, term));
    }

    fn extend(&mut self, terms: impl IntoIterator<Item = (u32, Tm)>) {
        for (hole, term) in terms {
            self.of.entry(hole).or_insert(term);
            self.terms.push((hole, term));
        }
    }
}

/// What an arm of a `case` knows (`armFacts`): each payload component as a
/// new logical variable, and `h : @(t === V(y..))`.
/// What a jump to a join point found: the locals that differ from the
/// join point's, and the locals moved-out at it.
#[derive(Debug, Clone)]
struct Jump {
    differ: Vec<String>,
    moved: Vec<String>,
    /// Include unchanged partial locals too: another jump may change one.
    partly: Vec<(String, Content)>,
    /// Names unavailable at the join statement, including closed variables.
    extra_names: Vec<String>,
    /// Where the join point leaves its common facts to elaboration
    /// (`elab.join.common`): what this jump knew.
    edge: Option<Edge>,
}

/// One arrival at a join point whose common facts elaboration finds: the
/// hole the jump leaves for their proofs, what it passes for everything
/// else, the facts in scope there, and each listed place's content with the
/// variable naming it at the join.
#[derive(Debug, Clone)]
struct Edge {
    hole: u32,
    /// The proofs this jump passes for the parameters that state none
    /// ([`Checker::unstated`]).
    named: Vec<Tm>,
    passed: Inst,
    logic: Logic,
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

/// Whether a listed place is the local `x` or a field below it.
fn lists(listed: &[Listed], x: &str) -> bool {
    listed.iter().any(|l| l.place == x)
}

fn listed_place(l: &Listed) -> RPlace {
    RPlace {
        root: Root::Loc(l.place.clone()),
        path: l.fields.iter().cloned().map(RProj::Field).collect(),
    }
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

/// A place that a call uses, how, and where it stands in the call's
/// arguments: for a part of an argument lent by `&mut`, the parameter and
/// the components and sides that lead to the part (`Use`).
struct Use {
    place: RPlace,
    mode: Mode,
    way: Vec<String>,
}

impl Use {
    fn parts(&self) -> (&RPlace, Mode, &[String]) {
        (&self.place, self.mode, &self.way)
    }
}

impl From<(RPlace, Mode)> for Use {
    fn from((place, mode): (RPlace, Mode)) -> Self {
        Self {
            place,
            mode,
            way: vec![],
        }
    }
}

/// The ways first part at the two sides of a `Merged`: the callee uses one
/// of the places at a time (`core.check.merged`).
fn ways_merged(a: &[String], b: &[String]) -> bool {
    let parted = a.iter().zip(b).find(|(f, g)| f != g);
    parted.is_some_and(|(f, g)| other_side(f) == Some(g))
}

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
    search_facts: Vec<(String, Tm, Tm)>,
    fills: Filled,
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
    // Positions stay local to a checked environment. A position holds
    // another declaration only after a change is reported there.
    statics: Lookups,
    signatures: Lookups,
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
        let Some(index) = k.program.static_position(name) else {
            self.statics.missed = true;
            return None;
        };
        if !self.statics.found.contains(&index) {
            self.statics.found.push(index);
        }
        Some(&k.program.statics[index])
    }
}

/// The logic and recorded data available at a proof hole. Changes to the
/// admitted logic already invalidate the enclosing declaration environment.
/// Initializers can change independently, so record each lookup by name.
pub struct SearchContext<'a, 'p> {
    /// Elaboration-only companions to instantiated facts, keyed by
    /// binder and concrete proposition. Never part of Core evidence.
    pub facts: &'a [(String, Tm, Tm)],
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
    pub(super) fn apply(&self, st: &mut Store, snaps: &LayeredVec<SnapDecl>, body: &mut Stmt) {
        body.fill(st, snaps, &self.terms);
        self.add(st, body);
    }

    /// Write in all but the terms.
    pub(super) fn add(&self, st: &Store, body: &mut Stmt) {
        body.splice(st, &self.splices, &self.defines);
    }

    /// Whether more than terms was found: parameters and arguments that the
    /// body has no place for yet.
    pub(super) fn adds(&self) -> bool {
        !self.splices.is_empty() || !self.defines.is_empty()
    }

    /// Writes the terms, given each id of the body.
    pub(super) fn writer<'a>(
        &'a self,
        st: &'a mut Store,
        snaps: &'a LayeredVec<SnapDecl>,
    ) -> impl super::ids::Ids + 'a {
        super::fill::Fill::new(st, snaps, &self.terms)
    }

    fn is_empty(&self) -> bool {
        self.terms.is_empty() && self.splices.is_empty() && self.defines.is_empty()
    }

    pub(super) fn terms(&self) -> impl Iterator<Item = &Tm> {
        let defines = self.defines.iter().flat_map(|e| &e.1);
        (self.terms.iter().map(|e| &e.1))
            .chain(self.splices.iter().flat_map(|e| &e.1))
            .chain(defines.map(|d| &d.1))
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
    /// What it passes for each parameter whose proposition is left to
    /// elaboration, in order.
    pub named: &'a [Tm],
    pub fresh: Vec<usize>,
    pub contents: &'a [(Tm, String)],
}

/// Which proposition of a signature, by position.
#[derive(Clone, Copy)]
enum Stated {
    Needs(usize),
    Gives(usize),
}

impl Stated {
    fn of(self, sig: &FnSig) -> Option<&LogicalTy> {
        match self {
            Stated::Needs(i) => sig.needs.get(i).map(|q| &q.ty),
            Stated::Gives(i) => sig.gives.get(i).map(|g| &g.1),
        }
    }
}

/// What a call's condition is called where it has no name of its own: by
/// the hole that proves it.
pub fn condition_name(hole: u32) -> String {
    format!("?{hole}")
}

/// Elaboration's search for the proofs it leaves as holes (`elab.hole`):
/// asked where a hole stands, with the facts in scope there and the
/// proposition to prove. The checker checks the proof it returns as it
/// checks a written one, so a search can make a program fail, never pass
/// wrongly.
pub trait Search: Sync {
    /// Whether [`Search::public_fact`] has source information for `name`.
    fn has_public(&self, _st: &Store, _l: &[(String, LogicalTy)], _name: &str) -> bool {
        false
    }

    /// The proposition that a call states for `name` (one it gives, or the
    /// condition a hole of it proves, by [`condition_name`]), in the types
    /// that the source names. `inst` and `template` are those of the
    /// declaration, before instantiation.
    fn public_fact(
        &self,
        _k: &Kernel<'_>,
        _st: &mut Store,
        _l: &[(String, LogicalTy)],
        _name: &str,
        _inst: &Inst,
        _template: Tm,
    ) -> Option<super::kernel::PublicTm> {
        None
    }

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

    /// Explain a goal the kernel rejected after search returned a candidate.
    /// This is only for diagnostics on plain holes. It never changes the
    /// result of checking the candidate.
    fn rejected_goal(&self, _st: &Store, _a: &LogicalTy) -> Option<Why> {
        None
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
    /// What each proof an arrival passes by name ([`CommonEdge::named`])
    /// proves after the join, or `None` where the arrivals do not agree.
    pub named: Vec<Option<Tm>>,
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
            search_facts: vec![],
            fills: Filled::default(),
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
    /// arrival binds to the place's content there (`core.check.join`), and
    /// that of a local with listed fields has them at their variables.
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
                    self.search.is_some() && y.as_ref().is_some_and(|y| lists(listed, y))
                });
            let mut vs: Vec<(u32, Tm)> = vec![];
            if !mine.is_empty() {
                let at = self.at_listed(s.clone(), listed)?;
                for (i, y) in mine {
                    if let Some(y) = y
                        && let Some(Content::Whole(t)) = at.lookup(&y).map(|l| &l.content)
                    {
                        vs.push((i, *t));
                    }
                }
            }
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
        let k = self.k;
        let _within = k.within(&s.logic);
        let vs = self.nows_here(s, t.holes(self.st))?;
        let t = t.fill_values(self.st, self.k.snaps(), &vs);
        let mut context = SearchContext {
            facts: &self.search_facts,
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
            let known = open.iter().map(|i| Some((*i, self.fills.get(*i)?)));
            if let Some(known) = known.collect::<Option<Vec<_>>>() {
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
        if let Some(p) = self.fills.get(id) {
            return Ok(p);
        }
        context.hole = Some(id);
        context.request = matches!(self.st.tm_view(t), View::App { .. }).then_some(t);
        let found = match self.search {
            Some(f) => f.solve_or_why(context, self.st, &s.logic, a),
            None => Err(None),
        };
        let missing = |why: Option<Why>| {
            let mut e = CoreError::new(
                Rule::ElabHole,
                "no fact in scope proves what the hole needs",
            )
            .because(Cause::Hole(id));
            e.why = why.map(Box::new);
            e
        };
        let p = match found {
            Ok(p) => p,
            Err(why) => return Err(missing(why.or_else(|| self.is_false(s, a)))),
        };
        if let Err(e) = self.k.check(self.st, &s.logic, &p, a) {
            if matches!(self.st.tm_view(t), View::Hole { .. })
                && let Some(why) = self.search.and_then(|f| f.rejected_goal(self.st, a))
            {
                return Err(missing(Some(why)));
            }
            return Err(CoreError::new(
                Rule::ElabHole,
                format!("the proof found for the hole does not prove it: {e}"),
            )
            .because(Cause::Hole(id)));
        }
        self.fills.extend([(id, p)]);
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
        let prop = match self.fills.get(id) {
            Some(prop) => prop,
            None => {
                let mut open = r#type.holes(self.st);
                open.extend(value.holes(self.st));
                let vs = self.nows_here(s, open)?;
                let value = value.fill_values(self.st, self.k.snaps(), &vs);
                let context = SearchContext {
                    facts: &self.search_facts,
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
                self.fills.extend([(id, prop)]);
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
                .map(|q| q.name)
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
            indices: indices.into(),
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
            (RProj::Field(f), RProj::Field(g)) if other_side(f) == Some(g) => Some(Sep::Overlap),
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
        a: (&RPlace, Mode, &[String]),
        rest: impl Iterator<Item = (&'r RPlace, Mode, &'r [String])>,
        mut us: &'u [Tm],
    ) -> Chk<&'u [Tm]> {
        for b in rest {
            if a.1 == Mode::Shr && b.1 == Mode::Shr || ways_merged(a.2, b.2) {
                continue;
            }
            match (self.place_sep(a.0, b.0), us.split_first()) {
                (Some(Sep::Disjoint), _) => {}
                (Some(Sep::Given(p)), Some((u, rest_us))) => {
                    let u = self.term_here(s, u, &p)?;
                    need!(
                        self.k.has_type_in(self.st, &s.logic, &u, &p),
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
    fn apart_all(&mut self, s: &State, uses: &[Use], us: &[Tm]) -> Chk<()> {
        let mut us = us;
        for (i, a) in uses.iter().enumerate() {
            let later = uses[i + 1..].iter().map(Use::parts);
            us = self.apart_from(s, a.parts(), later, us)?;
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

    /// `MarkedClosed`.
    fn marked_closed(&mut self, s: &State, marked: &super::send::Marked) -> bool {
        marked.types.iter().all(|t| Self::ty_closed(self.st, s, t))
            && marked.terms.iter().all(|t| self.tm_closed(s, t))
    }

    /// The parameters that the implementations this evidence names bound
    /// `Closed` are given what is closed (`core.any.witness`).
    fn evidence_closed(&mut self, s: &State, evs: &[super::Ev]) -> Chk<()> {
        let mut marked = super::send::Marked::default();
        for e in evs {
            self.k.marked_evidence(self.st, e, &mut marked);
        }
        need!(
            self.marked_closed(s, &marked),
            Rule::AnyWitness,
            "an implementation bounds a parameter Closed, and its argument is not closed"
        );
        Ok(())
    }

    /// A value is built of a type whose declaration bounds a parameter
    /// `Closed` only with closed arguments (`Decls.markedArgs`).
    fn closed_built(&mut self, s: &State, t: &Ty) -> Chk<()> {
        let mut marked = super::send::Marked::default();
        self.k.marked_args(self.st, t, &mut marked);
        need!(
            self.marked_closed(s, &marked),
            Rule::AnyWitness,
            "a type bounds a parameter Closed, and its argument is not closed"
        );
        Ok(())
    }

    /// `ClosedArgs`: `Closed` is a bound, checked where a bound is.
    fn closed_args(&mut self, s: &State, fs: &FnSig, f: &Target) -> Chk<()> {
        need!(
            fs.type_params.iter().zip(&f.types).all(|(q, t)| !fs
                .closed
                .iter()
                .any(|x| q.name == *x)
                || Self::ty_closed(self.st, s, t)),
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
        self.evidence_closed(s, &f.evidence)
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
                .all(|((c, b), e)| k.proves_bound(self.st, e, c, b)),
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
            cs.iter()
                .all(|t| k.type_level_ok(self.st, &s.logic, t, false)),
            Rule::LevelCheck,
            "a hidden type must be ordinary"
        );
        need!(
            super::any::in_any(&[], binders)
                .iter()
                .zip(cs)
                .all(|(q, c)| k.has_classes(self.st, q, c)),
            Rule::AnyConstruct,
            "a witness lacks a class its binder asks for"
        );
        let terms: Vec<(String, Tm)> = ts
            .iter()
            .enumerate()
            .map(|(j, t)| (super::any_logical(0, j), *t))
            .collect();
        need!(
            ls.iter().zip(ts).all(|(a, t)| {
                let a = a.subst(self.st, &terms);
                k.has_type_in(self.st, &s.logic, t, &a)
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
            RProj::Fixed(width, _) => match t {
                Ty::Slice { elem } => self.through(
                    &Ty::Array {
                        elem: elem.clone(),
                        len: width.clone(),
                    },
                    rest,
                ),
                _ => false,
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
            RProj::Fixed(width, _) => match t {
                Ty::Slice { elem } => Some(Ty::Array {
                    elem: elem.clone(),
                    len: width.clone(),
                }),
                _ => None,
            },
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

    /// `Writes`: a write through a payload a `case` fixed first sets the
    /// place to the arm's value of it, and one in a side of a `Merged` leaves
    /// nothing known of the other (`core.check.merged`).
    fn writes(&mut self, s: State, p: &RPlace, c: Content) -> Chk<State> {
        let mut s = match s.payload_under(p) {
            None => self.writes_here(s, p, c)?,
            Some((q, value)) => {
                let s0 = self.writes_here(s, &q, Content::Whole(value))?;
                self.writes_here(s0, p, c)?
            }
        };
        for i in 0..p.path.len() {
            if let RProj::Field(f) = &p.path[i]
                && let Some(g) = other_side(f)
            {
                s = self.unknown(s, p, i, g)?;
            }
        }
        Ok(s)
    }

    /// `Unknown`: gives the side `g`, beside the step `i` of the path of `p`,
    /// a content of which nothing is known.
    fn unknown(&mut self, s: State, p: &RPlace, i: usize, g: &str) -> Chk<State> {
        let mut path = p.path[..i].to_vec();
        path.push(RProj::Field(g.into()));
        let Root::Loc(x) = &p.root else {
            fail!(Rule::CheckMerged, "a side of a static")
        };
        let mut ty = match s.lookup(x) {
            Some(l) => l.ty.clone(),
            None => fail!(Rule::Ctx, "no local {x}"),
        };
        for j in &path {
            ty = self.step_ty(&ty, j);
        }
        let w = self.fresh(&s)?;
        let s = s.add_logic([(w.clone(), self.k.snap(self.st, &ty))]);
        let root = p.root.clone();
        let content = Content::Whole(var(self.st, &w));
        self.writes_here(s, &RPlace { root, path }, content)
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
        let own = match &f.callee {
            Callee::Member { args, .. } => &args[..],
            Callee::Fn { .. } => &[],
        };
        need!(
            own.iter()
                .chain(&f.types)
                .all(|t| !self.k.lent_only(self.st, t)),
            Rule::CheckMerged,
            "a type that is only lent is given for a type parameter"
        );
        need!(
            super::kinds_match(type_params, &f.types),
            Rule::CheckConst,
            "a const argument stands for a type, or a type for a const argument"
        );
        need!(
            self.k.levels_ok(self.st, l, type_params, &f.types)
                && f.evidence
                    .iter()
                    .all(|e| self.k.evidence_levels_ok(self.st, l, e)),
            Rule::LevelCheck,
            "a type argument has the wrong level"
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
        let sigma: Vec<(Name, Ty)> = type_params
            .iter()
            .map(|q| q.name)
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
                self.k.proves_bound(self.st, e, t, &b)
            }),
            Rule::CheckEvidence,
            "the evidence for a type argument's bound does not prove it"
        );
        // a type parameter brings the exact type of its argument
        need!(
            f.types.iter().all(|t| self.k.has_exact(self.st, l, t)),
            Rule::TypeExact,
            "a type argument names records"
        );
        need!(
            type_params
                .iter()
                .zip(&f.types)
                .all(|(q, t)| !q.phantom || self.k.phantom(self.st, t)),
            Rule::TypesClassPhantom,
            "a type argument bounded Phantom has a runtime representation"
        );
        need!(
            type_params
                .iter()
                .zip(&f.types)
                .all(|(q, t)| self.k.has_classes(self.st, q, t)),
            Rule::CheckInstance,
            "a type argument lacks a class its parameter asks for"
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
    /// result, of type `r`, of a call of `f`, declared as `fs`, its
    /// parameters bound by `inst` (`Logic.resultTy`): defined as the value a
    /// primitive operation computes, where the logic states one
    /// (`core.ctx`).
    fn result_ty(&mut self, f: &super::Callee, fs: &FnSig, inst: &Inst, r: &Ty) -> LogicalTy {
        let snap = self.k.snap(self.st, r);
        let value = match f {
            super::Callee::Fn { g } => self.k.result_value(self.st, g, fs, r),
            super::Callee::Member { .. } => result_value(self.st, fs, r),
        };
        match value {
            Some(v) => LogicalTy::Defined {
                r#type: Arc::new(snap),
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
                        Content::Whole(k.part(self.st, w, &RProj::Field(e.0.to_string()))),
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
            Place::Stat { x } => match self.reads.lookup(k, x).filter(|d| !d.shared) {
                Some(d) => Ok((
                    RPlace::root(Root::Stat(x.clone())),
                    Cow::Owned(d.ty.clone()),
                    Cow::Owned(Content::Whole(k.static_value(self.st, d))),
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
                    k.has_type_in(self.st, &s.logic, &proof, &want),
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
            Place::Fixed { p, width, proof } => {
                use super::kernel::{eq, len_term, usize_max};
                let (rp, t, c) = self.place_in(s, p)?;
                let (Ty::Slice { elem }, Content::Whole(w)) = (&*t, &*c) else {
                    fail!(Rule::CheckArrayLoan, "an array loan needs a whole slice")
                };
                let sized = match width {
                    super::Len::Lit { n } => u128::from(*n) <= usize_max(k.usize()),
                    super::Len::Param { name } => {
                        let v = k.const_param(self.st, name);
                        let of = k.snap(
                            self.st,
                            &Ty::Int {
                                width: k.usize(),
                                signed: false,
                                size: true,
                            },
                        );
                        k.has_type(self.st, &s.logic, &v, &of)
                    }
                };
                need!(sized, Rule::CheckArrayLoan, "the width does not fit usize");
                let count = k.count(self.st, &t, w);
                let n = len_term(self.st, width);
                let nat = mk::c(self.st, "Nat", &[]);
                let want = LogicalTy::Ty {
                    r#type: eq(self.st, nat, count, n),
                };
                let proof = self.term_here(s, proof, &want)?;
                need!(
                    k.has_type(self.st, &s.logic, &proof, &want),
                    Rule::CheckArrayLoan,
                    "the length is not the array width"
                );
                let j = RProj::Fixed(width.clone(), proof);
                let part = k.part_written(self.st, &t, w, &j);
                Ok((
                    rp.push(j),
                    Cow::Owned(Ty::Array {
                        elem: elem.clone(),
                        len: width.clone(),
                    }),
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
                    k.has_type_in(self.st, &s.logic, &proof, &want),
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
                    !k.is_unsized(self.st, &t),
                    Rule::CtxUnsized,
                    "an unsized place is not copied"
                );
                need!(
                    !k.lent_only(self.st, &t),
                    Rule::CheckMerged,
                    "a place that is only lent is not copied"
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
                    !k.is_unsized(self.st, &t),
                    Rule::CtxUnsized,
                    "an unsized place is not moved"
                );
                need!(
                    !k.lent_only(self.st, &t),
                    Rule::CheckMerged,
                    "a place that is only lent is not moved"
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
                    !k.is_unsized(self.st, &t),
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
                    k.has_type_in(self.st, &s.logic, &v, &of),
                    Rule::CheckConst,
                    "{n} is not a const parameter in scope"
                );
                Ok((t, v, s))
            }
            Operand::OffsetOf { record, field } => {
                let t = Ty::Int {
                    width: k.usize(),
                    signed: false,
                    size: true,
                };
                let Some(v) = k.offset_of(self.st, record, field) else {
                    fail!(Rule::CheckConst, "no such record field")
                };
                let of = k.snap(self.st, &t);
                need!(
                    k.has_type(self.st, &s.logic, &v, &of),
                    Rule::CheckConst,
                    "invalid field offset"
                );
                Ok((t, v, s))
            }
            Operand::FnAddr {
                g,
                types,
                indices,
                evidence,
            } => {
                let Some(sig) = k.sig(
                    self.st,
                    &super::Callee::Fn {
                        g: g.clone().into(),
                    },
                    evidence,
                ) else {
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
                    callee: super::Callee::Fn {
                        g: g.clone().into(),
                    },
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
                let modes = sig.params.iter().map(|q| q.1.0).collect();
                let t = if sig.c_abi {
                    Ty::ExternFn { modes, params, ret }
                } else {
                    Ty::FnPtr { modes, params, ret }
                };
                Ok((t, k.fn_addr(self.st, g), s))
            }
            Operand::StaticAddr { p } => {
                let (rp, t, c) = self.place(&s, p)?;
                let Root::Stat(x) = &rp.root else {
                    fail!(Rule::CheckStaticAddr, "the place is not in a static")
                };
                need!(
                    !k.is_static_mut(x),
                    Rule::CheckStaticAddr,
                    "the place is in a `static mut`"
                );
                let Content::Whole(v) = c else {
                    fail!(Rule::CheckStaticAddr, "the place is not whole")
                };
                need!(
                    !t.is_logical(),
                    Rule::CheckStaticAddr,
                    "the place has no address"
                );
                let target = Box::new(t);
                Ok((Ty::Static { target }, v, s))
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
        l: &Logic,
        actual: &Ty,
        expected: &Ty,
        rule: Rule,
        detail: impl FnOnce() -> String,
    ) -> Chk<()> {
        let k = self.k;
        let _within = k.within(l);
        if self.k.conv_ty(self.st, l, actual, expected) {
            return Ok(());
        }
        let mut error = CoreError::new(rule, detail());
        if apart_from_indices(actual, expected) {
            error = error.because(Cause::RecordIndices);
        } else if apart_from_proofs(actual, expected) {
            error = error.because(Cause::PointerProofs);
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
    ) -> Chk<(State, Inst, Writes, Vec<Use>, Uses)> {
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
                    used.extend(u.into_iter().map(Use::from));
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
                        Cause::LentExclusively,
                        "the place passed for {x} is held by &mut"
                    );
                    let w = k.subst_ty(self.st, &inst, p);
                    self.require_type(&s.logic, &t, &w, Rule::CheckCall, || {
                        format!("the argument for {x} has another type")
                    })?;
                    inst = inst.bind(x, v);
                    used.push(Use::from((rp.clone(), Mode::Shr)));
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
                    used.push(Use::from((rp.clone(), Mode::Mut)));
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
                    used.extend(parts.iter().map(|e| Use::from((e.0.clone(), Mode::Shr))));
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
                    used.extend(parts.iter().map(|e| Use::from((e.0.clone(), Mode::Shr))));
                    held.extend(parts.into_iter().map(|e| (e.0, Mode::Shr)));
                }
                (Some(Arg::Muts { ps: places, shape }), Some((x, (Mode::Mut, p)))) => {
                    let parts = self.parts(&s, x, places, true)?;
                    let shape = super::mut_shape(places.len(), shape);
                    let given = parts.iter().map(|e| (e.1.clone(), e.2));
                    let (Some((t, v)), Some(paths)) = (
                        self.lent_tuple(&shape, given),
                        super::group_paths(places.len(), &shape),
                    ) else {
                        fail!(Rule::CheckPlaceTuple, "invalid shape of a tuple of places")
                    };
                    let w = k.subst_ty(self.st, &inst, p);
                    self.require_type(&s.logic, &t, &w, Rule::CheckCall, || {
                        format!("the argument for {x} has another type")
                    })?;
                    let lents = places
                        .iter()
                        .zip(&parts)
                        .map(|(p, (rp, t, _))| self.lent(&s, p, rp.clone(), t.clone()))
                        .collect::<Chk<Vec<_>>>()?;
                    let fv = self.fresh(&s)?;
                    let fresh = lents.iter().map(|l| l.ty.clone());
                    let fresh = super::group_fold(&shape, fresh, |j, ts| self.lent_ty(j, ts))
                        .expect("the parts have this shape");
                    s = s.add_logic([(fv.clone(), k.snap(self.st, &fresh))]);
                    let new = var(self.st, &fv);
                    let mut news = Vec::with_capacity(paths.len());
                    for path in &paths {
                        news.push(
                            path.iter()
                                .fold(new, |t, f| k.part(self.st, &t, &RProj::Field(f.clone()))),
                        );
                    }
                    // the fresh tuple itself, unless a part covers an array
                    // (`lentFinal`)
                    let last = if lents.iter().any(|l| l.whole.is_some()) {
                        let holds: Vec<(Ty, Tm)> = lents
                            .iter()
                            .zip(&parts)
                            .zip(&news)
                            .map(|((l, e), v)| (e.1.clone(), self.lent_final(l, *v)))
                            .collect();
                        self.lent_tuple(&shape, holds)
                            .expect("the parts have this shape")
                            .1
                    } else {
                        new
                    };
                    inst = inst.bind(x, v).bind(&final_name(x), last);
                    ws.extend(lents.into_iter().map(|l| l.place).zip(news));
                    for ((rp, _, _), mut way) in parts.into_iter().zip(paths) {
                        way.insert(0, x.clone());
                        used.push(Use {
                            place: rp.clone(),
                            mode: Mode::Mut,
                            way,
                        });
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
                    used.push(Use::from((rp.clone(), *m)));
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

    /// The type of what a step of a shape joins, given the types of its
    /// parts (`lentTy`).
    fn lent_ty(&self, join: Join, parts: Vec<Ty>) -> Option<Ty> {
        match join {
            Join::Place => None,
            Join::Tuple(_) => Some(Ty::tuple(parts)),
            Join::Merged => self.k.merged_of(parts),
        }
    }

    /// The type and the content of a tuple or a `Merged` of places of the
    /// shape `shape`, given those of its parts (`lentTuple`).
    fn lent_tuple(
        &mut self,
        shape: &[Join],
        parts: impl IntoIterator<Item = (Ty, Tm)>,
    ) -> Option<(Ty, Tm)> {
        super::group_fold(shape, parts, |join, parts| {
            let (tys, values): (Vec<_>, Vec<_>) = parts.into_iter().unzip();
            let t = self.lent_ty(join, tys)?;
            let v = match <[Tm; 2]>::try_from(values) {
                Ok(sides) if join == Join::Merged => self.merged(&t, sides),
                Ok(values) => self.k.tuple(self.st, &t, values.into()),
                Err(values) => self.k.tuple(self.st, &t, values),
            };
            Some((t, v))
        })
    }

    /// A value of the `Merged` type `t`, given those of its sides.
    fn merged(&mut self, t: &Ty, [left, right]: [Tm; 2]) -> Tm {
        let sides = [(LEFT_SIDE.into(), left), (RIGHT_SIDE.into(), right)];
        self.k.struct_(self.st, t, &sides)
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
        if let Some([a, b]) = k.sides_of(self.st, u) {
            let [g, h] = &parts[..] else {
                fail!(
                    Rule::CheckMerged,
                    "the argument for {x} does not give the two sides"
                )
            };
            need!(
                given.is_empty(),
                Rule::CheckMerged,
                "proofs are passed for {x}, which has none"
            );
            let sides = [self.grouped(s, x, g, &a)?, self.grouped(s, x, h, &b)?];
            return Ok(self.merged(u, sides));
        }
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
                Ty::Logical { ty: a, .. } => {
                    let Some(e) = given.next() else {
                        fail!(Rule::CheckPlaceTuple, "the proof {f} is missing")
                    };
                    let e = self.term_here(s, e, &a)?;
                    need!(
                        k.has_type_in(self.st, &s.logic, &e, &a),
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
                    Cause::LentExclusively,
                    "a part passed for {x} is held by &mut"
                );
            }
            parts.push((rp, t, v));
        }
        Ok(parts)
    }

    /// Keeps what a call states for `name` in the types that the source
    /// names, where elaboration has them. `at` is the proposition's place in
    /// the callee's signature. A trait member's is read from its declaration,
    /// since `Self` and the trait's parameters are replaced in `fs`.
    fn keep_public(
        &mut self,
        s: &State,
        name: String,
        call: (&Target, &FnSig, &Inst),
        at: Stated,
        concrete: &LogicalTy,
    ) {
        let (f, fs, inst) = call;
        let Some(search) = self
            .search
            .filter(|x| x.has_public(self.st, &s.logic, &name))
        else {
            return;
        };
        let k = self.k;
        let member = k.member_decl(self.st, &f.callee, &f.evidence);
        let (sig, inst) = match &member {
            Some((sig, lead)) => (sig, &lead.then(inst)),
            None => (fs, inst),
        };
        if let Some(LogicalTy::Ty { r#type: template }) = at.of(sig)
            && let LogicalTy::Ty { r#type: prop } = concrete
            && let Some(public) = search.public_fact(k, self.st, &s.logic, &name, inst, *template)
        {
            for e in public.evidence {
                if !self.search_facts.contains(&e) {
                    self.search_facts.push(e);
                }
            }
            self.search_facts.push((name, *prop, public.prop));
        }
    }

    /// `LArgsOk`.
    fn largs(
        &mut self,
        f: &Target,
        fs: &FnSig,
        mut s: State,
        largs: &[LArg],
        mut inst: Inst,
    ) -> Chk<(State, Inst)> {
        let k = self.k;
        let mut largs = largs.iter();
        let mut qs = fs.needs.iter().enumerate();
        loop {
            let (a, q) = match (largs.next(), qs.next()) {
                (None, None) => return Ok((s, inst)),
                (Some(a), Some(q)) => (a, q),
                _ => fail!(
                    Rule::CheckCall,
                    "the logical arguments do not match the needs block"
                ),
            };
            let (at, q) = q;
            let name = &q.name;
            match a {
                LArg::Term { t } => {
                    let want = k.subst(self.st, &inst, &q.ty);
                    if let Some(id) = super::terms::hole(self.st, *t) {
                        let at = Stated::Needs(at);
                        self.keep_public(&s, condition_name(id), (f, fs, &inst), at, &want);
                    }
                    let mut mismatch = None;
                    use super::coerce::rules::{Call, Position, entry};
                    let position = if let FnResult::Places { components } = &fs.ret
                        && let [(exclusive, Ty::Param { name: to })] = components.as_slice()
                        && let [(x, (mode, Ty::Param { name: from }))] = fs.params.as_slice()
                        && matches!((mode, exclusive), (Mode::Shr, false) | (Mode::Mut, true))
                    {
                        Position::Borrowed(x, from, to)
                    } else {
                        Position::Need
                    };
                    let condition = entry(
                        k,
                        self.st,
                        self.module.as_deref(),
                        &s.logic,
                        Call {
                            inst: &inst,
                            position,
                        },
                        &want,
                        &mut mismatch,
                    )
                    .unwrap_or_else(|| want.clone());
                    let (want, intro) =
                        super::protection::parts_need(k, self.st, &inst, want, condition);
                    // This call owns the state. Extend only its logical
                    // context, for this argument alone.
                    let mut caller = None;
                    if let Some(intro) = intro.or_else(|| {
                        super::protection::introduction(
                            k,
                            self.st,
                            self.module.as_deref(),
                            &s.logic,
                            &inst,
                            &want,
                            &mut mismatch,
                        )
                    }) && !s.logic.iter().any(|(x, _)| x == super::protection::INTRO)
                    {
                        caller = Some(s.logic.clone());
                        s.logic.push((super::protection::INTRO.into(), intro));
                    }
                    let t = self.term_here(&s, t, &want).map_err(|mut err| {
                        if (err.why.is_none() || caller.is_some())
                            && let Some(note) = mismatch
                        {
                            err.why = Some(Box::new(Why::Note(note.into_boxed_str())));
                        }
                        // A hole inside a supplied proof can ask for a different fact.
                        if err.rule == Rule::ElabHole && super::terms::hole(self.st, *t).is_some() {
                            if name == "aligned_target"
                                && let Some(note) =
                                    super::protection::alignment_note(k, self.st, fs, &inst)
                            {
                                err.why = Some(Box::new(Why::Note(note.into_boxed_str())));
                            }
                            proof_argument_error(fs, err)
                        } else {
                            err
                        }
                    })?;
                    // A caller may supply the actual declared proposition
                    // directly, even if a structural route suggested a
                    // different side condition. Use no generated facts
                    // when checking this alternative.
                    let checked = k.has_type_in(self.st, &s.logic, &t, &want);
                    if let Some(caller) = caller {
                        s.logic = caller;
                    }
                    let checked = checked || {
                        let declared = k.subst(self.st, &inst, &q.ty);
                        declared != want && k.has_type_in(self.st, &s.logic, &t, &declared)
                    };
                    if !checked {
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
        s: State,
        inst: Inst,
        xs: &[String],
        gs: &[(String, LogicalTy)],
        call: Option<(&Target, &FnSig)>,
    ) -> Chk<(State, Inst)> {
        self.bind_gives(s, inst, xs, gs, true, call)
    }

    fn bind_gives(
        &mut self,
        mut s: State,
        mut inst: Inst,
        xs: &[String],
        gs: &[(String, LogicalTy)],
        project: bool,
        call: Option<(&Target, &FnSig)>,
    ) -> Chk<(State, Inst)> {
        let k = self.k;
        need!(
            xs.len() == gs.len() || xs.iter().zip(gs).any(|(x, _)| s.has_name(x)),
            Rule::CheckCall,
            "the names bound differ in number from the gives block"
        );
        for (x, (w, a)) in xs.iter().zip(gs) {
            need!(!s.has_name(x), Rule::CheckCall, "the name {x} is not fresh");
            let concrete = k.subst(self.st, &inst, a);
            if let Some((f, fs)) = call
                && let Some(at) = fs.gives.iter().position(|(n, _)| n == w)
            {
                let at = Stated::Gives(at);
                self.keep_public(&s, x.clone(), (f, fs, &inst), at, &concrete);
            }
            use super::coerce::rules::{Call, Position, entry};
            // A caller may pass the named guarantee to another lemma.
            // Replay supplies an elimination rule for the sealed
            // relation. Using it still requires a proof of that relation.
            let extra = if project {
                entry(
                    k,
                    self.st,
                    self.module.as_deref(),
                    &s.logic,
                    Call {
                        inst: &inst,
                        position: Position::Result,
                    },
                    &concrete,
                    &mut None,
                )
                .and_then(|q| super::protection::result_elim(k, self.st, &inst, &concrete, q))
            } else {
                None
            };
            s.logic.push((x.clone(), concrete));
            if let Some(elim) = extra {
                let label = format!("{}{x}", super::protection::RESULT);
                if !s.has_name(&label) {
                    s.logic.push((label, elim));
                }
            }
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
        let fs = fs.called();
        let f = &self.target_here(&s, &fs, f)?;
        need!(
            fs.intrinsic != Some(super::Intrinsic::Drop)
                || f.types.iter().all(|t| self.k.droppable(self.st, t)),
            Rule::CtxDrop,
            Cause::NoDrop,
            "no drop exists for the type"
        );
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
        let (s2, inst2) = self.largs(f, &fs, s1, largs, inst1)?;
        if let Some(s) = named {
            self.pointers(&s, args, &fs, largs)?;
            self.forms(&s, args, &fs, largs)?;
        }
        // An instruction reads its inputs before it writes, so what it copies
        // may overlap what it changes (`asm.operand.order`).
        let copied: Vec<Use>;
        let apart = if fs.instruction.is_some() {
            copied = held.iter().cloned().map(Use::from).collect();
            &copied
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
    ) -> Chk<Inst> {
        let k = self.k;
        let mut args = args.iter();
        let mut ps = ps.iter();
        loop {
            match (args.next(), ps.next()) {
                (None, None) => return Ok(inst),
                (Some(LArg::Term { t }), Some((y, a))) => {
                    let want = k.subst(self.st, &inst, a);
                    let t = self.term_here(s, t, &want)?;
                    self.proves(&s.logic, y, &t, &want)?;
                    inst = inst.bind(y, t);
                }
                _ => fail!(
                    Rule::CheckJoin,
                    "the arguments do not match the logical parameters"
                ),
            }
        }
    }

    /// A jump where `logic` is known passes `t` for the parameter `y`,
    /// which wants a term of type `want` there.
    fn proves(&mut self, logic: &Logic, y: &str, t: &Tm, want: &LogicalTy) -> Chk<()> {
        let k = self.k;
        let _within = k.within(logic);
        if self.k.has_type(self.st, logic, t, want) {
            return Ok(());
        }
        let error = CoreError::new(Rule::CheckJoin, format!("the proof for {y} does not check"));
        Err(if self.k.proof_type(self.st, logic, want) {
            error.because(Cause::JoinProof)
        } else {
            error
        })
    }

    /// `ListedWhole`.
    fn listed_whole(&mut self, s: &State, listed: &[Listed], mut inst: Inst) -> Chk<Inst> {
        for l in listed {
            let v = &l.var;
            let Content::Whole(t) = self.place(s, &l.at())?.2 else {
                fail!(Rule::CheckJoin, "the place {} is not whole", l.shown())
            };
            if let Some(u) = &l.value {
                need!(
                    self.k.same(self.st, &s.logic, &t, u),
                    Rule::CheckJoin,
                    "the content of {} is not the value its variable is defined as",
                    l.shown()
                );
            }
            inst = inst.bind(v, t)
        }
        Ok(inst)
    }

    /// `s` once each listed place is written with the variable that names
    /// its content.
    fn at_listed(&mut self, mut s: State, listed: &[Listed]) -> Chk<State> {
        for l in listed {
            let v = var(self.st, &l.var);
            s = self.writes(s, &listed_place(l), Content::Whole(v))?;
        }
        Ok(s)
    }

    /// `ListedAgree`.
    fn listed_agree(&mut self, s: &State, listed: &[Listed], base: &State) -> Chk<()> {
        for (i, x) in listed.iter().map(|l| &l.place).enumerate() {
            if lists(&listed[..i], x) {
                continue;
            }
            let (Some(l), Some(b)) = (s.lookup(x), base.lookup(x)) else {
                fail!(Rule::CheckJoin, "no local {x}")
            };
            need!(
                l.ty == b.ty && l.access == b.access,
                Rule::CheckJoin,
                "a listed local's type differs from that at the join point"
            );
            let fields: Vec<&[String]> = listed
                .iter()
                .filter(|l| l.place == *x)
                .map(|l| l.fields.as_slice())
                .collect();
            need!(
                self.agree_but(&s.logic, &fields, &l.ty, &b.content, &l.content),
                Rule::CheckJoin,
                "{x} differs from its state at the join point in a field that is not listed"
            );
        }
        Ok(())
    }

    /// `AgreeBut`.
    fn agree_but(
        &mut self,
        l: &[(String, LogicalTy)],
        listed: &[&[String]],
        ty: &Ty,
        c: &Content,
        d: &Content,
    ) -> bool {
        if listed.iter().any(|fields| fields.is_empty()) || c == d {
            return true;
        }
        let below = |f: &String| {
            listed
                .iter()
                .filter_map(|fields| fields.split_first())
                .filter(|(g, _)| *g == f)
                .map(|(_, rest)| rest)
                .collect::<Vec<_>>()
        };
        if let (Content::Opened(fs, ob), Content::Opened(gs, other)) = (c, d) {
            // A listed leaf may change value, never availability. Keep the
            // obligation and the field order, including moved-out siblings.
            return !listed.is_empty()
                && ob == other
                && fs.len() == gs.len()
                && fs.iter().zip(gs).all(|((f, t, a), (g, u, b))| {
                    let paths = below(f);
                    f == g
                        && t == u
                        && (!paths.iter().any(|p| p.is_empty())
                            || matches!((a, b), (Content::Whole(_), Content::Whole(_))))
                        && self.agree_but(l, &paths, t, a, b)
                });
        }
        let (Content::Whole(t), Content::Whole(u)) = (c, d) else {
            return false;
        };
        if listed.is_empty() {
            return self.k.same(self.st, l, t, u);
        }
        let Some(fields) = self.k.fields_of(self.st, ty) else {
            return false;
        };
        fields.iter().all(|(f, ty)| {
            let below = below(f);
            let step = RProj::Field(f.clone());
            let c = Content::Whole(self.k.part(self.st, t, &step));
            let d = Content::Whole(self.k.part(self.st, u, &step));
            self.agree_but(l, &below, ty, &c, &d)
        })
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
            st.locals.iter().filter(|e| !lists(listed, &e.0)).collect()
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

    /// The names in scope at a jump from `s` that were bound after the
    /// join statement at `base`, including closed variables.
    fn path_names(s: &State, base: &State) -> Vec<String> {
        let before: crate::intern::FxSet<&str> = base
            .open_names()
            .chain(base.logic.iter().map(|e| e.0.as_str()))
            .collect();
        s.open_params
            .iter()
            .map(|x| &**x)
            .chain(s.opened.iter().map(|e| &*e.0))
            .chain(s.logic.iter().map(|e| e.0.as_str()))
            .filter(|x| !before.contains(x))
            .map(str::to_owned)
            .collect()
    }

    /// The names that a parameter's or a local's type mentions at a join
    /// statement, but that are not in scope there. A parameter's type may
    /// mention the listed variables and the earlier parameters.
    ///
    /// Such a name means nothing at the join point. A jump where the name is
    /// bound is refused (`jumpScoped`), since the body may bind it to something
    /// else, for example to a fresh variable of a partly moved local. The
    /// names are found once, so that a jump doesn't read the types again.
    fn unscoped(
        &self,
        base: &State,
        listed: &[Listed],
        params: &[(String, LogicalTy)],
    ) -> Vec<String> {
        // Most types name nothing, so the scope is gathered at the first name.
        let scope = std::cell::OnceCell::new();
        let in_scope = |x: &str| {
            scope
                .get_or_init(|| -> crate::intern::FxSet<&str> {
                    base.open_names()
                        .chain(base.logic.iter().map(|e| e.0.as_str()))
                        .collect()
                })
                .contains(x)
        };
        let found = std::cell::RefCell::new(vec![]);
        // never satisfied, so that every name is read
        for (_, l) in &base.locals {
            l.ty.any_name(self.st, &|x| {
                if !in_scope(x) {
                    found.borrow_mut().push(x.to_owned());
                }
                false
            });
        }
        for (i, (_, a)) in params.iter().enumerate() {
            a.any_var(self.st, &|x| {
                let bound = listed.iter().any(|l| l.var == x)
                    || params[..i].iter().any(|(y, _)| y == x)
                    || in_scope(x);
                if !bound {
                    found.borrow_mut().push(x.to_owned());
                }
                false
            });
        }
        erase_dups(found.into_inner())
    }

    /// `Arrives`, with the unavailable locals computed.
    fn arrives(&mut self, s: &State, j: &str, sig: &JoinSig, args: &[LArg]) -> Chk<()> {
        let inst = self.listed_whole(s, &sig.listed, Inst::default())?;
        let edge = match self.placeholder(&sig.params) {
            None => {
                self.jump_args(s, inst, args, &sig.params)?;
                None
            }
            Some((i, own)) => {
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
                need!(
                    hole != own,
                    Rule::CheckJoin,
                    "a jump's hole for the common facts is the join point's own"
                );
                let (mut args, mut params) = (without(args, i), without(&sig.params, i));
                let mut named = vec![];
                for (n, _) in self.unstated(&params).into_iter().rev() {
                    let Some(LArg::Term { t }) = args.get(n) else {
                        fail!(
                            Rule::CheckJoin,
                            "a jump passes no proof for {}",
                            params[n].0
                        )
                    };
                    named.insert(0, *t);
                    (args, params) = (without(&args, n), without(&params, n));
                }
                let passed = self.jump_args(s, inst, &args, &params)?;
                let mut contents = vec![];
                for l in &sig.listed {
                    if let Content::Whole(t) = self.place(s, &l.at())?.2 {
                        contents.push((t, l.var.clone()));
                    }
                }
                let edge = Edge {
                    hole,
                    named,
                    passed,
                    logic: s.logic.clone(),
                    contents,
                };
                Some(edge)
            }
        };
        need!(
            sig.unscoped.is_empty()
                || !Self::path_names(s, &sig.base)
                    .iter()
                    .any(|x| sig.unscoped.contains(x)),
            Rule::CheckJoin,
            "the type of a parameter or a local of the join point mentions a name bound only on the way to it"
        );
        self.listed_agree(s, &sig.listed, &sig.base)?;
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
            .filter(|e| e.1.content.partly_moved())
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
                extra_names: if partly.is_empty() {
                    vec![]
                } else {
                    Self::path_names(s, &sig.base)
                },
                partly,
                edge,
            },
        );
        Ok(())
    }

    /// The parameter a join point leaves for its common facts while
    /// filling (`elab.join.common`): the last whose type is a bare hole,
    /// with that hole. Those before it are proofs that every jump passes
    /// and whose proposition elaboration finds from them
    /// (`fn.contract.tail.branches`).
    fn placeholder(&self, ps: &[(String, LogicalTy)]) -> Option<(usize, u32)> {
        self.search?;
        self.unstated(ps).last().copied()
    }

    /// The parameters whose type is a bare hole, each with that hole.
    fn unstated(&self, ps: &[(String, LogicalTy)]) -> Vec<(usize, u32)> {
        let hole = |a: &LogicalTy| match a {
            LogicalTy::Ty { r#type } => match self.st.tm_view(*r#type) {
                View::Hole { id } => Some(id),
                _ => None,
            },
            _ => None,
        };
        let ps = ps.iter().enumerate();
        ps.filter_map(|(i, (_, a))| Some((i, hole(a)?))).collect()
    }

    /// The join point's listed places and parameters, with what its
    /// arrivals `jumps` share written for its placeholder
    /// (`elab.join.common`): elaboration finds the common facts and the
    /// listed variables every arrival leaves one value. Their scope, the
    /// values and each arrival's proofs are checked here, as they are at the
    /// jumps of the body with them written in. `iteration` is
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
            let Some(edge) = &e.edge else {
                fail!(
                    Rule::CheckJoin,
                    "a jump leaves no hole for the common facts"
                )
            };
            need!(
                edges.iter().all(|e: &&Edge| e.hole != edge.hole),
                Rule::CheckJoin,
                "two jumps leave one hole for the common facts"
            );
            edges.push(edge);
        }
        let before: crate::intern::FxSet<&str> = base.logic.iter().map(|e| e.0.as_str()).collect();
        let scope: crate::intern::FxSet<&str> = before
            .iter()
            .copied()
            .chain(listed.iter().map(|e| e.var.as_str()))
            .chain(params[..i].iter().map(|e| e.0.as_str()))
            .collect();
        // what the function's type parameters bring is in scope at every
        // join: the parameters, their bounds' associated types, and the
        // models of both
        let of_types = self.k.scope_context(self.st);
        let visible = |x: &str| scope.contains(x) || of_types.iter().any(|e| e.0 == x);
        let found = if edges.is_empty() {
            Common::default()
        } else {
            let mut typed = vec![];
            for l in listed {
                let ty = self.place(base, &l.at())?.1;
                typed.push((l.var.clone(), self.k.snap(self.st, &ty)));
            }
            let join = CommonJoin {
                name,
                visible: &visible,
                iteration,
                listed: typed,
                edges: edges
                    .iter()
                    .map(|e| CommonEdge {
                        logic: &e.logic,
                        named: &e.named,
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
                facts: &self.search_facts,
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
            let ty = self.place(base, &l.at())?.1;
            let a = k.snap(self.st, &ty);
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
        let mut out = params.to_vec();
        let mut unstated = self.unstated(params);
        unstated.pop();
        for (n, (at, id)) in unstated.into_iter().enumerate() {
            let known = |x: &str| before.contains(x) || listed.iter().any(|l| l.var == x);
            // with no arrival, nothing after the join runs
            let prop = match found.named.get(n) {
                _ if edges.is_empty() => Some(super::terms::mk::c(self.st, "True", &[])),
                found => found.copied().flatten(),
            };
            let prop = prop.filter(|p| !p.any_var(self.st, &|x| !known(x)));
            let Some(prop) = prop else {
                let error = CoreError::new(
                    Rule::CheckJoin,
                    format!("the arrivals prove different things as {}", out[at].0),
                );
                return Err(error.because(Cause::BranchProofs));
            };
            self.fills.replace(id, prop);
            out[at].1 = LogicalTy::Ty { r#type: prop };
        }
        let mut facts = vec![];
        let mut proofs: Vec<Vec<Tm>> = vec![vec![]; edges.len()];
        for (n, (p, ps)) in found.facts.into_iter().enumerate() {
            let known = |x: &str| visible(x) || found_index(name, x).is_some_and(|m| m < n);
            need!(
                ps.len() == edges.len() && !p.any_var(self.st, &|x| !known(x)),
                Rule::ElabHole,
                "a common fact names what is not in scope after the join"
            );
            for (out, proof) in proofs.iter_mut().zip(ps) {
                out.push(proof);
            }
            facts.push(p);
        }
        let found: Vec<_> = (facts.iter().enumerate())
            .map(|(n, p)| found_param(self.st, name, n, *p))
            .collect();
        for (edge, ps) in edges.iter().zip(proofs) {
            let mut inst = edge.passed.clone();
            for ((y, a), proof) in found.iter().zip(&ps) {
                let want = k.subst(self.st, &inst, a);
                self.proves(&edge.logic, y, proof, &want)?;
                inst = inst.bind(y, *proof);
            }
            self.splice(edge.hole, ps);
        }
        out.splice(i..=i, found);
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

    /// Instantiate a field only when every sibling it names has a value.
    fn at_contents(&mut self, ty: &Ty, fs: &[(String, Ty, Content)]) -> Option<Ty> {
        let mut inst = Inst::default();
        for (f, _, c) in fs {
            if let Content::Whole(t) = c {
                inst.terms.push((field_name(f), *t));
            } else if ty.mentions(self.st, &field_name(f)) {
                return None;
            }
        }
        Some(self.k.subst_ty(self.st, &inst, ty))
    }

    /// The arrivals agree on shape, but each may carry a different
    /// instantiation of a dependent field. Rebuild types in declaration
    /// order, before introducing any of the fresh leaves into logic.
    fn join_fields(
        &mut self,
        ty: &Ty,
        target: &mut Content,
        original: Option<(&Ty, &Content)>,
        arrivals: &[(&Content, &Jump)],
    ) -> Chk<()> {
        let Content::Opened(out, _) = target else {
            fail!(Rule::CheckJoin, "expected an opened local");
        };
        let Some(declared) = self.k.fields_of(self.st, ty) else {
            fail!(Rule::CheckJoin, "no fields for a partly moved local");
        };
        // Compare with the statement, never with a preferred arrival.
        // Project a whole record once, or reuse its already-open fields.
        let projected;
        let originals = match original {
            Some((t, Content::Whole(w))) => {
                projected = self
                    .k
                    .fields_of(self.st, t)
                    .map(|fs| self.opened_whole(w, t, &fs));
                projected.as_ref()
            }
            Some((_, c)) => Some(c),
            None => None,
        };
        let mut rows = vec![];
        for (c, jump) in arrivals {
            let Content::Opened(fs, _) = c else {
                fail!(Rule::CheckJoin, "different partial shapes");
            };
            rows.push((fs, *jump));
        }
        need!(
            declared.iter().map(|e| &e.0).eq(out.iter().map(|e| &e.0)),
            Rule::CheckJoin,
            "different fields at a partial join"
        );
        for (i, (_, decl)) in declared.iter().enumerate() {
            // A moved field needs a destination type for a later refill.
            // It supplies no value, so there is no incoming evidence to check.
            let moved = matches!(out[i].2, Content::Moved);
            let selected = if moved
                || rows
                    .iter()
                    .all(|(fs, _)| self.at_contents(decl, fs).as_ref() == Some(&fs[i].1))
            {
                self.at_contents(decl, out)
            } else {
                None
            };
            if let Some(t) = selected {
                out[i].1 = t;
            } else if rows.iter().all(|(fs, jump)| {
                fs[i].1 == out[i].1
                    && !jump
                        .extra_names
                        .iter()
                        .any(|x| fs[i].1.mentions(self.st, x))
            }) {
                // The same (possibly stale) type is valid in the base scope.
            } else if moved
                || matches!(out[i].2, Content::Whole(_))
                    && rows
                        .iter()
                        .all(|(fs, _)| matches!(&fs[i].1, Ty::Logical { .. }))
            {
                out[i].1 = decl.clone();
                out[i].2 = Content::Moved;
            } else {
                fail!(Rule::CheckJoin, "no common field type at partial join");
            }
            let old = match originals {
                Some(Content::Opened(fs, _)) => fs.get(i).filter(|e| e.0 == out[i].0),
                _ => None,
            };
            if let Some((_, original_ty, Content::Whole(term))) = old
                && matches!(out[i].2, Content::Whole(_))
                && *original_ty == out[i].1
                && rows.iter().all(|(fs, _)| fs[i].2 == Content::Whole(*term))
            {
                out[i].2 = Content::Whole(*term);
            }
            if matches!(out[i].2, Content::Opened(..)) {
                let nested: Vec<_> = rows.iter().map(|(fs, l)| (&fs[i].2, *l)).collect();
                let (_, t, c) = &mut out[i];
                self.join_fields(t, c, old.map(|(_, t, c)| (t, c)), &nested)?;
            }
        }
        Ok(())
    }

    // Match State.leafName even when an earlier join's label has gone out of scope.
    fn leaf_name(base: &State, x: &str, p: &[String]) -> String {
        let mut name = format!("{x}.{}", p.join("."));
        while base.has_name(&name) {
            name.push('\'');
        }
        name
    }

    fn prepare_shapes(
        &mut self,
        s: &State,
        jumps: &[Jump],
        shaped: &mut [(String, Content)],
    ) -> Chk<()> {
        for (x, c) in shaped {
            let Some(local) = s.lookup(x) else {
                fail!(Rule::CheckJoin, "no local for partial join");
            };
            let rows: Vec<_> = jumps
                .iter()
                .filter_map(|jump| Some((lookup(&jump.partly, x.as_str())?, jump)))
                .collect();
            let mut name = |p: &[String]| var(self.st, &Self::leaf_name(s, x, p));
            *c = c.rename_leaves(&mut name, &mut vec![]);
            self.join_fields(&local.ty, c, Some((&local.ty, &local.content)), &rows)?;
        }
        Ok(())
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
        let mut shape_vars: Vec<(String, LogicalTy)> = vec![];
        for e in shaped {
            let mut paths = vec![];
            e.1.whole_paths(&Ty::Bool, &mut vec![], &mut paths);
            shape_vars.extend(paths.into_iter().filter_map(|(p, t, term)| {
                let name = Self::leaf_name(base, &e.0, &p);
                (term == var(self.st, &name)).then(|| (name, k.snap(self.st, &t)))
            }));
        }
        need!(
            shaped.iter().all(|e| e.1.partly_moved()
                && !lists(listed, &e.0)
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
        for l in listed {
            let v = &l.var;
            let ty = self.place(base, &l.at())?.1;
            let a = k.snap(self.st, &ty);
            match &l.value {
                None => typed.push((v.clone(), a)),
                Some(t) => {
                    need!(
                        k.has_type(self.st, &base.logic, t, &a),
                        Rule::CheckJoin,
                        "the value defining {v} is not of the type of {} at the join point",
                        l.shown()
                    );
                    typed.push((
                        v.clone(),
                        LogicalTy::Defined {
                            r#type: Arc::new(a),
                            value: *t,
                        },
                    ))
                }
            }
        }
        let is_shaped = |x: &str| shaped.iter().any(|e| e.0 == x);
        need!(
            unavailable
                .iter()
                .all(|x| (self.mergeable(base, x) || moved.contains(x)) && !lists(listed, x)),
            Rule::CheckJoin,
            Cause::InconsistentMove,
            "a local that merges as unavailable is not plain and unborrowed, nor moved-out on every path"
        );
        let mut logic = base.logic.clone();
        logic.extend(typed);
        logic.extend(shape_vars);
        logic.extend(params.iter().cloned());
        let at = self.at_listed(base.clone(), listed)?;
        need!(
            at.logic.len() == base.logic.len(),
            Rule::CheckMerged,
            "a side of a `Merged` is listed apart from the other"
        );
        Ok(State {
            locals: at
                .locals
                .iter()
                .map(|e| match lookup(shaped, e.0.as_str()) {
                    Some(c) => (
                        e.0.clone(),
                        Local {
                            content: c.clone(),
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
            known: at
                .known
                .iter()
                .filter(|e| match &e.0.root {
                    Root::Loc(x) => !is_shaped(x),
                    Root::Stat(_) => true,
                })
                .cloned()
                .collect(),
            payloads: at
                .payloads
                .iter()
                .filter(|e| match &e.0.root {
                    Root::Loc(x) => !is_shaped(x),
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
                k.has_type_in(self.st, &s2.logic, &h, &want),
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
                        r#type: Arc::new(at_b),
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
    fn rval(&mut self, s: State, dest: &Ty, r: &RVal, returned: bool) -> Chk<(Ty, Tm, State)> {
        let k = self.k;
        match r {
            RVal::Term { value } => {
                let Ty::Logical { ty, .. } = dest else {
                    fail!(Rule::CheckAssign, "a term requires a logical destination")
                };
                let value = self.term_here(&s, value, ty)?;
                need!(
                    k.has_type_in(self.st, &s.logic, &value, ty),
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
                let s = if k.scope_exit(&f.callee) {
                    // `RValOk.exitCall`: `f(&x, args..)` for the hold `x` a
                    // scope was entered through.
                    let [
                        Arg::Shr {
                            p: Place::Loc { x },
                        }
                        | Arg::Mut {
                            p: Place::Loc { x },
                        },
                        ..,
                    ] = args.as_slice()
                    else {
                        fail!(
                            Rule::CheckEnterPinned,
                            "exit is called with &x for the hold"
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
                    !self.k.scope_enter(&f.callee),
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
                let (s3, inst) =
                    self.gives(s3, inst, &binds[..bn], &fs.gives[..n], Some((f, &fs)))?;
                let res = self.fresh(&s3)?;
                let r = k.subst_ty(self.st, &inst, r);
                let s3 = s3.add_logic([(res.clone(), self.result_ty(&f.callee, &fs, &inst, &r))]);
                let v = var(self.st, &res);
                // Keep the declared guarantee and check its binder in
                // every case. Only its auxiliary field equations are
                // dead at a proof-free return of this exact type.
                // Another binder could observe their reserved name.
                let project = !(returned && r == *dest && fs.gives[n..].len() == 1);
                let (s4, _) = self.bind_gives(
                    s3,
                    inst.bind(&fs.result, v),
                    &binds[bn..],
                    &fs.gives[n..],
                    project,
                    Some((f, &fs)),
                )?;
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
                let (Ty::FnPtr { modes, params, ret } | Ty::ExternFn { modes, params, ret }) = t
                else {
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
                    !k.lent_only(self.st, ty),
                    Rule::CheckMerged,
                    "a type that is only lent has no values"
                );
                self.closed_built(&s, ty)?;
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
                        Some(Ty::Logical { ty: a, .. }) => {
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
                        Some(Ty::Logical { ty: a, .. }) => {
                            let w = k.subst(self.st, &inst, a);
                            k.has_type_in(self.st, &s.logic, &e.1, &w)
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
                self.closed_built(&s, ty)?;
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
                            Ty::Logical { ty: a, .. } => k.has_type_in(self.st, &s.logic, t, a),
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
                        Ty::Logical { ty: a, .. } => {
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
                                k.has_type_in(self.st, &s1.logic, &e, a),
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
                need!(
                    !k.is_unsized(self.st, &t),
                    Rule::CheckReplace,
                    "the place is unsized"
                );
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
                self.evidence_closed(&s, evs)?;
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

    /// Only a multiple-place yield may be represented by a list of
    /// components. In particular the one remaining field of an opened
    /// wrapper is not the wrapper's final snapshot.
    fn accessor_values(l: &Local) -> Chk<Vec<Tm>> {
        if !matches!(l.access, Access::Yielded(_)) && matches!(l.content, Content::Opened(..)) {
            fail!(Rule::CheckRelease, "the yielded place is not whole")
        }
        Self::yielded_whole(&l.content)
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
                let ts = Self::accessor_values(&l)?;
                let s1 = self.writes_all(s.drop_hold(x), writes)?;
                let inst = inst
                    .clone()
                    .bind(&final_name(result), self.result_term(&l.ty, ts));
                Ok(self.gives(s1, inst, zs, finals, None)?.0)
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
            | Place::Fixed { p: q, .. }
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
            self.k.has_type_in(self.st, &s.logic, &proof, &goal)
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
                        && !self.k.has_drop_impl(self.st, t)
                        && fs.iter().all(|e| self.discardable(&e.1, &e.2)))
            }
        }
    }

    /// `MayTakeApart`.
    fn may_take_apart(&mut self, sig: &FnSig, o: &Operand, t: &Ty) -> bool {
        !self.k.has_drop_impl(self.st, t)
            || sig.drop_def
                && matches!((sig.params.first(), o), (Some((x, _)), Operand::Move { p: Place::Loc { x: y } }) if x == y)
    }

    /// `DropSelf`.
    fn drop_self(&mut self, sig: &FnSig, s: &State) -> bool {
        if !sig.drop_def {
            return true;
        }
        let Some((x, _)) = sig.params.first() else {
            return false;
        };
        match s.lookup(x).map(|l| (&l.ty, &l.content)) {
            Some((_, Content::Moved)) => true,
            Some((t, Content::Whole(_))) => self.k.parts_discard(self.st, t),
            Some((_, Content::Opened(fs, _))) => fs.iter().all(|e| {
                self.discardable(&e.1, &e.2)
                    || matches!(e.2, Content::Whole(_)) && self.k.droppable(self.st, &e.1)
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

    /// Each local that is owned is moved out or may be left, except, where a
    /// function returns a `value`, the `self` of a `drop`, whose own rule
    /// says how it ends.
    fn locals_let_go(&mut self, value: Option<&FnSig>, s: &State, rule: Rule) -> Chk<()> {
        for (x, l) in &s.locals {
            if l.access == Access::Owned && !value.is_some_and(|sig| sig.drops_self(x)) {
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
            {
                let mut ok = Ok(());
                super::consts::written_here(st, &mut |w| {
                    use super::consts::Written;
                    if ok.is_err() {
                        return;
                    }
                    ok = match w {
                        Written::Ty(t) => self.k.written_type(self.st, t, &s.logic),
                        // the call asks for the level of the argument itself
                        Written::Argument(_, _, t) => self.k.written_classes(self.st, t),
                        Written::Const(_) => Ok(()),
                    };
                });
                ok.map_err(|e| in_rest(e, n))?;
            }
            match self.step(sig, j, s, st) {
                Ok(Some((s1, rest))) => (s, st, n) = (s1, rest, n + 1),
                Ok(None) => return Ok(()),
                Err(e) => return Err(in_rest(e, n)),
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
        let Some(expected) = self.at_contents(&declared, &fields) else {
            fail!(
                Rule::CheckConstruct,
                "a field needed by the logical initializer is not whole"
            );
        };
        let (actual, value, s) = self.rval(s, &expected, r, false)?;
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
                    !k.is_unsized(self.st, ty),
                    Rule::CtxUnsized,
                    "a local of an unsized type"
                );
                need!(
                    !k.lent_only(self.st, ty),
                    Rule::CheckMerged,
                    "a local of a type that is only lent"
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
                let returned = matches!(
                    (p, r, rest.as_ref(), &sig.ret),
                    (
                        Place::Loc { x },
                        RVal::Call { .. },
                        Stmt::Ret { o: Operand::Move { p: Place::Loc { x: y } }
                            | Operand::Copy { p: Place::Loc { x: y } }, gives },
                        FnResult::Owned { ty }
                    ) if x == y && gives.is_empty() && sig.gives.is_empty()
                        && *ty == t && super::coerce::store_free(&t)
                );
                let (t2, v, s1) = self.rval(s, &t, r, returned)?;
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
                    k.has_type_in(self.st, &s.logic, &value, &ty),
                    Rule::SyntaxTerms,
                    Cause::BindingType,
                    "the term bound to {x} does not check"
                );
                // `core.ctx`: the entry keeps its value, as a primitive's
                // result does.
                let ty = LogicalTy::Defined {
                    r#type: Arc::new(ty),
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
                need!(
                    !k.lent_only(self.st, &t),
                    Rule::CheckMerged,
                    "a place that is only lent is not opened"
                );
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
                                Content::Whole(k.part(self.st, &w, &RProj::Field(e.0.to_string()))),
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
                        Cause::HeldPayload,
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
                self.closed_built(&s, &t)?;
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
                    let mut error = CoreError::new(
                        Rule::CheckPack,
                        "a field's type is not its declared type at the fields' values",
                    );
                    if matches!(expected, Ty::Logical { .. }) {
                        error = error.because(Cause::BindingType);
                    }
                    return Err(error);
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
                                && !s.open_params.iter().any(|x| *x == **y)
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
                    .map(|x| Ty::Param {
                        name: x.clone().into(),
                    })
                    .collect();
                let ts: Vec<Tm> = lnames.iter().map(|x| var(self.st, x)).collect();
                need!(
                    names.iter().zip(binders).all(|(x, b)| {
                        let me = Ty::Param {
                            name: x.clone().into(),
                        };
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
                let s1 = self.writes(s, &rp, Content::AnyOpen(m, w, u, Box::new(payload)))?;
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
                // The payload snapshot can refer to any of the opened
                // binders. Introduce it only after its dependencies.
                let mut s1 = s1.add_logic([(e, snap)]);
                s1.opened
                    .extend(bound.iter().map(|x| ((*x).into(), t.clone())));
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
                need!(
                    self.may_take_apart(sig, o, &t) || arms.iter().all(|a| a.1.0.is_none()),
                    Rule::CheckCase,
                    "a value with a `drop` of its own is taken apart"
                );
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
                    k.has_type_in(self.st, &s.logic, &proof, &a),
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
                    need!(
                        payload_names(h, us.len()).iter().all(|y| !s.has_name(y)),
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
                    k.has_type_in(self.st, &s.logic, &proof, &a),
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
                    unscoped: self.unscoped(&s, listed, params),
                };
                self.check_stmt(sig, Joins::Cons(name, &js, &j), s.clone(), rest)
                    .map_err(|e| e.here().child(1))?;
                let jumps = self.take_jumps(name);
                let (u, moved, mut shaped) = Self::diffs_of(&jumps);
                self.prepare_shapes(&s, &jumps, &mut shaped)?;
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
                    unscoped: self.unscoped(&s, listed, params),
                };
                let exit = JoinSig {
                    listed: exit_listed.clone(),
                    params: exit_params.clone(),
                    base: s.clone(),
                    unscoped: self.unscoped(&s, exit_listed, exit_params),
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
                // Breaks agree on partial shapes just like jumps. This
                // leaves the fixed point for entry and continue unchanged.
                let exits = self.take_jumps(&exit_name);
                let (ue, moved_e, mut shaped_e) = Self::diffs_of(&exits);
                self.prepare_shapes(&s, &exits, &mut shaped_e)?;
                self.put_jumps(l, outer_head);
                self.put_jumps(&exit_name, outer_exit);
                let iteration: Vec<&str> = listed.iter().map(|l| l.var.as_str()).collect();
                let (exit_listed, exit_params) =
                    &self.common_params(&s, exit_listed, exit_params, &exits, &iteration)?;
                let sa = self.enters(&s, exit_listed, exit_params, &ue, &moved_e, &shaped_e)?;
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
                self.locals_let_go(Some(sig), &s1, Rule::CheckReturn)?;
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
                self.locals_let_go(None, &s, Rule::CheckReturn)?;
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
                    k.has_type_in(self.st, &s.logic, &t, &f),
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
                    let params = self.params_here(&s, &l.listed, &l.params)?;
                    let sig = JoinSig {
                        listed: l.listed.clone(),
                        unscoped: self.unscoped(&s, &l.listed, &params),
                        params,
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
                let (t, v, s1) = self.rval(s, &Ty::Bool, r, false)?;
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
                let (t, _, s1) = self.rval(s, &Ty::Never, r, false)?;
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
                    Ty::Logical { ty: a, .. } => a,
                    _ => fail!(Rule::CheckBind, "the place does not hold a logical value"),
                };
                let Content::Whole(value) = c else {
                    fail!(Rule::CheckBind, "the place is moved-out or open")
                };
                // `core.ctx`: the entry keeps the place's value, which a
                // logical value shares, so the place stays as it was
                let ty = LogicalTy::Defined {
                    r#type: Arc::new(a),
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
                let left = self.apart_from(
                    &s,
                    (&rp, mode_of(*exclusive), &[]),
                    s.held().map(|(p, m)| (p, m, &[][..])),
                    apart,
                )?;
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
                    !self.k.scope_enter(&f.callee) && !self.k.scope_exit(&f.callee),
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
                let (mut s3, inst2) = self.gives(
                    s2b,
                    inst.clone().bind(&fs.result, result),
                    binds,
                    &plain,
                    Some((f, &fs)),
                )?;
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
                args,
                binds,
                rest,
            } => {
                let Some(fs) = k.sig(self.st, &f.callee, &f.evidence) else {
                    fail!(Rule::CheckEnter, "no such function")
                };
                need!(
                    k.scope_enter(&f.callee),
                    Rule::CheckEnter,
                    "the function does not implement a scope trait's enter"
                );
                let Some(h) = s.holds.iter().find(|h| h.name == *x) else {
                    fail!(Rule::CheckEnter, "{x} is not bound by a hold")
                };
                need!(!h.entered, Rule::CheckEnter, "the hold was entered before");
                let Some(l) = s.lookup(x) else {
                    fail!(Rule::Ctx, "no local {x}")
                };
                let exclusive = matches!(fs.params.first(), Some((_, (Mode::Mut, _))));
                need!(
                    l.access == Access::Lent(exclusive),
                    Rule::CheckEnter,
                    "the hold is not of the mode enter takes"
                );
                need!(
                    matches!(l.content, Content::Whole(_)),
                    Rule::CheckEnter,
                    "the held place is not whole"
                );
                // `enter` is passed the hold and its other arguments as any
                // call is, so one that takes `&mut` may write the place
                let p = Place::Loc { x: x.clone() };
                let held = match exclusive {
                    true => Arg::Mut { p },
                    false => Arg::Shr { p },
                };
                let args: Vec<Arg> = std::iter::once(held).chain(args.iter().cloned()).collect();
                let (fs, inst, s1, ws, _) = self.passes(s, f, &args, &[], &[])?;
                let FnResult::Owned { ty: r } = &fs.ret else {
                    fail!(Rule::CheckEnter, "enter yields places")
                };
                let s2 = self.writes_all(s1, &ws)?;
                let n = fs.results.min(fs.gives.len());
                let bn = n.min(binds.len());
                let (mut s0, inst) =
                    self.gives(s2, inst, &binds[..bn], &fs.gives[..n], Some((f, &fs)))?;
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
                let (mut s1, _) =
                    self.gives(s0, inst, &binds[bn..], &fs.gives[n..], Some((f, &fs)))?;
                let keys: Vec<Tm> = binds[..bn].iter().map(|y| var(self.st, y)).collect();
                let Some(target) = k.exit_of(f, &keys) else {
                    fail!(Rule::CheckEnterPinned, "the implementation names no exit")
                };
                let own = RPlace::root(Root::Loc(x.clone()));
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

/// How often a body with holes is checked.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Passes {
    /// While its holes are filled: every term found is checked where it is
    /// used, and nothing is accepted that does not check.
    One,
    /// Then also the body with those terms written in, without a search.
    /// This finds a compiler bug that writes one in another place than it
    /// was found for.
    Two,
}

/// How the holes of the bodies are filled.
#[derive(Clone, Copy)]
struct Filling<'s> {
    search: &'s dyn Search,
    passes: Passes,
    written: Option<Written<'s>>,
}

/// Where the function of a name is written: its file, and its place there.
/// A session keeps functions in an order of its own, so it says this to have
/// the error of a failed check be that of the body written first. It is
/// asked only after a failure.
pub type Written<'s> = &'s (dyn Fn(&str) -> Option<(u32, u32)> + Sync);

/// Fill with `search`, in two passes.
fn twice(search: &dyn Search) -> Filling<'_> {
    Filling {
        search,
        passes: Passes::Two,
        written: None,
    }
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
    check_recorded(k, st, sig, body, search.map(twice)).map(|r| r.fills.terms)
}

fn check_recorded<'k>(
    k: &'k Kernel<'_>,
    st: &mut Store,
    sig: &FnSig,
    body: &Stmt,
    filling: Option<Filling<'k>>,
) -> Chk<BodyResult> {
    let mut result = check_pass(k, st, sig, body, filling.map(|f| f.search))?;
    let again = filling.is_some_and(|f| f.passes == Passes::Two);
    if again && !result.fills.is_empty() {
        // Do this before a worker publishes solutions for session reuse.
        let mut filled = body.clone();
        result.fills.apply(st, k.snaps(), &mut filled);
        let checked = check_pass(k, st, sig, &filled, None)?;
        // The job's signature log already spans both passes. A search can
        // consult statics that the explicit proof no longer mentions.
        let (reads, more) = (&mut result.reads.statics, checked.reads.statics);
        reads.missed |= more.missed;
        for index in more.found {
            if !reads.found.contains(&index) {
                reads.found.push(index);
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
    need!(
        sig.params
            .iter()
            .all(|(_, (mode, ty))| *mode != Mode::Val || !k.is_unsized(st, ty))
            && !matches!(&sig.ret, FnResult::Owned { ty } if k.is_unsized(st, ty)),
        Rule::CtxUnsized,
        "an unsized argument or result by value"
    );
    let entry = entry_state(k, st, sig);
    if sig.erased {
        erase::erased_sig(k, st, sig)?;
        erase::erased_body(k, st, body)?;
    }
    asm::asm_code(k, st, body)?;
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
            terms: c.fills.terms,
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

/// Two function pointer types that differ, if at all, in the propositions
/// that their parameters and results prove.
fn apart_from_proofs(a: &Ty, b: &Ty) -> bool {
    fn all(xs: &[Ty], ys: &[Ty]) -> bool {
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same(x, y))
    }
    fn same(x: &Ty, y: &Ty) -> bool {
        match (x, y) {
            (Ty::Logical { .. }, Ty::Logical { .. }) => true,
            (Ty::Tuple { elems, .. }, Ty::Tuple { elems: ys, .. }) => all(elems, ys),
            _ => x == y,
        }
    }
    match (a, b) {
        (
            Ty::FnPtr { modes, params, ret },
            Ty::FnPtr {
                modes: ms,
                params: ps,
                ret: r,
            },
        ) => modes == ms && all(params, ps) && same(ret, r),
        _ => false,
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
            .enumerate()
            .map(|(i, q)| {
                (
                    q.0.clone(),
                    Local {
                        ty: q.1.1.clone(),
                        access: match sig.called_mode(i) {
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
            .map(|q| q.name)
            .chain(sig.generic.iter().map(|q| Name::new(&q.0)))
            .filter(|x| !sig.closed.iter().any(|y| y == x))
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
    types: &[(Name, Ty)],
    evs: &[(Name, Vec<super::Ev>)],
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
                        r#trait: b.r#trait,
                        args: args.clone().into(),
                        indices: List::new(),
                        bindings: List::new(),
                    };
                    (recv.clone(), bound)
                });
                let ty = Ty::Assoc {
                    r#trait: b.r#trait,
                    name: (*name),
                    args: std::iter::once(recv.clone()).chain(args).collect(),
                    indices: List::new(),
                    evidence: super::Evidence(own.or(given).cloned().into_iter().collect()),
                };
                value = Some((ty, proves));
            }
        }
    }
    value
}

/// Check the graph of names before instantiating any bounds. Even a
/// depth limit permits exponentially many applications of a cyclic trait.
fn supertraits_acyclic(p: &Program) -> Chk<()> {
    // Missing supertraits are diagnosed by trait_bounds_ok.
    let edges: Vec<Vec<usize>> = p
        .traits
        .iter()
        .map(|t| {
            t.supers
                .iter()
                .filter_map(|s| super::lookup::position(&p.traits, &s.r#trait))
                .collect()
        })
        .collect();
    if let Some(i) = proverb_work::graph::on_cycle(&edges)
        .iter()
        .position(|&cycle| cycle)
    {
        let name = &p.traits[i].name;
        let detail = format!("{name} is its own supertrait");
        return Err(CoreError::new(Rule::CheckTrait, detail).in_decl(name));
    }
    Ok(())
}

/// The rules for trait declarations and their defaults (`core.check.trait`),
/// except for the defaults of the checked prefix. [`impl_ok`] has those for
/// implementations.
fn traits_ok(k: &Kernel<'_>, st: &mut Store, base: Option<&Program>) -> Chk<()> {
    let p = k.program;
    for t in p.traits.iter().skip(base.map_or(0, |b| b.traits.len())) {
        trait_defaults_ok(k, st, t)?;
    }
    p.traits.iter().try_for_each(|t| trait_bounds_ok(k, st, t))
}

/// A default body is a function over `Self: I` and the trait's parameters,
/// then the member's own, with the member's signature.
fn trait_defaults_ok(k: &Kernel<'_>, st: &mut Store, t: &super::TraitDecl) -> Chk<()> {
    {
        need!(
            t.param_decls.is_empty() || t.param_decls.iter().map(|p| &p.name).eq(&t.params),
            Rule::CheckTrait,
            "inconsistent parameter declarations in {}",
            t.name
        );
        need!(
            t.marked_params
                .iter()
                .all(|n| n == "Self" || t.params.contains(n))
                && t.marked_assocs.iter().all(|n| t.assocs.contains(n)),
            Rule::Level,
            "unknown type marked in {}",
            t.name
        );
        let lead = super::kernel::lead(st, t);
        k.declaration_levels(st, &t.name, &lead, &t.indices, [])?;
        for (m, sig) in &t.members {
            need!(
                !sig.type_params.iter().any(|p| p.any_level),
                Rule::Level,
                "a member cannot introduce a level parameter"
            );
            // A default body has the member's parameters and types, as
            // checked below, and its own levels are checked with every
            // function's, with the classes that a call gives it
            // (`member_bounds`). What it knows of `Self` is at least this.
            if lookup(&t.defaults, m.as_str()).is_some() {
                continue;
            }
            signature_levels(
                k,
                st,
                m,
                &[lead.as_slice(), sig.type_params.as_slice()].concat(),
                &t.indices,
                sig,
            )?;
        }
    }
    need!(
        t.maybe_linear_assocs.iter().all(|n| t.assocs.contains(n)),
        Rule::CheckTrait,
        "unknown associated type marked ?Discard in {}",
        t.name
    );
    need!(
        t.maybe_local_assocs.iter().all(|n| t.assocs.contains(n)),
        Rule::CheckTrait,
        "unknown associated type marked ?Send in {}",
        t.name
    );
    need!(
        (t.maybe_linear_params.iter().chain(&t.maybe_local_params)).all(|n| t.params.contains(n)),
        Rule::CheckTrait,
        "unknown type parameter marked in {}",
        t.name
    );
    need!(
        t.copy_assocs.iter().all(|n| t.assocs.contains(n)),
        Rule::CheckTrait,
        "unknown associated type marked Copy in {}",
        t.name
    );
    need!(
        t.lent_assocs.iter().all(|n| t.assocs.contains(n)),
        Rule::CheckTrait,
        "an associated type lent by a member is not that of {}",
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
            let Some(fs) = k.sig(st, &super::Callee::Fn { g: (*f) }, &[]) else {
                fail!(Rule::CheckTrait, "no function {f}")
            };
            let lead = super::kernel::lead(st, t);
            // a call checks the member's marks of `Self`, the trait's
            // parameters and its indices, not those of its default
            let of_trait = (lead.iter().map(|q| q.name.as_str()))
                .chain(t.indices.iter().map(|q| q.0.as_str()));
            for x in of_trait {
                need!(
                    !fs.closed.iter().any(|c| c == x) || msig.closed.iter().any(|c| c == x),
                    Rule::AnyWitness,
                    "{f} bounds a parameter Closed, which {}::{m} does not",
                    t.name
                );
            }
            let params = |st: &mut Store, s: &FnSig| -> Vec<(Mode, Ty)> {
                s.params
                    .iter()
                    .map(|(_, (m, t))| (*m, k.norm_ty(st, t)))
                    .collect()
            };
            let ret = |st: &mut Store, s: &FnSig| match &s.ret {
                FnResult::Owned { ty } => FnResult::Owned {
                    ty: k.norm_ty(st, ty),
                },
                FnResult::Places { components } => FnResult::Places {
                    components: components
                        .iter()
                        .map(|(m, t)| (*m, k.norm_ty(st, t)))
                        .collect(),
                },
            };
            // and the trait's indices first among its logical parameters
            let n = t.indices.len();
            let ok = fs.type_params.len() == lead.len() + msig.type_params.len()
                && fs.type_params[lead.len()..] == msig.type_params[..]
                && fs.type_params.iter().zip(&lead).all(|(q, r)| {
                    q.name == r.name
                            && q.r#const == r.r#const
                        // the default may ask more classes than the trait:
                        // a call of it gives them (`member_bounds`)
                        && (q.copy || !r.copy)
                        && (r.maybe_linear || !q.maybe_linear)
                        && (r.maybe_local || !q.maybe_local)
                        && q.phantom == r.phantom
                        // the trait's own bounds first: a call's evidence
                        // gives them first
                        && q.bounds.len() >= r.bounds.len()
                        && r.bounds.iter().zip(&q.bounds).all(|(b, a)| {
                            a.r#trait == b.r#trait && a.args == b.args && a.indices == b.indices
                        })
                })
                && fs.generic.len() == n + msig.generic.len()
                && fs.generic[..n] == t.indices[..]
                && closed_marks(&fs, lead.len(), n) == closed_marks(msig, 0, 0)
                && params(st, &fs) == params(st, msig)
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
    Ok(())
}

/// The traits that one names as supertraits, or for an associated type.
fn trait_bounds_ok(k: &Kernel<'_>, st: &mut Store, t: &super::TraitDecl) -> Chk<()> {
    let p = k.program;
    (|st: &mut Store| -> Chk<()> {
        for (n, b) in &t.assoc_bounds {
            need!(
                t.assocs.contains(n)
                    && declared(&p.traits, &b.r#trait).is_some_and(|j| {
                        j.params.len() == b.args.len() && j.indices.len() == b.indices.len()
                    }),
                Rule::CheckTrait,
                "invalid bound {} on {}::{n}",
                b.r#trait,
                t.name
            );
        }
        let mut closure = Vec::new();
        for s in &t.supers {
            if declared(&p.traits, &s.r#trait).is_none() {
                fail!(
                    Rule::CheckTrait,
                    "no trait {}, a supertrait of {}",
                    super::print::bound(st, s),
                    t.name
                )
            }
            // Name lookup reaches the first declaration. Keep checking
            // each row's own bounds even if another row has the same name.
            let inherited = k.bound_closure(&s.r#trait);
            if inherited.iter().any(|x| *x == t.name) {
                fail!(Rule::CheckTrait, "{} is its own supertrait", t.name)
            }
            closure.extend(inherited);
        }
        // the dictionaries its interface takes are of its supertraits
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
    .map_err(|e| e.or_decl(&t.name))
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
fn impl_ok(k: &Kernel<'_>, st: &mut Store, i: &super::Impl) -> Chk<()> {
    let p = k.program;
    (|st: &mut Store| -> Chk<()> {
        let Some(t) = declared(&p.traits, &i.r#trait) else {
            fail!(Rule::CheckTrait, "no trait {}", i.r#trait)
        };
        {
            let under=k.scoped(i.type_params.clone());
            k.declaration_levels(st,&i.name,&i.type_params,&i.indices,std::iter::once(&i.ty).chain(&i.args).chain(i.assoc_tys.iter().map(|(_,t)|t)))?;
            let lead=super::kernel::lead(st,t);
            let head:Vec<_>=std::iter::once(i.ty.clone()).chain(i.args.iter().cloned()).collect();
            need!(under.levels_ok(st,&i.indices,&lead,&head), Rule::LevelCheck,"the implementation has an argument of the wrong level");
            for (n,u) in &i.assoc_tys {
                need!(under.assoc_level_ok(st,&i.indices,t,n,u),Rule::LevelCheck,"the associated type has the wrong level");
            }
        }
        let vars: Vec<Name> = i
            .type_params
            .iter()
            .filter(|q| !q.r#const)
            .map(|q| q.name)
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
        let same = p
            .overlap_candidates(i)
            .filter(|j| super::overlap::impls_overlap(k, st, j, i))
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
            let mut sigma = vec![(Name::new("Self"), i.ty.clone())];
            sigma.extend(t.params.iter().cloned().zip(i.args.iter().cloned()));
            let iota = super::kernel::index_names(&t.indices, &i.trait_indices);
            // the receiver's logical variables become the implementation's
            // type's: a binding may name its snapshot type (`core.ty.assoc`)
            let asked = super::kernel::Asked::by(|note| {
                for s in &t.supers {
                    for u in s.args.iter().chain(s.bindings.iter().map(|(_, u)| u)) {
                        u.any_term_var(st, note);
                    }
                    for x in &s.indices {
                        x.any_var(st, note);
                    }
                }
            });
            let terms = under.type_model_terms(st, &sigma, &[], &asked);
            // `Self` meets the trait by this implementation, so an
            // associated type of a trait above it is the one this evidence
            // leads to
            let lead = super::kernel::lead(st, t);
            let evs = [(Name::new("Self"), vec![super::kernel::self_ev(st, i)])];
            let at = |st: &mut Store, u: &Ty| {
                // Substitute a supertrait's associated bindings with the
                // same layout terms used to instantiate its implementation.
                under.impls().ty_at(st, &lead, &sigma, &iota, &evs, u)
            };
            for (s, e) in t.supers.iter().zip(&i.supers) {
                let s = super::Bound {
                    r#trait: s.r#trait,
                    args: s.args.iter().map(|u| at(st, u)).collect(),
                    indices: (s.indices.iter())
                        .map(|x| x.subst(st, &terms).subst(st, &iota))
                        .collect(),
                    bindings: (s.bindings.iter())
                        .map(|(n, u)| (*n, at(st, u)))
                        .collect(),
                };
                if !under.proves_bound(st, e, &i.ty, &s) {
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
        for (q, u) in super::kernel::lead(st, t).iter().zip(std::iter::once(&i.ty).chain(&i.args)) {
            need!(
                under.has_classes(st, q, u),
                Rule::CheckTrait,
                "the implementation of {} is for a type that lacks a class {} asks for",
                i.r#trait,
                q.name
            );
        }
        let mut types = vec![(Name::new("Self"), i.ty.clone())];
        types.extend(t.params.iter().cloned().zip(i.args.iter().cloned()));
        // Substitute the trait's indices together with its type variables.
        // An implementation index may shadow a name in the trait.
        let mut terms = super::kernel::index_names(&t.indices, &i.trait_indices);
        if !i.argument_evidence.is_empty() {
            let asked = super::kernel::Asked::by(|note| {for p in &t.param_decls {for b in &p.bounds { for x in &b.indices { x.any_var(st,note); } for t in b.args.iter().chain(b.bindings.iter().map(|(_,t)|t)) { t.any_term_var(st,note); } }}}); terms.extend(under.type_model_terms(st, &types, &[], &asked));
        }
        let mut proofs = i.argument_evidence.iter();
        for (param, arg) in t.param_decls.iter().zip(&i.args) {
            for bound in &param.bounds {
                let goal = bound.subst_all(st, &types, &terms);
                need!(proofs.next().is_some_and(|e| under.proves_bound(st,e,arg,&goal)),
                    Rule::CheckEvidence, "unproved argument bound of {}", i.r#trait);
            }
        }
        need!(proofs.next().is_none(), Rule::CheckEvidence, "extra trait argument evidence");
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
                t.maybe_local_assocs.contains(n) || under.send(st, value),
                Rule::CheckTrait,
                "the associated type {}::{n} requires Send", i.r#trait
            );
            need!(
                !t.copy_assocs.contains(n) || under.copy(st, value),
                Rule::CheckTrait,
                "the associated type {}::{n} requires Copy", i.r#trait
            );
            need!(
                t.lent_assocs.contains(n) || !under.lent_only(st, value),
                Rule::CheckMerged,
                "the associated type {n} is only lent, and the trait does not declare it so"
            );
            let own: Vec<Tm> = (lookup(&i.assoc_binders, n.as_str()).into_iter().flatten())
                .map(|b| mk::var(st, b))
                .collect();
            let reqs = (under.impls())
                .assoc_requirements(st, t, n, &i.ty, &i.args, &i.trait_indices, &own);
            let evs = lookup(&i.assoc_evidence, n.as_str()).map(|v| v.as_slice()).unwrap_or(&[]);
            need!(
                evs.len() == reqs.len(),
                Rule::CheckEvidence,
                "the implementation of {} gives the wrong number of pieces of evidence for {n}",
                i.r#trait
            );
            for (b, e) in reqs.iter().zip(evs) {
                need!(under.proves_bound(st, e, value, b), Rule::CheckEvidence,
                    "the associated type {}::{n} requires {}, which its evidence does not prove", i.r#trait, b.r#trait);
            }
        }
        // `core.any.witness`: the parameters that the implementations above
        // bound `Closed` are given only what this one bounds `Closed`
        {
            let mut marked = super::send::Marked::default();
            let assoc = i.assoc_evidence.iter().flat_map(|(_, es)| es);
            for e in i.supers.iter().chain(&i.argument_evidence).chain(assoc) {
                under.marked_evidence(st, e, &mut marked);
            }
            let unmarked = (i.type_params.iter().map(|q| q.name.as_str()))
                .chain(i.indices.iter().map(|q| q.0.as_str()))
                .filter(|x| !i.closed.iter().any(|c| c == x));
            for x in unmarked {
                need!(
                    !marked.types.iter().any(|t| t.mentions(st, x))
                        && !marked.terms.iter().any(|t| under.occurs_tm(st, x, t)),
                    Rule::AnyWitness,
                    "an implementation that {} uses bounds a parameter Closed, which it does not",
                    i.name
                );
            }
        }
        // The witness has the trait's interface type at the implementation's
        // receiver, arguments and associated types, under its parameters
        // and indices.
        {
            // an associated type with logical parameters is a function of
            // them
            let own = super::kernel::self_ev(st, i);
            let assocs:Vec<_> = t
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
            let args:Vec<_> = i.args.iter().map(|u| under.model_image(st, u)).collect();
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
            let models:Vec<_>=std::iter::once(me).chain(args).chain(assocs).collect();
            let Some(interface)=under.interface_at(st,t,&models,&i.indices) else {
                fail!(Rule::LevelCheck,"the trait's interface has the wrong levels");
            };
            let all = models.into_iter().chain(dicts).collect();
            let want = super::kernel::apply_interface(st, interface, all);

            let mut scope = under.scope_context(st).to_vec();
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
            let Some(mut fs) = k.sig(st, &super::Callee::Fn { g: (*f) }, &[]) else {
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
            // a call through the trait checks the implementation's marks, not
            // those of the function that it runs
            let lead = (i.type_params.iter().map(|q| q.name.as_str()))
                .chain(i.indices.iter().map(|q| q.0.as_str()));
            for x in lead {
                need!(
                    !fs.closed.iter().any(|c| c == x) || i.closed.iter().any(|c| c == x),
                    Rule::AnyWitness,
                    "{f} bounds a parameter Closed, which its implementation does not"
                );
            }
            fs.type_params.drain(..i.type_params.len());
            fs.generic.drain(..i.indices.len());
            let mut types = vec![(Name::new("Self"), i.ty.clone())];
            types.extend(t.params.iter().cloned().zip(i.args.iter().cloned()));
            // The member's own type parameters are compared by position:
            // the function may name them differently.
            // `Self` meets the trait by this implementation, at its own
            // parameters; the member's own parameters by their bounds
            // (`core.check.evidence`)
            let mut evs = vec![(Name::new("Self"), vec![super::kernel::self_ev(st, i)])];
            evs.extend(super::kernel::evidence_for(&t.param_decls, &i.argument_evidence));
            evs.extend(msig.type_params.iter().zip(&fs.type_params).map(|(u, v)| {
                (u.name, super::kernel::bound_evs(v))
            }));
            let default = lookup(&t.defaults, m.as_str())
                .and_then(|g| k.sig(st, &super::Callee::Fn { g: (*g) }, &[]));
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
                            need!(under.proves_bound(st, e, &recv, b), Rule::CheckEvidence,
                                "the evidence of {f} for a projection does not prove {}", b.r#trait);
                        }
                        value
                    }
                };
                types.push((u.name, value));
            }
            let mut lead = super::kernel::lead(st, t);
            lead.extend(msig.type_params.iter().cloned());
            // The member as it declares itself: under the function's bounds a
            // binding of the member would take the value the function gives it.
            let mut asked = i.type_params.clone();
            for (u, v) in msig.type_params.iter().zip(&fs.type_params) {
                let bounds = (u.bounds.iter()).map(|b| b.subst_all(st, &types, &[])).collect();
                asked.push(TyParam { name: v.name, bounds, ..u.clone() });
            }
            let exp = k.scoped(asked).subst_sig(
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

/// Which of a signature's type parameters, generic parameters and `gives`
/// entries are `Closed`, in order, after the first `types` type parameters
/// and `generic` generic parameters. A call through a trait checks the marks
/// of the member, not those of the function it runs (`closedMarks`).
fn closed_marks(s: &FnSig, types: usize, generic: usize) -> Vec<bool> {
    let names = (s.type_params.iter().skip(types).map(|q| q.name.as_str()))
        .chain((s.generic.iter().skip(generic).chain(&s.gives)).map(|(x, _)| x.as_str()));
    (names.map(|x| s.closed.iter().any(|y| y == x))).collect()
}

/// Every type that has the classes of `r` has those of `q`
/// (`Kernel.asksNoMore`).
fn asks_no_more(q: &TyParam, r: &TyParam) -> bool {
    (!q.copy || r.copy)
        && (!q.phantom || r.phantom)
        && (q.maybe_linear || !r.maybe_linear)
        && (q.maybe_local || !r.maybe_local)
        && (q.maybe_foreign || !r.maybe_foreign)
        && (q.any_level || !r.any_level)
}

/// Two bounds are the same up to conversion (`Kernel.sameBound`).
fn same_bound(
    k: &Kernel,
    st: &mut Store,
    l: &[(String, LogicalTy)],
    b: &super::Bound,
    c: &super::Bound,
) -> bool {
    b.r#trait == c.r#trait
        && b.args.len() == c.args.len()
        && b.indices.len() == c.indices.len()
        && b.bindings.len() == c.bindings.len()
        && (b.args.iter().zip(&c.args)).all(|(t, u)| k.conv_ty(st, l, t, u))
        && (b.indices.iter().zip(&c.indices)).all(|(t, u)| k.same(st, l, t, u))
        && b.bindings
            .iter()
            .all(|(n, t)| (c.bindings.iter()).any(|(m, u)| n == m && k.conv_ty(st, l, t, u)))
}

/// A signature's logical entries match another's (`core.check.trait`,
/// `Kernel.entriesConvert`): the type parameters by what they ask of
/// their arguments, and the generic parameters, the `needs` entries and the
/// `gives` entries pairwise, each convertible to the other's under what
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
    if closed_marks(sig, 0, 0) != closed_marks(other, 0, 0) {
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
    // What meets the bounds of a call is passed by position, so the bounds
    // are the same in the same order. The member fixes the type of a hidden
    // parameter, which comes last: a function that needs nothing of it leaves
    // out what the member asks, there and in each later one.
    let mut left_out = false;
    // Equal under what the member asks: under the function's own bounds, a
    // binding would prove itself.
    let own = k.scope.len() - sig.type_params.len();
    let mut asked = k.scope[..own].to_vec();
    for (q, r) in sig.type_params.iter().zip(&other.type_params) {
        let bounds = (r.bounds.iter())
            .map(|b| b.subst_all(st, &[], &rename))
            .collect();
        asked.push(TyParam {
            name: q.name,
            bounds,
            ..r.clone()
        });
    }
    let asked = k.scoped(asked);
    for (q, r) in sig.type_params.iter().zip(&other.type_params) {
        let fixed = r.name.starts_with("$where");
        left_out |= fixed && q.bounds.is_empty() && !r.bounds.is_empty();
        let bounds = match left_out {
            true => q.bounds.is_empty(),
            false => {
                q.bounds.len() == r.bounds.len()
                    && q.bounds.iter().zip(&r.bounds).all(|(b, c)| {
                        // a bound may name the logical parameters
                        let c = c.subst_all(st, &[], &rename);
                        same_bound(&asked, st, &l, b, &c)
                    })
            }
        };
        if !bounds || !asks_no_more(q, r) || !fixed && !asks_no_more(r, q) {
            return Err(Cause::TraitSignature);
        }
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
fn mem_op_ok(
    op: super::MemOp,
    sig: &FnSig,
    phantom: &mut dyn FnMut(&Ty) -> bool,
    static_mut: Option<&Ty>,
    cell: &dyn Fn(&Ty) -> Option<Ty>,
) -> bool {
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
    if op == M::GrantsAligned {
        return sig.erased
            && !sig.c_abi
            && tps.len() == 1
            && unit
            && matches!(ps.as_slice(), [(Mode::Shr, g)] if phantom(g));
    }
    // Owned casts change the records only. The recast also transfers the
    // permission recording the carve. Neither may touch a runtime value.
    if matches!(op, M::CoerceCells | M::Recast) {
        return sig.erased
            && !sig.c_abi
            && tps.len() == 2
            && by_val
            && match (op, ps.as_slice(), &sig.ret) {
                (M::CoerceCells, [(_, g)], FnResult::Owned { ty: h }) => phantom(g) && phantom(h),
                (
                    M::Recast,
                    [(_, g), (_, s)],
                    FnResult::Owned {
                        ty: Ty::Tuple { elems, proofs },
                    },
                ) => {
                    proofs.is_empty()
                        && matches!(elems.as_slice(), [h, r] if phantom(g) && phantom(s) && phantom(h) && phantom(r))
                }
                _ => false,
            };
    }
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
    let bytes = |t: &Ty| {
        matches!(t, Ty::Ptr { target } if matches!(**target,
            Ty::Int { width: 8, signed: false, size: false }))
    };
    match (op, tps.as_slice(), ps.as_slice()) {
        (M::ReserveSystem, [], [(Mode::Val, size), (Mode::Val, align)]) => {
            usize(size)
                && size == align
                && matches!(&sig.ret, FnResult::Owned { ty: Ty::Named { args, .. } }
                    if matches!(args.as_slice(), [data] if block(data, phantom)))
        }
        (M::ReturnSystem, [], [(Mode::Val, _), (Mode::Val, fresh)]) => unit && phantom(fresh),
        (M::EnterInline, _, [(Mode::Mut, _)]) => {
            matches!(&sig.ret, FnResult::Owned { ty: ty @ Ty::Tuple { elems, .. } }
                if elems.iter().any(bytes) && block(ty, phantom))
        }
        (M::LeaveInline, _, [(Mode::Mut, _), (Mode::Val, fresh)]) => unit && phantom(fresh),
        (M::InlineBytes, _, [(Mode::Val, Ty::Ptr { .. }), rest @ ..]) => {
            rest.iter().all(|(m, t)| *m == Mode::Val && phantom(t))
                && matches!(&sig.ret, FnResult::Owned { ty: ty @ Ty::Tuple { elems, .. } }
                    if elems.iter().any(bytes) && block(ty, phantom))
        }
        (M::InlineBlock, _, [(Mode::Val, q), rest @ ..]) => {
            bytes(q)
                && rest.iter().all(|(m, t)| *m == Mode::Val && phantom(t))
                && matches!(&sig.ret, FnResult::Owned { ty } if block(ty, phantom))
        }
        (M::StaticMark, [t], [(Mode::Shr, _)]) => {
            static_mut.is_some_and(|s| is_param(s, t))
                && matches!(&sig.ret, FnResult::Owned { ty: Ty::Tuple { elems, .. } }
                    // the answer is the one part with bytes
                    if elems.contains(&Ty::Bool)
                        && elems.iter().filter(|t| !phantom(t)).count() == 1)
        }
        (M::StaticStorage, [t], [(Mode::Shr, _), rest @ ..]) => {
            static_mut.is_some_and(|s| is_param(s, t))
                && rest.iter().all(|(m, t)| *m == Mode::Val && phantom(t))
                && matches!(&sig.ret, FnResult::Owned { ty: ty @ Ty::Tuple { elems, .. } }
                    if elems.iter().any(|e| ptr(e, t)) && block(ty, phantom))
        }
        (M::StaticUnmark, [t], [(Mode::Shr, _), (Mode::Val, claim)]) => {
            static_mut.is_some_and(|s| is_param(s, t)) && unit && phantom(claim)
        }
        (M::CellNew, [t], [(Mode::Val, v)]) => {
            is_param(v, t)
                && matches!(&sig.ret, FnResult::Owned { ty }
                    if cell(ty).is_some_and(|c| is_param(&c, t)))
        }
        (M::CellInto, [t], [(Mode::Val, c)]) => {
            cell(c).is_some_and(|c| is_param(&c, t))
                && matches!(&sig.ret, FnResult::Owned { ty } if is_param(ty, t))
        }
        (M::CellAt, [t], [(Mode::Shr, c)]) => {
            cell(c).is_some_and(|c| is_param(&c, t))
                && matches!(&sig.ret, FnResult::Owned { ty } if ptr(ty, t))
        }
        (M::CellGet, [t, ..], [(Mode::Shr, c), (Mode::Shr, right)]) => {
            cell(c).is_some_and(|c| is_param(&c, t)) && phantom(right) && place(false, t)
        }
        (M::CellGetMut, [t, ..], [(Mode::Shr, c), (Mode::Mut, right)]) => {
            cell(c).is_some_and(|c| is_param(&c, t)) && phantom(right) && place(true, t)
        }
        (M::FreshEmpty, [], []) => {
            matches!(&sig.ret, FnResult::Owned { ty } if block(ty, phantom))
        }
        (M::Zeroed, [t], []) => matches!(&sig.ret, FnResult::Owned{ty} if is_param(ty,t)),
        (M::SliceBound, [t], [(Mode::Shr, Ty::Slice { elem })]) => unit && is_param(elem, t),
        (M::SliceBound, [t], [(Mode::Shr, a)]) => unit && is_param(a, t),
        (M::View | M::CoerceRef, [t, u], [(Mode::Shr, p)]) => is_param(p, t) && place(false, u),
        (M::ViewMut | M::CoerceMut, [t, u], [(Mode::Mut, p)]) => is_param(p, t) && place(true, u),
        (M::Common, [t, u], [(Mode::Shr, p), (Mode::Val, i)]) => {
            is_param(p, t)
                && usize(i)
                && matches!(&sig.ret, FnResult::Owned { ty } if is_param(ty, u))
        }
        (M::Transmute, [u], [(Mode::Shr, Ty::Slice { elem })]) => {
            matches!(
                **elem,
                Ty::Int {
                    width: 8,
                    signed: false,
                    size: false
                }
            ) && matches!(&sig.ret,FnResult::Owned{ty} if is_param(ty,u))
        }
        (M::Coerce, [t, u], [(Mode::Val, p)])
        | (M::Transmute, [t, u], [(Mode::Val | Mode::Shr, p)]) => {
            is_param(p, t) && matches!(&sig.ret,FnResult::Owned{ty} if is_param(ty,u))
        }
        (
            M::TagSet | M::TagClear | M::TagBits,
            [t, mask],
            [(Mode::Val, src), (Mode::Val, word)],
        ) => {
            let FnResult::Owned { ty: result } = &sig.ret else {
                return false;
            };
            let option = |ty: &Ty| {
                matches!(ty, Ty::Named { name, args, .. }
                if name == "foundation::option::Option" && matches!(args.as_slice(), [p] if ptr(p, t)))
            };
            let tagged = |ty: &Ty| {
                matches!(ty, Ty::Named { name, args, .. }
                if name == "foundation::mem::Tagged" && matches!(args.as_slice(),
                    [u, Ty::Const { arg: super::Len::Param { name } }] if is_param(u, t) && name == *mask))
            };
            !sig.type_params[0].r#const
                && sig.type_params[1].r#const
                && usize(word)
                && match op {
                    M::TagSet => option(src) && tagged(result),
                    M::TagClear => tagged(src) && option(result),
                    _ => tagged(src) && usize(result),
                }
        }
        (M::PtrAddress, [], [(Mode::Shr, Ty::Slice { elem })]) => {
            matches!(
                **elem,
                Ty::Int {
                    width: 8,
                    signed: false,
                    size: false
                }
            ) && matches!(&sig.ret,FnResult::Owned{ty} if usize(ty))
        }
        (M::PtrAddress, [t], [(Mode::Val, p)]) => {
            ptr(p, t) && matches!(&sig.ret,FnResult::Owned{ty} if usize(ty))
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
        (M::StaticGet, [t], [(Mode::Val, Ty::Static { target })]) => {
            is_param(target, t) && place(false, t)
        }
        // which static it is, and its type, is for the program to say
        // (`shared_place_ok`)
        (M::SharedStatic { .. }, [], needs) => {
            needs.iter().all(|(m, t)| *m == Mode::Shr && phantom(t))
                && sig.generic.is_empty()
                && sig.needs.is_empty()
                && sig.gives.is_empty()
                && matches!(&sig.ret, FnResult::Places { components }
                    if matches!(components.as_slice(), [(false, _)]))
        }
        (M::SameType, [_, _], []) => matches!(sig.ret, FnResult::Owned { ty: Ty::Bool }),
        (M::SizeOf | M::AlignOf | M::ViewStride, [_], []) => {
            matches!(&sig.ret, FnResult::Owned { ty } if usize(ty))
        }
        _ => false,
    }
}

/// The signature has the run-time shape of the atomic step
/// (`Exec.atomicOk`, `mach.atomic`): the pointer, the values, the orders, and
/// then only parameters with no run-time part. An order is a value of a type
/// parameter of its own. What the step gives is the only part of the result
/// with bytes.
fn atomic_ok(op: super::AtomicOp, sig: &FnSig, phantom: &mut dyn FnMut(&Ty) -> bool) -> bool {
    use super::AtomicOp as A;
    let FnResult::Owned { ty: ret } = &sig.ret else {
        return false;
    };
    let ps: Vec<(Mode, &Ty)> = sig.params.iter().map(|q| (q.1.0, &q.1.1)).collect();
    let param = |t: &Ty| match t {
        Ty::Param { name } if sig.type_params.iter().any(|p| p.name == *name) => Some(*name),
        _ => None,
    };
    let place = match ps.first() {
        Some((Mode::Val, Ty::Ptr { target })) => param(target),
        _ => None,
    };
    let is_value = |t: &Ty| place.is_some() && param(t) == place;
    let is_order = |t: &Ty| param(t).is_some_and(|t| Some(t) != place);
    let (values, orders) = (op.places(), op.places() + op.values());
    let rest = orders + op.orders();
    if sig.erased
        || sig.c_abi
        || (op != A::Fence && place.is_none())
        || ps.len() < rest
        || !(ps[values..orders].iter()).all(|(m, t)| *m == Mode::Val && is_value(t))
        || !(ps[orders..rest].iter()).all(|(m, t)| *m == Mode::Val && is_order(t))
        || !(ps[rest..].iter()).all(|(m, t)| *m != Mode::Mut && phantom(t))
    {
        return false;
    }
    let parts = match ret {
        Ty::Tuple { elems, .. } => elems.as_slice(),
        t => std::slice::from_ref(t),
    };
    let gives: Vec<&Ty> = parts.iter().filter(|t| !phantom(t)).collect();
    match (op, gives.as_slice()) {
        (A::Store | A::Fence, gives) => gives.is_empty(),
        (A::CompareExchange, [Ty::Bool, t]) => is_value(t),
        (A::CompareExchange, _) => false,
        (_, [t]) => is_value(t),
        _ => false,
    }
}

/// `phantom` says whether a type has no run-time part (`types.class.phantom`),
/// and `static_mut` is `T` if the first parameter is a `StaticMut<T>`.
pub fn intrinsic_ok(
    i: super::Intrinsic,
    sig: &FnSig,
    phantom: &mut dyn FnMut(&Ty) -> bool,
    static_mut: Option<&Ty>,
    cell: &dyn Fn(&Ty) -> Option<Ty>,
) -> bool {
    use super::{ArithOp as A, BitsOp as B, BytesOp, Intrinsic as I, Len, OpMode};
    // A memory operation (`mach.model`) is checked for its runtime shape.
    if let I::Mem { op } = i {
        return mem_op_ok(op, sig, phantom, static_mut, cell);
    }
    if let I::Atomic { op } = i {
        return atomic_ok(op, sig, phantom);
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
/// result `e`, whose fit `e <= 2^W - 1` comes from the proof parameter,
/// `e + 1 <= 2^W`, through `Nat.le_of_succ_le_succ'`.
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

/// The value that the logic states, if any, for the result of type `r` of a
/// function declared as `sig`, over that function's own parameters.
pub(super) fn result_value(st: &mut Store, sig: &FnSig, r: &Ty) -> Option<Tm> {
    let types: Vec<&str> = sig.type_params.iter().map(|q| q.name.as_str()).collect();
    let ins: Vec<(&str, &Ty)> = sig.params.iter().map(|p| (p.0.as_str(), &p.1.1)).collect();
    let proofs: Vec<&str> = sig.needs.iter().map(|q| q.name.as_str()).collect();
    prim_value(st, sig.intrinsic?, &types, &ins, r, &proofs)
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
    // `x + 1 <= m + 1` from `pf : x <= m`, and back. The kernel computes
    // `m + 1` for a numeral `m`.
    let raised = |x: TT, m: u128, pf: TT| apps(c("Nat.succ_le_succ'", &[]), [x, nat(m), pf]);
    let lowered = |x: TT, m: u128, pf: TT| apps(c("Nat.le_of_succ_le_succ'", &[]), [x, nat(m), pf]);
    // The value `e` of a `W`-bit unsigned result, from `pf : e + 1 <= 2^W`,
    // `e` bound once by a `let` (its fit mentions it twice more): `pf` has
    // no loose bound variables.
    let fitting = |w: u32, e: TT, pf: TT| -> Option<TT> {
        let (domain, range) = super::kernel::int_parts(w, false).ok()?;
        let e0 = TT::Bound { i: 0 };
        let fits = lowered(e0.clone(), u128::MAX >> (128 - w.min(128)), pf);
        Some(TT::LetE {
            ty: Arc::new(c("Nat", &[])),
            value: Arc::new(e),
            body: Arc::new(apps(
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
            let l = super::tree::var(&super::kernel::layout_name(t));
            return Some(super::layout::snapshot(w, l, op == super::MemOp::SizeOf));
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
                let fits = lowered(x.clone(), cap(wt, true), super::tree::var(pf));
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
                    r#type: Arc::new(super::tree::int_ty(w, true)),
                },
                super::ShapeTree::Scalar {
                    r#type: Arc::new(super::tree::bool_ty()),
                },
            ],
        );
        return Some(TT::Record {
            s: Arc::new(shape),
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
            let snd = apps(
                c("PSigma.snd", &[1, 0]),
                [embed(&domain), embed(&range), super::tree::var(v)],
            );
            let max = u128::MAX >> (128 - w.min(128));
            raised(int_model(w, false, v), max, snd)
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
                    r#type: Arc::new(super::tree::int_ty(w, false)),
                },
                super::ShapeTree::Scalar {
                    r#type: Arc::new(super::tree::bool_ty()),
                },
            ],
        );
        return Some(TT::Record {
            s: Arc::new(shape),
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
            let max = u128::MAX >> (128 - w.min(128));
            let ones = nat(max);
            let yes = apps(c("Eq.refl", &[1]), [c("Bool", &[]), c("Bool.true", &[])]);
            let below = raised(x.clone(), max, snd);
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
            super::BoundDecl::Inductive { d } => declared(&p.inductives, name) == Some(d),
            super::BoundDecl::Trait { d } => declared(&p.traits, name) == Some(d),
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
    let prop = || TT::Sort { u: 0.into() };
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

/// `perm.struct`: an unpack or destruct of a sealed struct outside its
/// module.
const OPENED_SEALED: &str = "the struct is sealed: its fields are opened only in its own module";

/// Whether a struct has a field named like a side of a `Merged`.
fn has_side(d: &super::StructDecl) -> bool {
    d.fields.iter().any(|f| other_side(&f.0).is_some())
}

/// `core.check.merged`: `Merged` is one struct of two sides, with no cleanup
/// of its own, and no other struct has fields of their names.
fn merged_ok(p: &Program) -> Chk<()> {
    let mut seen = false;
    for d in &p.structs {
        let side = |(name, ty): &(String, Ty), side: &str, q: &TyParam| {
            name == side && matches!(ty, Ty::Param { name } if *name == q.name)
        };
        let ok = if d.merged {
            let sides = match (&d.type_params[..], &d.fields[..]) {
                ([a, b], [left, right]) => side(left, LEFT_SIDE, a) && side(right, RIGHT_SIDE, b),
                _ => false,
            };
            let plain = !d.copy && !d.c_abi && d.drop.is_none() && d.own.is_none();
            sides && plain && d.indices.is_empty() && !std::mem::replace(&mut seen, true)
        } else {
            !has_side(d)
        };
        if !ok {
            let detail = "the sides of a `Merged` are its two fields, and those of no other struct";
            return Err(CoreError::new(Rule::CheckMerged, detail).in_decl(&d.name));
        }
    }
    Ok(())
}

/// `types.class.phantom`: a struct declared `Phantom` has only Phantom
/// fields, under its own type parameters.
fn struct_phantom_ok(k: &Kernel<'_>, st: &mut Store, d: &super::StructDecl) -> Chk<()> {
    let under = k.scoped(d.type_params.clone());
    if d.phantom && !d.parts().all(|t| under.phantom(st, t)) {
        let detail = "a field of a type declared Phantom has a runtime representation";
        return Err(CoreError::new(Rule::TypesClassPhantom, detail).in_decl(&d.name));
    }
    Ok(())
}

/// `core.check.prim`: an order of atomic steps (`mach.atomic`) is known by
/// its type alone.
fn struct_order_ok(d: &super::StructDecl) -> Chk<()> {
    if d.order.is_some()
        && !(d.type_params.is_empty() && d.indices.is_empty() && d.fields.is_empty())
    {
        let detail = "an order of atomic steps is a struct with no parameters or fields";
        return Err(CoreError::new(Rule::CheckPrim, detail).in_decl(&d.name));
    }
    Ok(())
}

/// `cell.primitive`: the content of a cell is its one type parameter, and
/// the declaration says nothing else of it.
fn struct_cell_ok(d: &super::StructDecl) -> Chk<()> {
    let Some(content) = &d.cell else {
        return Ok(());
    };
    let own = matches!((&d.type_params[..], content), ([q], Ty::Param { name })
        if q.name == *name && !q.r#const);
    let classes = d.c_abi || d.linear || d.copy || d.phantom || d.foreign || d.merged;
    let ok = own
        && d.fields.is_empty()
        && d.plain
        && !classes
        && d.drop.is_none()
        && d.own.is_none()
        && d.align.is_none()
        && d.order.is_none()
        && d.sealed.is_some();
    match ok {
        true => Ok(()),
        false => {
            let detail = "the declaration is not that of a cell's content";
            Err(CoreError::new(Rule::CellPrimitive, detail).in_decl(&d.name))
        }
    }
}

/// `core.type.exact`: a parameter that a struct's declaration says is a proof
/// has a proposition for its type. An exact type says nothing about it.
fn proof_indices_ok(k: &Kernel<'_>, st: &mut Store, d: &super::StructDecl) -> Chk<()> {
    let under = k.scoped(d.type_params.clone());
    for (i, (x, a)) in d.indices.iter().enumerate() {
        if !d.proof_indices.contains(x) {
            continue;
        }
        let prop = LogicalTy::Ty {
            r#type: mk::sort(st, 0),
        };
        let proves = super::exact::as_term(st, a)
            .is_some_and(|a| under.check(st, &d.indices[..i], &a, &prop).is_ok());
        if !proves {
            let detail = format!("its parameter {x} is no proof");
            return Err(CoreError::new(Rule::TypeExact, detail).in_decl(&d.name));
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

/// `core.check.spare`: each condition on a number is proved of every snapshot
/// of the struct.
fn conditions_ok(k: &Kernel<'_>, st: &mut Store, d: &super::StructDecl) -> Chk<()> {
    if d.conditions.is_empty() {
        return Ok(());
    }
    let under = k.scoped(d.type_params.clone());
    let me = own_type(st, d);
    let own = under.shape_of_ty(st, &me);
    for condition in &d.conditions {
        let fail = |detail: &str| {
            let detail = format!("{}: {detail}", condition.field);
            Err(CoreError::new(Rule::CheckSpare, detail).in_decl(&d.name))
        };
        let number = d.number_type(condition);
        let Some(Ty::Int { width, signed, .. }) = number.map(|t| under.norm_ty(st, t)) else {
            return fail("a condition is on a field that is no integer");
        };
        let shape = match &condition.given {
            None => own,
            Some(given) if same_but_for(d, &me, given, &condition.field) => {
                under.shape_of_ty(st, given)
            }
            Some(_) => return fail("a condition is at a type that is not the struct"),
        };
        let Some(s) = shape else {
            return fail("the struct has no snapshot type");
        };
        let value = mk::var(st, SNAPSHOT);
        let value = mk::field(st, value, &condition.field);
        let mut number = super::kernel::int_model_of(st, width, signed, value);
        if !signed {
            let f = super::kernel::c(st, "Int.ofNat", &[]);
            number = super::kernel::apps(st, f, [number]);
        }
        let Some(goal) = condition.prop(st, number) else {
            return fail("the count of a shift in a bound may be negative");
        };
        let l = [(SNAPSHOT.to_string(), LogicalTy::Snap { s })];
        let goal = LogicalTy::Ty { r#type: goal };
        if under.check(st, &l, &condition.proof, &goal).is_err() {
            return fail("the proof does not show that the field meets the condition");
        }
    }
    Ok(())
}

/// Whether `given` is the struct `d` as it is at its own parameters, `me`, but for
/// the one that is the type of the field `f`.
fn same_but_for(d: &super::StructDecl, me: &Ty, given: &Ty, f: &str) -> bool {
    let named = |t: &Ty| match t {
        Ty::Named {
            name,
            args,
            indices,
            ..
        } => Some((*name, args.clone(), indices.clone())),
        _ => None,
    };
    let (Some((n, own, is)), Some((m, args, js))) = (named(me), named(given)) else {
        return false;
    };
    let field = (d.fields.iter().find(|(g, _)| g == f)).map(|(_, t)| t);
    n == m
        && *is == *js
        && own.len() == args.len()
        && (own.iter().zip(args.iter())).all(|(p, a)| a == p || field == Some(p))
}

/// A struct at its own parameters.
fn own_type(st: &mut Store, d: &super::StructDecl) -> Ty {
    Ty::Named {
        name: d.name.clone().into(),
        args: d.type_params.iter().map(TyParam::arg).collect(),
        indices: d.indices.iter().map(|(x, _)| mk::var(st, x)).collect(),
        evidence: super::Evidence(
            (d.type_params.iter())
                .flat_map(super::kernel::bound_evs)
                .collect(),
        ),
    }
}

/// `types.class.phantom`: an enum declared `Phantom` has at most one variant
/// (two need a tag at run time), whose payloads are Phantom under its own
/// type parameters.
fn enum_representation_ok(k: &Kernel<'_>, st: &mut Store, d: &super::EnumDecl) -> Chk<()> {
    if let Some(observe) = d.storage {
        let under = k.scoped(d.type_params.clone());
        let me = Ty::Named {
            name: d.name.clone().into(),
            args: d.type_params.iter().map(TyParam::arg).collect(),
            indices: vec![].into(),
            evidence: super::Evidence(
                d.type_params
                    .iter()
                    .flat_map(super::kernel::bound_evs)
                    .collect(),
            ),
        };
        let snap = under.image(st, &me);
        let want = super::kernel::storage_type(super::tree::tree(st, snap));
        let ty = LogicalTy::Ty {
            r#type: super::tree::id(st, &want),
        };
        if !d.fixed_layout || !d.union || under.check(st, &[], &observe, &ty).is_err() {
            return Err(CoreError::new(
                Rule::LayoutReprCommon,
                "a fixed union's observation must give a byte list for a snapshot and a range",
            )
            .in_decl(&d.name));
        }
    }
    let valid = match d.tag {
        None => d.tag_values.is_empty(),
        Some(Ty::Int { width, size, .. }) => {
            matches!(width, 8 | 16 | 32 | 64)
                && (!size || width == k.usize())
                && !d.union
                && !d.phantom
                && !d.variants.is_empty()
                && d.tag_values.len() == d.variants.len()
                && d.tag_values
                    .iter()
                    .all(|&v| u128::from(v) < (1u128 << width))
                && d.tag_values
                    .iter()
                    .collect::<std::collections::HashSet<_>>()
                    .len()
                    == d.variants.len()
        }
        _ => false,
    };
    if !valid {
        return Err(CoreError::new(
            Rule::LayoutReprTag,
            "each variant needs a distinct bit pattern of the declared integer type",
        )
        .in_decl(&d.name));
    }
    if !d.phantom {
        return Ok(());
    }
    let bad = |detail: &str| Err(CoreError::new(Rule::TypesClassPhantom, detail).in_decl(&d.name));
    if d.union || d.variants.len() > 1 {
        return bad("an enum declared Phantom has more than one variant");
    }
    let under = k.scoped(d.type_params.clone());
    if !(d.variants.iter().flat_map(|v| &v.1)).all(|t| under.phantom(st, t)) {
        return bad("a payload of a type declared Phantom has a runtime representation");
    }
    Ok(())
}

const CLEANUP: &str = "a type declared Copy has cleanup";

/// A Copy type has no cleanup: no `Drop`, not `!Discard`
/// (`types.class.copy`).
fn struct_cleanup_ok(d: &super::StructDecl) -> Chk<()> {
    if d.copy && (!d.plain || d.linear) {
        return Err(CoreError::new(Rule::CheckCopy, CLEANUP).in_decl(&d.name));
    }
    Ok(())
}

fn enum_cleanup_ok(d: &super::EnumDecl) -> Chk<()> {
    if d.linear && d.plain {
        return Err(
            CoreError::new(Rule::CheckDropDef, "a linear enum cannot be plain").in_decl(&d.name),
        );
    }
    if d.copy && (!d.plain || d.linear) {
        return Err(CoreError::new(Rule::CheckCopy, CLEANUP).in_decl(&d.name));
    }
    Ok(())
}

/// The parts of a struct or an enum that its `drop` is checked against.
type Dropped<'p> = (
    &'p String,
    &'p Vec<super::TyParam>,
    &'p [(String, super::LogicalTy)],
    &'p Option<String>,
    bool,
    bool,
    &'p [String],
);

fn dropped_struct(d: &super::StructDecl) -> Dropped<'_> {
    (
        &d.name,
        &d.type_params,
        &d.indices,
        &d.drop,
        d.plain,
        d.derived_drop,
        &d.closed,
    )
}

fn dropped_enum(d: &super::EnumDecl) -> Dropped<'_> {
    (
        &d.name,
        &d.type_params,
        &[],
        &d.drop,
        d.plain,
        d.derived_drop,
        &d.closed,
    )
}

/// A `Drop` implementation's `drop` (`core.check.drop-def`): a function
/// written `fn drop(self: &mut T, ..)` for the type at its own parameters,
/// the logical ones among them, with the same bounds, of a type declared with cleanup unless the
/// implementation is derived. It borrows what it needs, and may ask `Drop` of a parameter marked `?Discard`
/// (`values.drop.param`, `Kernel.Program.check`).
fn drop_ok(
    st: &mut Store,
    p: &Program,
    functions: &Functions,
    (name, ps, indices, drop, plain, derived, closed): Dropped<'_>,
) -> Chk<()> {
    let Some(f) = drop else { return Ok(()) };
    let bad = |detail: &str| Err(CoreError::new(Rule::CheckDropDef, detail).in_decl(name));
    if plain != derived {
        return bad(
            "a type is declared with cleanup of its own where its Drop implementation is not derived",
        );
    }
    let Some(sig) = functions.ordinary_by_name(f).map(|r| r.sig) else {
        return bad("its drop is not a function of the program");
    };
    let this = Ty::Named {
        name: name.clone().into(),
        args: ps.iter().map(TyParam::arg).collect(),
        indices: indices.iter().map(|(x, _)| mk::var(st, x)).collect(),
        evidence: super::Evidence(ps.iter().flat_map(super::kernel::bound_evs).collect()),
    };
    let drops = super::kernel::drop_trait(p);
    let same = |(q, p): (&super::TyParam, &super::TyParam)| {
        let binder = |q: &super::TyParam| (q.r#const, q.maybe_linear, q.copy);
        q.name == p.name
            && binder(q) == binder(p)
            && (q.any_level == p.any_level || (derived && p.any_level))
            && q.bounds.starts_with(&p.bounds)
            && (q.bounds[p.bounds.len()..].iter())
                .all(|b| q.maybe_linear && drops.is_some_and(|t| t.name == b.r#trait))
    };
    if sig.type_params.len() != ps.len() || !sig.type_params.iter().zip(ps).all(same) {
        return bad(
            "its drop does not take the type's own type parameters, with the bounds the type declares",
        );
    }
    if sig.generic != indices {
        return bad("its drop does not take the type's own logical parameters");
    }
    // a drop is run without a call that would check what it marks
    if !sig.closed.iter().all(|x| closed.contains(x)) {
        return bad("its drop bounds a parameter Closed, which the type does not");
    }
    if !(sig.drop_def
        && sig.intrinsic.is_none()
        && !sig.erased
        && sig.params.first().is_some_and(|q| q.1 == (Mode::Mut, this))
        && sig.params.iter().skip(1).all(|q| q.1.0 != Mode::Val)
        && sig.needs.is_empty()
        && sig.gives.is_empty()
        && matches!(sig.ret, FnResult::Owned { .. }))
    {
        return bad(
            "its drop is not written `fn drop(self: &mut Self)`, with what it borrows after",
        );
    }
    Ok(())
}

/// A type parameter bounded `Copy` is not `?Discard` (`types.class.copy`).
fn params_ok(name: &str, params: &[super::TyParam]) -> Chk<()> {
    if params.iter().any(|q| q.copy && q.maybe_linear) {
        return Err(CoreError::new(
            Rule::CheckCopy,
            "a type parameter is both Copy and ?Discard",
        )
        .in_decl(name));
    }
    Ok(())
}

fn copy_decls_ok(st: &mut Store, p: &Program, functions: &Functions) -> Chk<()> {
    p.structs.iter().try_for_each(struct_cleanup_ok)?;
    p.enums.iter().try_for_each(enum_cleanup_ok)?;
    (p.structs.iter().map(dropped_struct))
        .chain(p.enums.iter().map(dropped_enum))
        .try_for_each(|d| drop_ok(st, p, functions, d))?;
    // A permission record's functions have no type parameters.
    (p.structs.iter().map(|d| (d.name.as_str(), &d.type_params)))
        .chain(p.enums.iter().map(|d| (d.name.as_str(), &d.type_params)))
        .chain((functions.admission_signatures()).map(|(n, s)| (n, &s.type_params)))
        .try_for_each(|(name, params)| params_ok(name, params))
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
    let logic = (library.extended(st, p, &Default::default())).map_err(unadmitted)?;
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
    check_program_bodies(st, p, None, library, 1, None, Some(&mut logic))?;
    let logic = logic.expect("a checked program is admitted");
    let judgements = logic.recorded();
    Ok((logic, judgements))
}
/// The same global admission and body obligations as check_program_over.
/// Only the final independent function judgments may run concurrently.
pub fn check_parallel(
    st: &mut Store,
    p: &Program,
    search: Option<&dyn Search>,
    library: Option<&super::kernel::LibraryKernel>,
    threads: usize,
) -> Chk<super::Fills> {
    let filling = search.map(twice);
    let (fills, _) = check_program_bodies(st, p, filling, library, threads, None, None)?;
    Ok(named(p, fills))
}

/// Positions returned by the same successful check as the body judgments.
/// An index carries no permission to reuse those judgments.
pub type FunctionPositions = std::sync::Arc<super::functions::Directory>;

pub fn check_indexed(
    st: &mut Store,
    p: &Program,
    library: Option<&super::kernel::LibraryKernel>,
    threads: usize,
) -> Chk<FunctionPositions> {
    check_program_bodies(st, p, None, library, threads, None, None).map(|(_, directory)| directory)
}

type Indexed = (Answers, FunctionPositions);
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
    check_and_fill_written(st, p, search, library, threads, None)
}

/// [`check_and_fill`] of a program whose functions are not in the order of
/// their source: `written` gives that order, and the error is the first in it.
pub fn check_and_fill_written(
    st: &mut Store,
    p: &mut Program,
    search: &dyn Search,
    library: Option<&super::kernel::LibraryKernel>,
    threads: usize,
    written: Option<Written<'_>>,
) -> Chk<()> {
    let filling = Some(Filling {
        search,
        passes: Passes::Two,
        written,
    });
    let (fills, _) = check_program_bodies(st, p, filling, library, threads, None, None)?;
    apply_fills(st, p, fills, threads);
    Ok(())
}

/// [`check_and_fill`] in as many passes as given, with where each function
/// is.
pub fn check_and_fill_indexed(
    st: &mut Store,
    p: &mut Program,
    search: &dyn Search,
    passes: Passes,
    library: Option<&super::kernel::LibraryKernel>,
    threads: usize,
) -> Chk<FunctionPositions> {
    let filling = Some(Filling {
        search,
        passes,
        written: None,
    });
    let (fills, directory) = check_program_bodies(st, p, filling, library, threads, None, None)?;
    apply_fills(st, p, fills, threads);
    Ok(directory)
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
    let filling = Some(twice(search));
    let (fills, _) = check_program_bodies(st, p, filling, None, threads, None, Some(&mut logic))?;
    apply_fills(st, p, fills, threads);
    Ok(logic.expect("a checked program is admitted"))
}

fn apply_fills(st: &mut Store, p: &mut Program, fills: Answers, threads: usize) {
    let snaps = p.snaps.clone();
    let mut ordinary = Vec::with_capacity(fills.len());
    for (slot, found) in fills {
        match slot.ordinary() {
            Some(i) => ordinary.push((i, found)),
            None => slot.edit(p, |body| found.apply(st, &snaps, body)),
        }
    }
    p.bodies.fill(st, &snaps, &ordinary, threads);
}

struct BodyIndex<'a> {
    functions: Functions<'a>,
    jobs: Vec<Body<'a>>,
}

/// A signature's types and entries name what it binds, and a call or an
/// implementation puts arguments in by name, so each name is bound once: a
/// member's apart from its trait's too (`Program.check`).
fn binds_once(outer: &[&str], sig: &FnSig) -> Chk<()> {
    let names: Vec<&str> = (outer.iter().copied())
        .chain(super::kernel::binders(sig))
        .collect();
    match (names.iter().enumerate()).find(|(i, x)| names[..*i].contains(x)) {
        Some((_, x)) => Err(CoreError::new(
            Rule::SyntaxFunctions,
            format!("the signature binds {x} twice"),
        )),
        None => Ok(()),
    }
}

fn members_bind_once(t: &super::TraitDecl) -> Chk<()> {
    let outer: Vec<&str> = (["Self"].into_iter())
        .chain(t.params.iter().map(|x| &**x))
        .chain(t.indices.iter().map(|(x, _)| x.as_str()))
        .collect();
    t.members.iter().try_for_each(|(m, sig)| {
        binds_once(&outer, sig).map_err(|e| e.in_decl(&format!("{}::{m}", t.name)))
    })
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
    // One entry for each named data type in D (core.ctx). Struct,
    // enum and union lookups use the same name. Include the checked
    // prefix so an extension cannot change what a library name means.
    let mut data = crate::intern::FxSet::default();
    data.reserve(p.structs.len() + p.enums.len());
    for name in p
        .structs
        .iter()
        .map(|d| &d.name)
        .chain(p.enums.iter().map(|d| &d.name))
    {
        if !data.insert(name) {
            return Err(
                CoreError::new(Rule::SyntaxDecls, "duplicate type declaration").in_decl(name),
            );
        }
    }
    let functions = Functions::new(p);
    if let Some(name) = &functions.duplicate {
        return Err(
            CoreError::new(Rule::SyntaxFunctions, "duplicate function signature").in_decl(name),
        );
    }
    if let Some(d) = p.statics.iter().find(|d| p.repeats_static(&d.name)) {
        let detail = "duplicate static declaration";
        return Err(CoreError::new(Rule::SyntaxDecls, detail).in_decl(&d.name));
    }
    let checked = base.map_or((0, 0, 0), |b| {
        (b.fns.len(), b.erased_fns.len(), b.traits.len())
    });
    let ordinary = (checked.0..p.fns.len()).map(|i| (&p.fns[i].0, &p.fns[i].1));
    let erased = p.erased_fns.iter().skip(checked.1);
    for (name, sig) in ordinary.chain(erased.map(|(name, (sig, _))| (name, sig))) {
        binds_once(&[], sig).map_err(|e| e.in_decl(name))?;
    }
    (p.traits.iter().skip(checked.2)).try_for_each(members_bind_once)?;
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
    })
}

/// Declaration work during one successful check. An unchanged
/// environment bypasses the primitive pass entirely.
#[derive(Default, Clone, Copy)]
pub struct AdmissionWork {
    pub sparse: bool,
    pub admission_reused: bool,
    pub definition_reuse: (usize, usize),
    /// The primitive operations whose bounds were proved.
    pub primitives: usize,
}

/// Last successful check of fully elaborated Core in a live store. A
/// session never imports verdicts from disk. Compare the declarations
/// visible after admission, including generated logic and equations.
#[derive(Default)]
pub struct Session {
    runtime: Option<RuntimeBase>,
    work: AdmissionWork,
    previous: Option<Snapshot>,
    changed: Option<Changes>,
    reused: usize,
    /// Set when the last check was one of the edited functions alone.
    placed: Option<Placement>,
}

/// Erasure inputs changed since the last successful check in this store.
/// A scalar initializer changes linked data even if no function mentions it.
/// Proof definitions can invalidate checks without changing any filled body.
#[derive(Default)]
pub struct Changes {
    /// The functions that stood at each position whose name or signature
    /// changed, none where the list has grown. A position past the end of
    /// the new list is one the list has lost. Consumers must validate the
    /// projections they use before retaining any runtime product.
    pub previous_signatures: Vec<(usize, Option<(String, FnSig)>)>,
    pub bodies: std::collections::HashSet<String>,
    /// The statics that stood at each position where another one does now,
    /// or one with another type or initializer, in order.
    pub previous_statics: Vec<(usize, Option<super::StaticDecl>)>,
    /// Declaration checks were retained after admission and comparison
    /// of the visible environment and the presence of ordinary definitions.
    pub declarations_reused: bool,
    /// All inputs to erased-call expansion match a successful check.
    pub erased_graph_reused: bool,
    /// What an edit of a type, a trait or an implementation leads to. The
    /// functions whose bodies do are among `bodies`.
    pub retyped: Option<Reached>,
}

/// Where a type, trait, implementation or logical declaration that is new,
/// gone or another one can be read.
pub struct Reached {
    /// Its name, and those of the declarations that name it, also through
    /// others. An implementation goes by one of the program's own types in
    /// its head, else by its trait.
    pub names: crate::intern::FxSet<String>,
    /// The positions that functions whose signatures do had before.
    pub signatures: Vec<usize>,
}

/// The rows of a table that are not those of the last successful check.
#[derive(Default)]
struct RowChanges {
    /// Positions whose row is new, gone, another one or changed, in order.
    positions: Vec<usize>,
    /// Whether some name has a row now and had none.
    named: bool,
}

impl RowChanges {
    fn statics(
        old: &super::LayeredVec<super::StaticDecl>,
        new: &super::LayeredVec<super::StaticDecl>,
    ) -> Self {
        let positions = exactly(|| new.changed_positions(old));
        let named = |rows: &super::LayeredVec<super::StaticDecl>, i, name: &str| {
            (rows.get(i)).is_some_and(|d| d.name == name)
        };
        let named = (positions.iter())
            .filter_map(|&i| Some((i, &new.get(i)?.name)))
            .any(|(i, name)| named(new, i, name) && !named(old, i, name));
        let mut changes = Self { positions, named };
        changes.add_holders(old, new);
        changes
    }

    /// Count a static that holds the address of a changed one as changed, its
    /// value being that of the other one, and so on through further statics.
    fn add_holders<'a>(
        &mut self,
        old: &'a super::LayeredVec<super::StaticDecl>,
        new: &'a super::LayeredVec<super::StaticDecl>,
    ) {
        if self.is_empty() {
            return;
        }
        let rows = |i: &usize| [old.get(*i), new.get(*i)].into_iter().flatten();
        let mut changed: std::collections::HashSet<&str> = self
            .positions
            .iter()
            .flat_map(rows)
            .map(|d| &*d.name)
            .collect();
        let mut holders: std::collections::HashMap<&str, Vec<usize>> = Default::default();
        for (i, d) in new.iter().enumerate() {
            for x in d.init.addresses() {
                holders.entry(x).or_default().push(i);
            }
        }
        let mut todo: Vec<&str> = changed.iter().copied().collect();
        while let Some(x) = todo.pop() {
            for i in holders.remove(x).unwrap_or_default() {
                self.positions.push(i);
                if changed.insert(&new[i].name) {
                    todo.push(&new[i].name);
                }
            }
        }
        self.positions.sort_unstable();
        self.positions.dedup();
    }

    /// One that moved counts as changed at both places, so the caller keeps
    /// results by leaving each where it was.
    fn signatures(old: &super::Signatures, new: &super::Signatures) -> Self {
        let positions = new.changed_positions(old);
        let named = positions
            .iter()
            .any(|&i| i >= old.len() || i < new.len() && old.name(i) != new.name(i));
        Self { positions, named }
    }

    fn is_empty(&self) -> bool {
        self.positions.is_empty()
    }

    fn affects(&self, reads: &Lookups) -> bool {
        (self.named && reads.missed)
            || (reads.found.iter()).any(|i| self.positions.binary_search(i).is_ok())
    }

    /// The rows that stood where one changed.
    fn previous<T: Clone>(&self, old: impl Fn(usize) -> Option<T>) -> Vec<(usize, Option<T>)> {
        self.positions.iter().map(|&i| (i, old(i))).collect()
    }
}

struct EnvironmentChanges {
    signatures: RowChanges,
    statics: RowChanges,
    definitions: bool,
    /// The opaque definitions with another body, where no other changed.
    edited: Vec<String>,
}

impl EnvironmentChanges {
    fn unchanged(&self) -> bool {
        self.signatures.is_empty() && self.statics.is_empty() && !self.definitions
    }

    fn affects(&self, job: &Body<'_>, reads: &Readers) -> bool {
        if self.definitions || (self.unchanged() && self.edited.is_empty()) {
            return self.definitions;
        }
        let changed = |i: &usize| self.signatures.positions.binary_search(i).is_ok();
        job.signature.as_ref().is_some_and(changed)
            || reads.get(job.name).is_some_and(|r| {
                self.signatures.affects(&r.signatures)
                    || self.statics.affects(&r.statics)
                    || self.edited.iter().any(|name| r.ran.contains(name))
            })
    }
}

struct Snapshot {
    lineage: Vec<proverb_store::terms::Layer>,
    environment: Program,
    admission: crate::proof_kernel::CheckedLogicEnv,
    // Body presence matters to primitive signatures and logical results
    // even when all declaration rows are identical.
    defined: std::sync::Arc<super::functions::Directory>,
    reads: Readers,
    bodies: crate::intern::FxMap<String, super::SharedBody>,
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
    passes: Passes,
    library: Option<&'lib super::kernel::LibraryKernel>,
    elaborated: Option<CheckedLogicEnv>,
}

impl<'lib, S: Search> FillingSession<'lib, S> {
    pub fn new(search: S, library: Option<&'lib super::kernel::LibraryKernel>) -> Self {
        Self {
            session: Session::default(),
            search,
            passes: Passes::Two,
            library,
            elaborated: None,
        }
    }

    /// Find now which rows of the last program name which. The first edit
    /// that needs it would do it otherwise.
    pub fn prepare(&mut self, st: &mut Store) {
        if let Some(library) = self.library {
            self.session.prepare(st, library);
        }
    }

    /// The logic that elaborating the next revision left
    /// ([`super::kernel::Admission::logic`]). What it has checked is not
    /// checked again, if the program declares the same.
    pub fn start_from(&mut self, logic: Option<CheckedLogicEnv>) {
        self.elaborated = logic;
    }

    /// Check each body in as many passes, instead of two.
    pub fn with_passes(self, passes: Passes) -> Self {
        Self { passes, ..self }
    }

    /// Supply the unfilled revision each time. On success, write both
    /// retained and fresh solutions into this revision's own body slots.
    pub fn check_and_fill(
        &mut self,
        st: &mut Store,
        p: &mut Program,
        threads: usize,
    ) -> Chk<usize> {
        self.check_and_fill_indexed(st, p, threads)
            .map(|(count, _)| count)
    }

    pub fn check_and_fill_indexed(
        &mut self,
        st: &mut Store,
        p: &mut Program,
        threads: usize,
    ) -> Chk<(usize, FunctionPositions)> {
        self.check_and_fill_written(st, p, threads, None)
    }

    /// [`Self::check_and_fill_indexed`] of a program whose functions are not
    /// in the order of their source: `written` gives that order.
    pub fn check_and_fill_written(
        &mut self,
        st: &mut Store,
        p: &mut Program,
        threads: usize,
        written: Option<Written<'_>>,
    ) -> Chk<(usize, FunctionPositions)> {
        let mut logic = self.elaborated.take();
        let filling = Filling {
            search: &self.search,
            passes: self.passes,
            written,
        };
        let (fills, directory) = check_program_bodies(
            st,
            p,
            Some(filling),
            self.library,
            threads,
            Some(&mut self.session),
            logic.is_some().then_some(&mut logic),
        )?;
        let session = &mut self.session;
        // The other bodies are those of the last revision, filled in.
        if let Some(placed) = session.placed.take() {
            let filled = session.runtime.as_ref().and_then(|b| b.filled.clone());
            let (mut bodies, erased) = filled.expect("the last revision was filled");
            placed.apply(&mut bodies, &p.bodies);
            p.bodies = bodies;
            p.erased_fns = erased;
        }
        apply_fills(st, p, fills, threads);
        if let Some(base) = &mut session.runtime {
            base.filled = Some((p.bodies.clone(), p.erased_fns.clone()));
        }
        Ok((session.reused, directory))
    }

    pub fn admission_work(&self) -> AdmissionWork {
        self.session.work
    }

    pub fn sparse(&self) -> bool {
        self.session.work.sparse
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
    pub fn admission_work(&self) -> AdmissionWork {
        self.work
    }

    /// Retained and freshly checked definitions outside the pinned library.
    pub fn definition_reuse(&self) -> (usize, usize) {
        self.work.definition_reuse
    }

    /// Whether the last successful check reused the exact admitted logic.
    /// This survives a change of runtime interface that invalidates bodies.
    pub fn admission_reused(&self) -> bool {
        self.work.admission_reused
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
    pub fn check(&mut self, st: &mut Store, p: &Program, threads: usize) -> Chk<usize> {
        self.check_indexed(st, p, threads).map(|(count, _)| count)
    }

    pub fn check_indexed(
        &mut self,
        st: &mut Store,
        p: &Program,
        threads: usize,
    ) -> Chk<(usize, FunctionPositions)> {
        let (_, directory) = check_program_bodies(st, p, None, None, threads, Some(self), None)?;
        Ok((self.reused, directory))
    }
}

impl Snapshot {
    /// Whether the program had this body, under the same name.
    fn has_body(&self, body: &super::functions::Body) -> bool {
        let old = self.bodies.get(body.name);
        old.is_some_and(|old| exactly(|| body.body == *old))
    }

    fn capture(
        st: &Store,
        p: &Program,
        prefix: usize,
        defined: std::sync::Arc<super::functions::Directory>,
        admission: crate::proof_kernel::CheckedLogicEnv,
    ) -> Self {
        // Each body lives in the name index, each logical definition in
        // the admitted environment. Keep only the frozen layer's identity
        // to skip comparisons of a shared prefix.
        let environment = Program {
            pointer_width: p.pointer_width,
            scalar_align: p.scalar_align,
            big_endian: p.big_endian,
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
            open: p.open.clone(),
            scope_trait: p.scope_trait.clone(),
            scope_trait_mut: p.scope_trait_mut.clone(),
            during_trait: p.during_trait.clone(),
            during_trait_mut: p.during_trait_mut.clone(),
            one_thread: p.one_thread.clone(),
        };
        let bodies = p.bodies.shared_after(prefix);
        let bodies = bodies.map(|body| (body.name().to_owned(), body)).collect();
        Self {
            lineage: st.lineage(),
            environment,
            admission,
            defined,
            reads: Readers::default(),
            bodies,
            solutions: Default::default(),
        }
    }

    /// Common prerequisites for both admission and body reuse. The
    /// library prefix is separately verified and fixed by FillingSession.
    fn same_base(&self, st: &Store, p: &Program) -> bool {
        self.same_store(st)
            && self.environment.inductives == p.inductives
            && self.environment.reserved == p.reserved
    }

    /// Store layers only grow. Equal numeric IDs in sibling layers cannot
    /// stand for one another.
    fn same_store(&self, st: &Store) -> bool {
        st.lineage()
            .iter()
            .map(|l| l.serial)
            .take(self.lineage.len())
            .eq(self.lineage.iter().map(|l| l.serial))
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
        let same = exactly(|| {
            same_environment!(
                pointer_width,
                scalar_align,
                big_endian,
                snaps,
                structs,
                enums,
                traits,
                impls,
                erased_fns,
                bound,
                scope_trait,
                scope_trait_mut,
                during_trait,
                during_trait_mut,
                open,
                one_thread,
            )
        });
        if !same {
            return None;
        }
        // Ordinary signatures and statics are compared by position. Every
        // other callable table is compared above.
        // Logical equations affect admission, conversion and search. The
        // eraser sees only structural types, indices and the filled program.
        Some(EnvironmentChanges {
            signatures: RowChanges::signatures(&self.environment.fns, &p.fns),
            statics: RowChanges::statics(&self.environment.statics, &p.statics),
            definitions: !logic.same_interface,
            edited: logic.edited.clone(),
        })
    }
}

/// A plain value of the C ABI (`foreign.value`). Validate the complete type,
/// including fields that erasure removes. A pointer is an address and no
/// right, so foreign code may pass one to anything. The memo also rejects a by-value cycle without revisiting a subtree.
pub(super) fn foreign_value(
    p: &Program,
    t: &Ty,
    known: &mut std::collections::HashMap<String, bool>,
) -> bool {
    match t {
        Ty::Int { width, .. } => matches!(width, 8 | 16 | 32 | 64),
        Ty::Float { width } => matches!(width, 32 | 64),
        Ty::Bool | Ty::Char | Ty::Ptr { .. } | Ty::ExternFn { .. } => true,
        Ty::Named {
            name,
            args,
            indices,
            ..
        } if args.is_empty() && indices.is_empty() => {
            if let Some(ok) = known.get(name.as_str()) {
                return *ok;
            }
            known.insert(name.to_string(), false);
            // an `extern enum` (`foreign.value.enum`)
            let tagged = |e: &&EnumDecl| e.tag.is_some();
            let ok = declared(&p.enums, name).filter(tagged).is_some_and(|e| {
                e.copy
                    && e.variants
                        .iter()
                        .all(|(_, ts)| ts.iter().all(|t| foreign_value(p, t, known)))
            }) || declared(&p.structs, name).is_some_and(|s| {
                s.c_abi
                    && s.type_params.is_empty()
                    && s.indices.is_empty()
                    && s.copy
                    && s.plain
                    && !s.linear
                    && (s.drop.is_none() || s.derived_drop)
                    && !s.fields.is_empty()
                    && s.fields.iter().all(|(_, t)| foreign_value(p, t, known))
            });
            known.insert(name.to_string(), ok);
            ok
        }
        _ => false,
    }
}

/// A right that foreign code may lend (`foreign.roots`): a `Phantom` struct
/// sealed by its module, as the roots and a thread's `Current` are. Its fields
/// hold only `()` and `Phantom` structs of the same kind. Its indices are not
/// looked at, so for which rights a function may list Core relies on the type
/// checker.
fn foreign_right(p: &Program, t: &Ty) -> bool {
    matches!(t, Ty::Named { name, args, .. }
    if args.is_empty()
        && declared(&p.structs, name).is_some_and(|s| {
            s.sealed.is_some() && empty_right(p, s)
        }))
}

fn empty_right(p: &Program, s: &super::StructDecl) -> bool {
    s.phantom
        && s.type_params.is_empty()
        && s.fields.iter().all(|(_, t)| match t {
            Ty::Tuple { elems, .. } => elems.is_empty(),
            Ty::Named { name, args, .. } => {
                args.is_empty() && declared(&p.structs, name).is_some_and(|s| empty_right(p, s))
            }
            _ => false,
        })
}

/// A logical parameter of a defined extern function, which no foreign caller
/// writes: its type has a value whatever the program says, since it has a
/// constructor that takes numbers alone, as `ThreadId` does.
fn foreign_name(p: &Program, st: &mut Store, t: &LogicalTy) -> bool {
    let LogicalTy::Ty { r#type } = t else {
        return false;
    };
    let Some(name) = super::terms::mk::as_const(st, *r#type) else {
        return false;
    };
    let numbers = |mut t: &crate::proof_kernel::Term| {
        use crate::proof_kernel::Term;
        while let Term::Pi { domain, body } = t {
            if !matches!(&**domain, Term::Constant { name, .. } if name == "Nat") {
                return false;
            }
            t = body;
        }
        matches!(t, Term::Constant { name: own, .. } if own == name)
    };
    declared(&p.inductives, name)
        .is_some_and(|i| i.params == 0 && i.ctors.iter().any(|c| numbers(&c.r#type)))
}

/// An object of which foreign code gets the address and no more
/// (`foreign.object`, `foreign.callback.type`): what a type parameter stands
/// for, a tuple, an array, or a declared struct or enum that is not `Phantom`
/// and has no logical parameters. The type checker asks more where the header
/// names the type.
fn foreign_object(p: &Program, t: &Ty) -> bool {
    match t {
        Ty::Param { .. } | Ty::Tuple { .. } | Ty::Array { .. } => true,
        Ty::Named { name, indices, .. } => match declared(&p.structs, name) {
            Some(s) => s.foreign || indices.is_empty() && !s.phantom,
            None => {
                indices.is_empty()
                    && declared(&p.enums, name).is_some_and(|e| !e.union && !e.phantom)
            }
        },
        _ => false,
    }
}

/// What crosses by value as the one pointer it holds (`foreign.own.cross`): the
/// right to an object that foreign code made, or to a plain value of C, and a
/// box of an object of Proverb or of a plain value.
fn foreign_owner(p: &Program, t: &Ty, known: &mut std::collections::HashMap<String, bool>) -> bool {
    let Ty::Named {
        name,
        args,
        indices,
        ..
    } = t
    else {
        return false;
    };
    let row = |name: &str| declared(&p.structs, name);
    let ([object, rest @ ..], Some(owner)) = (&args[..], row(name)) else {
        return false;
    };
    if !indices.is_empty() {
        return false;
    }
    let phantom = |name: &str| row(name).is_some_and(|s| s.phantom);
    if owner.owns_object(phantom) {
        return foreign_value(p, object, known)
            || foreign_object(p, object)
                && !matches!(object, Ty::Named { name, .. }
                    if row(name).is_some_and(|s| s.foreign));
    }
    let Ty::Named { name: target, .. } = object else {
        return false;
    };
    rest.is_empty()
        && owner.owns_foreign()
        && (row(target).is_some_and(|s| s.foreign) || foreign_value(p, object, known))
}

/// What crosses by value as one pointer, which may be null for an enum such as
/// `Option`: one variant holds nothing, and the other an address or an owner
/// (`foreign.value`, `foreign.own.cross`).
fn foreign_pointer(
    k: &Kernel<'_>,
    st: &mut Store,
    t: &Ty,
    known: &mut std::collections::HashMap<String, bool>,
) -> bool {
    if foreign_owner(k.program, t, known) {
        return true;
    }
    let Ty::Named { name, indices, .. } = t else {
        return false;
    };
    // one with a tag of its own stores it always (`layout.repr.tag`)
    let nullable = |e: &EnumDecl| e.tag.is_none();
    if !indices.is_empty() || !declared(&k.program.enums, name).is_some_and(nullable) {
        return false;
    }
    match k.variants(st, t).as_deref() {
        Some([(_, a), (_, b)]) => match (&a[..], &b[..]) {
            ([], [held]) | ([held], []) => {
                matches!(held, Ty::Ptr { .. } | Ty::ExternFn { .. })
                    || foreign_owner(k.program, held, known)
            }
            _ => false,
        },
        _ => false,
    }
}

/// What foreign code gets as a struct of a tag and a union (`foreign.result`):
/// an enum such as `Option` or `Result`. Every type argument is `()`, a plain
/// value, one pointer, or such an enum again.
fn foreign_tagged(
    k: &Kernel<'_>,
    st: &mut Store,
    t: &Ty,
    known: &mut std::collections::HashMap<String, bool>,
) -> bool {
    let Ty::Named {
        name,
        args,
        indices,
        ..
    } = t
    else {
        return false;
    };
    indices.is_empty()
        && declared(&k.program.enums, name).is_some_and(EnumDecl::is_tagged)
        && args.iter().all(|t| {
            matches!(t, Ty::Tuple { elems, .. } if elems.is_empty())
                || foreign_value(k.program, t, known)
                || foreign_pointer(k, st, t, known)
                || foreign_tagged(k, st, t, known)
        })
}

/// What a borrow that crosses may cover, in either direction
/// (`foreign.borrow`, `foreign.borrow.result`).
fn foreign_loan(
    p: &Program,
    exclusive: bool,
    t: &Ty,
    known: &mut std::collections::HashMap<String, bool>,
) -> bool {
    match t {
        Ty::Slice { elem } => foreign_value(p, elem, known),
        Ty::Str => !exclusive,
        _ => foreign_value(p, t, known) || foreign_object(p, t),
    }
}

/// `core.check.foreign`: foreign code gives plain values and borrows. The
/// function has each right at most once, lent with `&` or its own. It gets a plain value, or a
/// borrow of one place.
fn check_foreign(k: &Kernel<'_>, st: &mut Store, sig: &FnSig) -> Chk<()> {
    need!(
        (sig.generic.iter()).all(|(_, t)| foreign_name(k.program, st, t))
            && !sig.type_params.iter().any(|q| q.r#const),
        Rule::CheckForeign,
        "the logical parameters of a defined extern function name threads, and it has no const ones"
    );
    need!(
        sig.needs.is_empty(),
        Rule::CheckForeign,
        "defined extern functions cannot have a nonempty needs block"
    );
    let mut known = std::collections::HashMap::new();
    let mut rights: Vec<&Ty> = vec![];
    for (_, (m, t)) in &sig.params {
        if foreign_right(k.program, t) {
            need!(
                !rights.contains(&t),
                Rule::CheckForeign,
                "an extern function lists a right twice"
            );
            // a right that names something, as a thread's `Current` does,
            // could be kept past the call unless it is lent with `&`
            need!(
                matches!(m, Mode::Shr)
                    || !matches!(t, Ty::Named { indices, .. } if !indices.is_empty()),
                Rule::CheckForeign,
                "an extern parameter has no form that crosses to C"
            );
            rights.push(t);
            continue;
        }
        need!(
            match m {
                Mode::Val => {
                    foreign_value(k.program, t, &mut known) || foreign_pointer(k, st, t, &mut known)
                }
                Mode::Shr => foreign_loan(k.program, false, t, &mut known),
                Mode::Mut => foreign_loan(k.program, true, t, &mut known),
            },
            Rule::CheckForeign,
            "an extern parameter has no form that crosses to C"
        );
    }
    let (ty, borrowed) = match &sig.ret {
        FnResult::Owned { ty } => {
            need!(
                matches!(ty,Ty::Tuple {elems, .. } if elems.is_empty())
                    || foreign_value(k.program, ty, &mut known)
                    || foreign_pointer(k, st, ty, &mut known)
                    || foreign_tagged(k, st, ty, &mut known),
                Rule::CheckForeign,
                "an extern result is not a plain value"
            );
            (ty, false)
        }
        FnResult::Places { components } => {
            let [(exclusive, ty)] = &components[..] else {
                fail!(Rule::CheckForeign, "an extern function returns one place")
            };
            need!(
                foreign_loan(k.program, *exclusive, ty, &mut known),
                Rule::CheckForeign,
                "an extern result borrows what has no form that crosses to C"
            );
            (ty, true)
        }
    };
    if !sig.gives.is_empty() {
        let mut logic = sig.generic.clone();
        logic.extend((sig.params.iter()).map(|(x, (_, t))| (x.clone(), k.snap(st, t))));
        // what is lent with `&mut` has a value at the return, which `gives`
        // may name
        for (x, (m, t)) in &sig.params {
            if *m == Mode::Mut {
                logic.push((final_name(x), k.snap(st, t)));
            }
        }
        logic.push((sig.result.clone(), k.snap(st, ty)));
        // the value of a borrowed result when its loan ends
        if borrowed {
            logic.push((final_name(&sig.result), k.snap(st, ty)));
        }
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

/// An error of statement `n` of a chain, located in the chain.
fn in_rest(e: CoreError, n: u32) -> CoreError {
    let mut e = e.here();
    e.path[0] += n;
    e
}

/// A dependent type argument in a signature can refer to the preceding
/// parameters. In particular its proof fields are checked in that scope.
/// `indices` are the logical parameters of the trait that a member is in.
fn signature_levels(
    k: &Kernel<'_>,
    st: &mut Store,
    name: &str,
    params: &[TyParam],
    indices: &[(String, LogicalTy)],
    sig: &FnSig,
) -> Chk<()> {
    let mut l = [indices, &sig.generic].concat();
    k.declaration_levels(st, name, params, &l, [])?;
    let under = k.scoped(params.to_vec());
    for (i, t) in sig.signature_types().enumerate() {
        if i == sig.params.len() {
            l.extend(sig.needs.iter().map(|q| (q.name.clone(), q.ty.clone())));
            l.extend(sig.gives.iter().take(sig.results).cloned());
        }
        (under.written_type(st, t, &l)).map_err(|e| e.in_decl(name))?;
        if let Some((x, _)) = sig.params.get(i) {
            l.push((x.clone(), under.snap(st, t)));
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
                k.sort_of(st, ctx, &image).is_some_and(|u| u != 0),
                Rule::TypesTupleDependent,
                "the dependent tuple's snapshot is ill-typed at its listed proof positions"
            );
        }
    }
    Ok(())
}

/// The types that a struct names, each field's under the ones before it.
fn struct_levels(k: &Kernel<'_>, st: &mut Store, d: &super::StructDecl) -> Chk<()> {
    k.declaration_levels(st, &d.name, &d.type_params, &d.indices, [])?;
    let under = k.scoped(d.type_params.clone());
    let mut l = d.indices.clone();
    for (x, t) in &d.fields {
        (under.written_type(st, t, &l)).map_err(|e| e.in_decl(&d.name))?;
        l.push((x.clone(), under.snap(st, t)));
    }
    Ok(())
}

/// The types that an enum names.
fn enum_levels(k: &Kernel<'_>, st: &mut Store, d: &super::EnumDecl) -> Chk<()> {
    let fields = d.variants.iter().flat_map(|v| &v.1);
    k.declaration_levels(st, &d.name, &d.type_params, &[], fields)
}

/// The type of a static.
fn static_levels(k: &Kernel<'_>, st: &mut Store, d: &super::StaticDecl) -> Chk<()> {
    k.declaration_levels(st, &d.name, &[], &[], [&d.ty])
}

/// Checks decided by the declaration environment, initializers and
/// body-presence bits. Ordinary body contents must never be consulted
/// here: their judgments and the erased call graph have separate inputs.
///
/// `library` is the checked library the program extends, whose functions
/// come first. The laws its primitives rest on were proved when it was
/// built and are not proved again here: a stored library may hide the
/// definitions those proofs read.
fn declaration_checks(
    k: &Kernel<'_>,
    st: &mut Store,
    library: Option<&super::kernel::LibraryKernel>,
) -> Chk<usize> {
    let p = k.program;
    // termination by form (RFC 0044) and finite types (RFC 0045)
    match library {
        Some(lib) => lib.founded_ok(st, p)?,
        None => super::founded::founded_ok(st, p)?,
    }
    super::founded::finite_ok(p)?;
    {
        // The library's declarations were checked when it was stored, and a
        // level judgment reads nothing that a program adds to it.
        let (structs, enums, statics, erased) = library.map_or((0, 0, 0, 0), |l| l.types());
        let functions = library.map_or(0, |l| l.functions());
        for d in p.structs.iter().skip(structs) {
            struct_levels(k, st, d)?;
        }
        for d in p.enums.iter().skip(enums) {
            enum_levels(k, st, d)?;
        }
        for d in p.statics.iter().skip(statics) {
            static_levels(k, st, d)?;
        }
        let ordinary = k.functions().admission().filter(|&(i, _)| i >= functions);
        for (name, sig) in ordinary.map(|(_, (name, sig, _))| (name, sig)) {
            signature_levels(k, st, name, &sig.type_params, &[], sig)?;
        }
        for (name, sig, _) in k.functions().erased().skip(erased) {
            signature_levels(k, st, name, &sig.type_params, &[], sig)?;
        }
    }
    bound_ok(p)?;
    copy_decls_ok(st, p, k.functions())?;
    p.structs
        .iter()
        .try_for_each(|d| struct_phantom_ok(k, st, d))?;
    merged_ok(p)?;
    p.structs.iter().try_for_each(struct_order_ok)?;
    p.structs.iter().try_for_each(struct_cell_ok)?;
    p.structs
        .iter()
        .try_for_each(|d| proof_indices_ok(k, st, d))?;
    p.enums
        .iter()
        .try_for_each(|d| enum_representation_ok(k, st, d))?;
    let mut proved = 0;
    for (index, row) in k.functions().admission() {
        let stands = library.is_some_and(|lib| index < lib.functions());
        proved += usize::from(primitive_ok(k, st, row, stands)?);
    }
    p.structs.iter().try_for_each(|d| own_model_ok(k, st, d))?;
    p.structs.iter().try_for_each(|d| conditions_ok(k, st, d))?;
    for (name, sig) in k.functions().admission_signatures() {
        check_tuple_signature(k, st, sig).map_err(|e| e.in_decl(name))?;
    }
    for (name, (sig, body)) in &p.erased_fns {
        asm::instruction_sig(sig, body.is_some()).map_err(|e| e.in_decl(name))?;
        asm::forms_sig(k, st, sig).map_err(|e| e.in_decl(name))?;
    }
    p.traits.iter().try_for_each(|t| asm_trait_ok(k, st, t))?;
    // `core.check.logical-results`: the logical results are among the gives
    for (_, row) in k.functions().admission() {
        results_ok(k, st, row)?;
    }
    addresses_end(p, 0..p.statics.len())?;
    p.statics.iter().try_for_each(|d| static_ok(k, st, d))?;
    Ok(proved)
}

/// `types.logical.model.replace`: a struct's own model is its definition read
/// at its type parameters' logical variables, those of their bounds it names
/// and a snapshot, of the model type, which names no model function.
fn own_model_ok(k: &Kernel<'_>, st: &mut Store, d: &super::StructDecl) -> Chk<()> {
    let Some(o) = &d.own else { return Ok(()) };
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
    let me = own_type(st, d);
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
        xs.extend(super::kernel::ExactAs::ALL.map(|x| mk::var(st, &x.name(&a.name))));
    }
    xs.extend(o.bounds.iter().map(|x| mk::var(st, x)));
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
    Ok(())
}

/// What the declaration of a struct owes on its own, in the order of
/// [`declaration_checks`].
fn struct_ok(k: &Kernel<'_>, st: &mut Store, d: &super::StructDecl) -> Chk<()> {
    struct_levels(k, st, d)?;
    struct_cleanup_ok(d)?;
    drop_ok(st, k.program(), k.functions(), dropped_struct(d))?;
    params_ok(&d.name, &d.type_params)?;
    struct_phantom_ok(k, st, d)?;
    // that there is one `Merged` is asked of the whole program
    if d.merged || has_side(d) {
        merged_ok(k.program())?;
    }
    struct_order_ok(d)?;
    struct_cell_ok(d)?;
    proof_indices_ok(k, st, d)?;
    own_model_ok(k, st, d)?;
    conditions_ok(k, st, d)
}

/// The same for an enum.
fn enum_ok(k: &Kernel<'_>, st: &mut Store, d: &super::EnumDecl) -> Chk<()> {
    enum_levels(k, st, d)?;
    enum_cleanup_ok(d)?;
    drop_ok(st, k.program(), k.functions(), dropped_enum(d))?;
    params_ok(&d.name, &d.type_params)?;
    enum_representation_ok(k, st, d)
}

/// A function's name, its signature and whether it has a body.
type Declared<'a> = (&'a str, &'a FnSig, bool);

/// `core.check.prim`: a primitive operation has no body, its own signature
/// and bounds that are proved. For one of the checked library the last two
/// `stand`. Return whether bounds were proved.
fn primitive_ok(
    k: &Kernel<'_>,
    st: &mut Store,
    (name, sig, defined): Declared<'_>,
    stand: bool,
) -> Chk<bool> {
    let Some(i) = sig.intrinsic else {
        return Ok(false);
    };
    let fail = |detail: &str| Err(CoreError::new(Rule::CheckPrim, detail).in_decl(name));
    if defined {
        return fail("a primitive operation has a body");
    }
    if stand {
        return Ok(false);
    }
    let under = k.scoped(sig.type_params.clone());
    let static_mut = (sig.params.first()).and_then(|q| under.static_mut_of(st, &q.1.1));
    if !intrinsic_ok(
        i,
        sig,
        &mut |t| under.phantom(st, t),
        static_mut.as_ref(),
        &|t| under.cell_of(t),
    ) {
        return fail("the signature is not the primitive operation's");
    }
    shared_place_ok(k, st, name, sig)?;
    if i.proved() {
        prim_bound_ok(k, st, i, sig).map_err(|e| e.in_decl(name))?;
    }
    Ok(i.proved())
}

/// `static.shared`: the function that gives the place of a shared static names
/// one, and has its type (`Kernel.sharedPlaceOk`).
fn shared_place_ok(k: &Kernel<'_>, st: &mut Store, name: &str, sig: &FnSig) -> Chk<()> {
    let Some(super::Intrinsic::Mem {
        op: super::MemOp::SharedStatic { x },
    }) = sig.intrinsic
    else {
        return Ok(());
    };
    let of = (k.program().static_position(&x)).map(|i| &k.program().statics[i]);
    if let (Some(d), FnResult::Places { components }) = (of.filter(|d| d.shared), &sig.ret)
        && let [(_, t)] = components.as_slice()
        && k.norm_ty(st, &d.ty) == k.norm_ty(st, t)
    {
        return Ok(());
    }
    let detail = "the signature is not the primitive operation's";
    Err(CoreError::new(Rule::CheckPrim, detail).in_decl(name))
}

/// What a function takes and gives when C calls it, and that its logical
/// results are among what it gives (`core.check.logical-results`).
fn results_ok(k: &Kernel<'_>, st: &mut Store, (name, sig, defined): Declared<'_>) -> Chk<()> {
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
    Ok(())
}

/// No member of a trait is an instruction, and the operand forms of each are
/// well formed (`asm.instr`, `core.asm.form`).
fn asm_trait_ok(k: &Kernel<'_>, st: &mut Store, t: &super::TraitDecl) -> Chk<()> {
    for (_, sig) in &t.members {
        asm::forms_sig(k, st, sig).map_err(|e| e.in_decl(&t.name))?;
    }
    if t.members.iter().any(|(_, sig)| sig.instruction.is_some()) {
        let detail = "a member of a trait is an instruction";
        return Err(CoreError::new(Rule::AsmInstr, detail).in_decl(&t.name));
    }
    Ok(())
}

/// `core.check.static`: the addresses that these statics hold lead to
/// statics, and none leads back to one on the way. The error names the first
/// static of `from` that this does not hold for.
fn addresses_end(p: &Program, from: impl IntoIterator<Item = usize>) -> Chk<()> {
    enum Visit {
        Enter(usize),
        Leave(usize),
    }
    // whether all that a static leads to has been followed
    let mut followed = std::collections::HashMap::new();
    for first in from {
        let Some(d) = p.statics.get(first) else {
            continue;
        };
        let refuse = || {
            let why = "an address in it leads to no static, or back to one on the way";
            Err(CoreError::new(Rule::CheckStatic, why).in_decl(&d.name))
        };
        let mut todo = vec![Visit::Enter(first)];
        while let Some(visit) = todo.pop() {
            let i = match visit {
                Visit::Enter(i) => i,
                Visit::Leave(i) => {
                    followed.insert(i, true);
                    continue;
                }
            };
            match followed.get(&i) {
                Some(true) => continue,
                Some(false) => return refuse(),
                None => followed.insert(i, false),
            };
            todo.push(Visit::Leave(i));
            for x in p.statics[i].init.addresses() {
                match p.static_position(x) {
                    Some(j) => todo.push(Visit::Enter(j)),
                    None => return refuse(),
                }
            }
        }
    }
    Ok(())
}

fn static_ok(k: &Kernel<'_>, st: &mut Store, d: &super::StaticDecl) -> Chk<()> {
    need!(
        k.type_level_ok(st, &[], &d.ty, false),
        Rule::LevelCheck,
        "a static must have ordinary type"
    );
    let mut ty = k.norm_ty(st, &d.ty);
    let place = ty.clone();
    if d.mutable {
        let fail = |detail| Err(CoreError::new(Rule::CheckStaticMut, detail).in_decl(&d.name));
        let Some(stored) = k.static_mut_of(st, &ty) else {
            return fail("its place is not a `StaticMut`");
        };
        // a copy would be another static with the same value
        if k.copy(st, &ty) {
            return fail("its place can be copied");
        }
        if d.shared {
            let detail = "it is both shared and mutable";
            return Err(CoreError::new(Rule::CheckStatic, detail).in_decl(&d.name));
        }
        ty = k.norm_ty(st, &stored);
    }
    let refuse = |detail| CoreError::new(Rule::CheckStatic, detail).in_decl(&d.name);
    // every thread may use its place at once (`static.shared.class`)
    if d.shared && !k.holds_cell(st, &ty) {
        return Err(refuse("it is shared, and its type holds no cell"));
    }
    if d.shared && !k.send(st, &ty) {
        return Err(refuse("it is shared, and its type must stay on one thread"));
    }
    if !k.discard(st, 64, &ty) {
        return Err(refuse("its value would never be consumed"));
    }
    k.datum(st, &ty, &d.init, d.shared).map_err(refuse)?;
    if !k.static_aligned(st, &place) {
        let most = proverb_target::STATIC_ALIGN;
        let detail = format!("its type is aligned to more than {most}");
        return Err(CoreError::new(Rule::StaticAlign, detail).in_decl(&d.name));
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

type ErasedFns = super::LayeredVec<(String, (FnSig, Option<Stmt>))>;

/// Input retained by Core after a successful ordinary check. The frontend
/// cannot certify a change set. Only shared immutable pages can skip
/// comparison. Never carry provisional edits across a failed check.
struct RuntimeBase {
    /// The program as it was given.
    program: Program,
    /// Its definitions, with a constant for each trait value type.
    definitions: crate::proof_kernel::Definitions,
    /// The bodies that were left to the search, filled in, when it ran.
    filled: Option<(super::Bodies, ErasedFns)>,
    directory: std::sync::Arc<super::functions::Directory>,
    client_jobs: usize,
    named: std::sync::OnceLock<NamedFunctions>,
    /// Which rows name which, from the first edit of a type on.
    naming: Option<Naming>,
}

impl RuntimeBase {
    fn revision(&self) -> Revision<'_> {
        Revision {
            program: &self.program,
            definitions: &self.definitions,
        }
    }

    /// The definitions of `p`, with the constants that were made for trait
    /// value types.
    fn definitions(&self, p: &Program) -> crate::proof_kernel::Definitions {
        let given = &self.program.definitions;
        if *given == p.definitions {
            return self.definitions.clone();
        }
        let mut all = p.definitions.clone();
        all.extend(self.definitions.iter_after(given.len()).cloned());
        all
    }

    /// The signature a name had.
    fn signature(&self, name: &str) -> Option<&FnSig> {
        let (i, _) = self.directory.positions(name)?;
        Some(&self.program.fns[i].1)
    }

    /// Where a name's body was.
    fn body(&self, name: &str) -> Option<usize> {
        self.directory.positions(name)?.1
    }
}

/// The functions that a declaration names. The checks of that declaration
/// read their signatures.
#[derive(Default, Debug, PartialEq)]
struct NamedFunctions {
    /// The implementations with this function for a member.
    impls: crate::intern::FxMap<String, Vec<usize>>,
    /// Those of a type's `drop` and of a trait's default members, with how
    /// many name each.
    others: crate::intern::FxMap<String, usize>,
}

impl NamedFunctions {
    fn of(p: &Program) -> Self {
        let mut named = Self::default();
        for (table, len) in [
            (Table::Impl, p.impls.len()),
            (Table::Struct, p.structs.len()),
            (Table::Enum, p.enums.len()),
            (Table::Trait, p.traits.len()),
        ] {
            (0..len).for_each(|i| named.add(p, (table, i)));
        }
        named
    }

    /// The functions that a row names, one that has them.
    fn in_row(p: &Program, (table, i): Row) -> Option<Vec<&str>> {
        Some(match table {
            Table::Impl => p.impls.get(i)?.members.iter().map(|(_, f)| &**f).collect(),
            Table::Struct => p.structs.get(i)?.drop.as_deref().into_iter().collect(),
            Table::Enum => p.enums.get(i)?.drop.as_deref().into_iter().collect(),
            Table::Trait => p
                .traits
                .get(i)?
                .defaults
                .iter()
                .map(|(_, f)| &**f)
                .collect(),
            _ => return None,
        })
    }

    fn add(&mut self, p: &Program, row: Row) {
        for function in Self::in_row(p, row).into_iter().flatten() {
            if row.0 == Table::Impl {
                let impls = self.impls.entry(function.to_string()).or_default();
                if let Err(at) = impls.binary_search(&row.1) {
                    impls.insert(at, row.1);
                }
            } else {
                *self.others.entry(function.to_string()).or_default() += 1;
            }
        }
    }

    fn remove(&mut self, p: &Program, row: Row) {
        for function in Self::in_row(p, row).into_iter().flatten() {
            if row.0 == Table::Impl {
                let impls = self.impls.get_mut(function).into_iter();
                impls.for_each(|impls| impls.retain(|&i| i != row.1));
                if self
                    .impls
                    .get(function)
                    .is_some_and(|impls| impls.is_empty())
                {
                    self.impls.remove(function);
                }
            } else if let Some(count) = self.others.get_mut(function) {
                *count -= 1;
                if *count == 0 {
                    self.others.remove(function);
                }
            }
        }
    }

    /// Go on to the next revision, in which another row stands at each of
    /// these places.
    fn follow(&mut self, last: &Program, now: &Program, places: &[Row]) {
        places.iter().for_each(|&row| self.remove(last, row));
        places.iter().for_each(|&row| self.add(now, row));
        #[cfg(debug_assertions)]
        assert_eq!(*self, Self::of(now));
    }
}

/// Where the bodies of a revision come from of which only some were
/// checked.
struct Placement {
    /// The positions of the checked ones.
    checked: Vec<usize>,
    /// The new and the last position of each that moved.
    moved: Vec<(usize, usize)>,
}

impl Placement {
    /// Make the last revision's bodies this one's: the checked ones as
    /// `given`, the others as they are.
    fn apply(&self, bodies: &mut super::Bodies, given: &super::Bodies) {
        let moved = self
            .moved
            .iter()
            .map(|&(to, from)| (to, bodies.shared(from)));
        let moved: Vec<_> = moved.collect();
        while bodies.len() > given.len() {
            bodies.swap_remove(bodies.len() - 1);
        }
        for i in bodies.len()..given.len() {
            bodies.push_shared(given.shared(i));
        }
        for &i in &self.checked {
            bodies.set(i, given.shared(i));
        }
        for (i, body) in moved {
            bodies.set(i, body);
        }
    }
}

impl Session {
    /// See [`FillingSession::prepare`].
    fn prepare(&mut self, st: &mut Store, library: &super::kernel::LibraryKernel) {
        let (Some(base), Some(old)) = (&mut self.runtime, &self.previous) else {
            return;
        };
        base.named.get_or_init(|| NamedFunctions::of(&base.program));
        if base.naming.is_none()
            && old.same_store(st)
            && let Some(pinned) = library.prefix(st, &base.program)
        {
            let known = library.places();
            let naming = Naming::of(st, known, pinned, base.revision(), &old.solutions, 0);
            base.naming = Some(naming);
        }
    }

    /// Check the declarations alone that an edit touches, and those that lead
    /// to one that says something else. None leaves the revision to the
    /// ordinary check, also to report what is wrong with a declaration. The
    /// fills are those of the checked bodies.
    fn replace_runtime(
        &mut self,
        st: &mut Store,
        p: &Program,
        filling: Option<Filling<'_>>,
        library: Option<&super::kernel::LibraryKernel>,
        threads: usize,
    ) -> Option<Chk<Indexed>> {
        // It is about the last revision until the edit is accepted.
        let mut naming = self.runtime.as_mut()?.naming.take();
        let result = self.replace_rows(st, p, filling, library, threads, &mut naming);
        self.runtime.as_mut()?.naming = naming;
        result
    }

    fn replace_rows(
        &mut self,
        st: &mut Store,
        p: &Program,
        filling: Option<Filling<'_>>,
        library: Option<&super::kernel::LibraryKernel>,
        threads: usize,
        naming: &mut Option<Naming>,
    ) -> Option<Chk<Indexed>> {
        let base = self.runtime.as_ref()?;
        let old = self.previous.as_mut()?;
        // The library prefix has already been checked in this store.
        let pinned = library?.prefix(st, p)?;
        if !old.same_store(st) {
            return None;
        }
        let definitions = base.definitions(p);
        let now = Revision {
            program: p,
            definitions: &definitions,
        };
        let mut retyped = Retyped::between(base.revision(), now)?;
        if !retyped.only_after(pinned) {
            return None;
        }
        let signatures = RowChanges::signatures(&base.program.fns, &p.fns);
        retyped.follow_drops(&base.program, p, &signatures.positions);
        let known = library?.places();
        let (reached, names) = if retyped.is_empty() {
            Default::default()
        } else {
            let naming = naming.get_or_insert_with(|| {
                Naming::of(st, known, pinned, base.revision(), &old.solutions, threads)
            });
            retyped.reached(naming, base.revision(), pinned)?
        };
        let edits = base.program.bodies.client_changes(&p.bodies)?;
        if edits.first().is_some_and(|&i| i < pinned.bodies.len()) {
            return None;
        }
        let statics = RowChanges::statics(&base.program.statics, &p.statics);
        let (last, given) = (&base.program.bodies, &p.bodies);
        let stay = |&i: &usize| {
            let rows = last.get(i).zip(given.get(i));
            rows.is_some_and(|(a, b)| a.name() == b.name())
        };
        let implemented = retyped.touches(&[Table::Impl]);
        let directory = if signatures.is_empty() && !implemented && edits.iter().all(stay) {
            base.directory.clone()
        } else {
            let (rows, bodies) = (&signatures.positions, &edits);
            let mut next = base.directory.revise(&base.program, p, rows, bodies)?;
            if implemented {
                next.forget_implementations();
            }
            std::sync::Arc::new(next)
        };
        let body = |name: &str| directory.positions(name)?.1;

        // The bodies to check, by position, with whether they are new.
        let mut checks = std::collections::BTreeMap::new();
        let mut placed = Placement {
            checked: vec![],
            moved: vec![],
        };
        // Functions whose signature, or lack of one, is another.
        let mut declared: Vec<&str> = vec![];
        let mut gone = vec![];
        for &i in &edits {
            if let Some(row) = last.get(i)
                && body(row.name()).is_none()
            {
                gone.push(row.name());
            }
            if let Some(row) = given.get(i) {
                match base.body(row.name()) {
                    Some(b) if exactly(|| last.row(b) == row) => placed.moved.push((i, b)),
                    _ => drop(checks.insert(i, true)),
                }
            }
        }
        for &i in &signatures.positions {
            if let Some((name, _)) = base.program.fns.get(i)
                && directory.positions(name).is_none()
            {
                declared.push(name);
            }
            if let Some((name, sig)) = p.fns.get(i)
                && exactly(|| base.signature(name) != Some(sig))
            {
                declared.push(name);
                if let Some(b) = body(name) {
                    checks.entry(b).or_insert(false);
                }
            }
        }
        // The functions whose signature leads to a type that differs, and
        // the other rows to check again, where they stand now.
        let mut restated = vec![];
        let mut rows: std::collections::BTreeSet<Row> = retyped.places.iter().copied().collect();
        for &(table, i) in &reached {
            match table {
                Table::Fn | Table::Body => {
                    let name = if table == Table::Fn {
                        restated.push(i);
                        base.program.fns.name(i)
                    } else {
                        last.name(i)
                    };
                    if let Some(b) = body(name) {
                        checks.entry(b).or_insert(false);
                    }
                }
                _ => drop(rows.insert((table, i))),
            }
        }
        let read = RowChanges {
            positions: {
                let rows = signatures.positions.iter().chain(&restated);
                let mut rows: Vec<_> = rows.copied().collect();
                rows.sort_unstable();
                rows.dedup();
                rows
            },
            named: signatures.named,
        };
        if !read.is_empty() || !statics.is_empty() || !names.is_empty() {
            let ran = names.iter().map(|name| &**name);
            for name in old.reads.affected(&read, &statics, ran) {
                match body(name.as_str()) {
                    Some(b) => drop(checks.entry(b).or_insert(false)),
                    // an erased function's, which has its own table
                    None if !gone.contains(&name.as_str()) => return None,
                    None => {}
                }
            }
        }
        placed.moved.retain(|(to, _)| !checks.contains_key(to));
        placed.checked.extend(checks.keys());

        // What names one of them reads its signature. Where another row
        // stands than before, it is checked in any case.
        let named = base.named.get_or_init(|| NamedFunctions::of(&base.program));
        let restating: Vec<_> = restated
            .iter()
            .map(|&i| base.program.fns.name(i).as_str())
            .collect();
        for name in declared.iter().chain(&restating).copied() {
            let members = named.impls.get(name).into_iter().flatten();
            rows.extend(members.map(|&i| (Table::Impl, i)));
            if named.others.contains_key(name) {
                rows.extend(naming.as_ref()?.holding(name).filter(|(table, _)| {
                    matches!(table, Table::Struct | Table::Enum | Table::Trait)
                }));
            }
        }
        rows.retain(|&(table, i)| match table {
            Table::Struct => i < p.structs.len(),
            Table::Enum => i < p.enums.len(),
            Table::Snap => i < p.snaps.len(),
            Table::Trait => i < p.traits.len(),
            Table::Impl => i < p.impls.len(),
            _ => true,
        });

        let added = (definitions != p.definitions).then(|| Program {
            definitions: definitions.clone(),
            ..p.clone()
        });
        let p = added.as_ref().unwrap_or(p);
        let functions = Functions::retained(p, directory.clone());
        let jobs: Vec<_> = (checks.keys())
            .map(|&i| functions.ordinary_job(i))
            .collect();
        let erased = |name: &str| base.signature(name).is_some_and(|sig| sig.erased);
        let erased = jobs.iter().any(|b| b.sig.erased)
            || retyped.touches(&[Table::Trait, Table::Impl])
            || declared.iter().chain(&gone).any(|name| erased(name));
        if erased {
            let all: Vec<_> = functions.jobs(Some(pinned)).collect();
            let all: Vec<_> = (all.iter().filter(|b| b.sig.erased))
                .map(|b| (b.name, b.body.read()))
                .collect();
            erase::erased_acyclic(&p.traits, &p.impls, &all).ok()?;
        }
        let (types, terms) = (&p.inductives, &p.definitions);
        let mut replaced = LogicRows::default();
        for &(table, i) in &reached {
            match table {
                Table::Inductive => replaced.inductives.push(i),
                Table::Definition => replaced.definitions.push(i),
                _ => {}
            }
        }
        replaced.inductives.sort_unstable();
        replaced.definitions.sort_unstable();
        let differs = |name: &str| names.contains(name);
        let mut logic = LogicRows::default();
        let mut moved = LogicRows::default();
        for &(table, i) in &rows {
            match table {
                Table::Inductive if i < types.len() => {
                    let differs = differs(&types[i].name);
                    let to = if differs { &mut logic } else { &mut moved };
                    to.inductives.push(i);
                }
                Table::Definition if i < terms.len() => {
                    let differs = differs(terms.name(i));
                    let to = if differs { &mut logic } else { &mut moved };
                    to.definitions.push(i);
                }
                _ => {}
            }
        }
        #[cfg(debug_assertions)]
        {
            let (last_types, last_terms) = (&base.program.inductives, &base.definitions);
            assert_eq!(replaced, LogicRows::named(last_types, last_terms, &differs));
            assert_eq!(logic, LogicRows::named(types, terms, &differs));
        }
        let differ = logic.definitions.len();
        let admission = if [&replaced, &logic, &moved]
            .iter()
            .all(|rows| **rows == LogicRows::default())
        {
            None
        } else {
            Some((old.admission).exchange(st, types, terms, &replaced, &logic, &moved)?)
        };
        let admitted = admission.as_ref().unwrap_or(&old.admission);
        debug_assert!(admitted.declares_in_order(types, terms));
        let kept = Some((admitted, p.definitions.len()));
        let (k, logic) = Kernel::new_over(st, p, library, kept, functions);
        if !logic.exact || k.admission_error().is_some() {
            return None;
        }

        // What the edit declares has to be right on its own, and so has
        // what leads to a type that differs.
        let new = |(&i, new): (&usize, &bool)| new.then(|| p.bodies.row(i));
        let functions: std::collections::BTreeSet<_> = (declared.iter().copied())
            .chain(checks.iter().filter_map(new).map(BodyRow::name))
            .chain(restating)
            .filter_map(|name| directory.positions(name))
            .collect();
        let mut nodes = vec![];
        for &(i, _) in &functions {
            super::any::collect(p.fns[i].1.signature_types(), &mut nodes);
        }
        let read = (checks.iter()).filter(|&(_, &new)| new || !retyped.is_empty());
        let read: Vec<_> = read.map(|(&i, _)| p.bodies.read(i)).collect();
        (read.iter()).for_each(|body| super::any::stmt_tys(body, &mut nodes));
        rows.extend(statics.positions.iter().map(|&i| (Table::Static, i)));
        for &(table, i) in &rows {
            super::any::row_tys(p, table, i, &mut nodes);
        }
        if !super::any::prepared(&k, st, &nodes) {
            return None;
        }
        // Another static may number the ones after it differently.
        if !statics.is_empty() && !super::any::keyed(p) {
            return None;
        }
        for body in checks.iter().filter_map(new) {
            names::body(body.name(), &body.read()).ok()?;
        }
        let consts = super::consts::Consts::of(p);
        let foreign = super::foreign::Foreign::of(p);
        let mut proved = 0;
        for &(i, body) in &functions {
            let (name, sig) = &p.fns[i];
            let row: Declared<'_> = (name, sig, body.is_some());
            names::function(name, sig).ok()?;
            consts.signature(name, sig).ok()?;
            signature_levels(&k, st, name, &sig.type_params, &[], sig).ok()?;
            foreign.signature(name, sig).ok()?;
            binds_once(&[], sig).ok()?;
            params_ok(name, &sig.type_params).ok()?;
            proved += usize::from(primitive_ok(&k, st, row, false).ok()?);
            check_tuple_signature(&k, st, sig).ok()?;
            results_ok(&k, st, row).ok()?;
        }
        for &(table, i) in &retyped.fresh {
            match table {
                Table::Struct => names::structure(&p.structs[i]).ok()?,
                Table::Enum => names::enumeration(&p.enums[i]).ok()?,
                Table::Trait => {
                    names::interface(&p.traits[i]).ok()?;
                    asm_trait_ok(&k, st, &p.traits[i]).ok()?;
                }
                Table::Impl => names::implementation(&p.impls[i]).ok()?,
                _ => {}
            }
        }
        if !retyped.is_empty() {
            if rows
                .iter()
                .any(|(table, _)| matches!(table, Table::Impl | Table::Trait))
            {
                library?.founded_ok(st, p).ok()?;
            }
            super::founded::finite_from(p, rows.iter().copied()).ok()?;
        }
        // a circle leads through a changed static
        addresses_end(p, statics.positions.iter().copied()).ok()?;
        // and the function that gives a static's place stays as it was where
        // the static is another or gone
        if !statics.is_empty() {
            for (name, sig) in p.fns.iter() {
                shared_place_ok(&k, st, name, sig).ok()?;
            }
        }
        let mut impls = vec![];
        for &(table, i) in &rows {
            consts.row(st, table, i).ok()?;
            foreign.row(st, table, i).ok()?;
            match table {
                Table::Struct => struct_ok(&k, st, &p.structs[i]).ok()?,
                Table::Enum => enum_ok(&k, st, &p.enums[i]).ok()?,
                Table::Snap => super::snaps::row_ok(&k, st, p, i).ok()?,
                Table::Trait => {
                    members_bind_once(&p.traits[i]).ok()?;
                    trait_defaults_ok(&k, st, &p.traits[i]).ok()?;
                    trait_bounds_ok(&k, st, &p.traits[i]).ok()?;
                }
                Table::Static => {
                    if let Some(d) = p.statics.get(i) {
                        if p.repeats_static(&d.name) {
                            return None;
                        }
                        static_levels(&k, st, d).ok()?;
                        static_ok(&k, st, d).ok()?;
                    }
                }
                Table::Impl => impls.push(&p.impls[i]),
                // admitted already, or not among these
                Table::Inductive | Table::Definition => {}
                Table::Fn | Table::Body | Table::Erased => unreachable!("not among these rows"),
            }
        }

        let mut reads = Dependencies::default();
        let count = jobs.len();
        let fills = match check_local(
            st,
            k,
            0..0,
            &impls,
            jobs,
            filling,
            threads,
            Some(&mut reads),
        ) {
            Ok(fills) => fills,
            Err(e) => {
                let functions = Functions::retained(p, directory);
                let jobs = checks.keys().map(|&i| functions.ordinary_job(i));
                return Some(Err(super::consts::first_error(p, &functions, jobs, e)));
            }
        };
        let fresh: crate::intern::FxMap<_, _> = fills
            .iter()
            .map(|(slot, terms)| (slot.name(p), terms))
            .collect();
        let mut bodies_changed = std::collections::HashSet::new();
        for (&i, &new) in &checks {
            let name = p.bodies.name(i);
            let before = old.solutions.remove(name);
            // A fresh judgment for the same syntax can keep its lowering
            // when all filled terms are unchanged too.
            if new || !retyped.is_empty() || before.as_ref() != fresh.get(name).copied() {
                bodies_changed.insert(name.to_owned());
            }
            if new {
                old.bodies.insert(name.to_owned(), p.bodies.shared(i));
            }
            old.reads.remove(name);
        }
        for name in gone {
            old.bodies.remove(name);
            old.solutions.remove(name);
            old.reads.remove(name);
            bodies_changed.insert(name.to_owned());
        }
        old.reads.extend(reads);
        for (slot, terms) in &fills {
            old.solutions.insert(slot.name(p).to_owned(), terms.clone());
        }
        old.lineage = st.lineage();
        old.defined = directory.clone();
        old.environment.fns = p.fns.clone();
        old.environment.statics = p.statics.clone();
        if let Some(naming) = naming {
            let functions = signatures.positions.iter().map(|&i| (Table::Fn, i));
            let bodies = edits
                .iter()
                .chain(&placed.checked)
                .map(|&i| (Table::Body, i));
            let statics = statics.positions.iter().map(|&i| (Table::Static, i));
            let types = retyped.places.iter().copied();
            for row in types.chain(functions).chain(statics).chain(bodies) {
                naming.update(st, known, row, now, &old.solutions);
            }
        }
        if let Some(admission) = admission {
            old.admission = admission;
        }
        let client_jobs = base.client_jobs + p.bodies.len() - base.program.bodies.len();
        self.reused = client_jobs - count;
        self.changed = Some(Changes {
            bodies: bodies_changed,
            previous_signatures: signatures.previous(|i| base.program.fns.get(i).cloned()),
            previous_statics: statics.previous(|i| base.program.statics.get(i).cloned()),
            declarations_reused: functions.is_empty() && statics.is_empty(),
            erased_graph_reused: !erased,
            retyped: (!retyped.is_empty()).then(|| Reached {
                names: names.iter().map(|&name| name.to_owned()).collect(),
                signatures: restated,
            }),
        });
        self.work = AdmissionWork {
            sparse: true,
            admission_reused: differ == 0,
            definition_reuse: (
                definitions.len() - pinned.definitions.len() - differ,
                differ,
            ),
            primitives: proved,
        };
        self.placed = Some(placed);
        if !retyped.is_empty() {
            old.environment = Program {
                definitions: definitions.frozen_prefix(),
                bodies: Default::default(),
                ..p.clone()
            };
        }
        let places = retyped.places.clone();
        let next = now.program.clone();
        let base = self.runtime.as_mut().expect("the base of this revision");
        if let Some(named) = base.named.get_mut() {
            named.follow(&base.program, &next, &places);
        }
        base.program = next;
        base.definitions = definitions;
        base.directory = directory.clone();
        base.client_jobs = client_jobs;
        Some(Ok((fills, directory)))
    }

    /// Compare a check of the edited functions with one of the whole program.
    #[cfg(debug_assertions)]
    fn assert_replaced(
        &self,
        st: &mut Store,
        p: &Program,
        filling: Option<Filling<'_>>,
        library: Option<&super::kernel::LibraryKernel>,
        result: &Chk<Indexed>,
    ) {
        let whole = check_program_bodies(st, p, filling, library, 1, None, None);
        let (fills, directory, revised) = match (whole, result) {
            (Ok((fills, whole)), Ok((_, revised))) => (fills, whole, revised),
            (whole, result) => {
                let whole = whole.map(drop);
                assert_eq!(result.as_ref().map(drop), whole.as_ref().map(drop));
                return;
            }
        };
        revised.assert_same(&directory);
        let base = self.runtime.as_ref().expect("a checked revision");
        let old = self.previous.as_ref().expect("a checked revision");
        if let (Some(naming), Some(library)) = (&base.naming, library) {
            let pinned = library.prefix(st, p).expect("a checked library");
            let now = base.revision();
            let whole = Naming::of(st, library.places(), pinned, now, &old.solutions, 1);
            naming.assert_same(&whole);
        }
        let kept = &old.solutions;
        assert_eq!(kept.len(), fills.len(), "the filled bodies");
        for (slot, terms) in fills {
            let name = slot.name(p);
            assert_eq!(kept.get(name), Some(&terms), "the proofs in {name}");
        }
    }
}

fn check_program_bodies(
    st: &mut Store,
    p: &Program,
    filling: Option<Filling<'_>>,
    library: Option<&super::kernel::LibraryKernel>,
    threads: usize,
    mut session: Option<&mut Session>,
    // Going in, logic to start from. Coming out, the program's.
    kept_logic: Option<&mut Option<CheckedLogicEnv>>,
) -> Chk<Indexed> {
    let base = match library {
        None => None,
        Some(lib) => Some(lib.prefix(st, p).ok_or_else(|| {
            CoreError::new(
                Rule::SyntaxDecls,
                "the program does not extend this checked library in its store",
            )
        })?),
    };
    // Both live replacement and a full check can expand bounds, even
    // while reporting a snapshot error. Only reuse a successful check
    // when the shared trait table is unchanged.
    let same_traits = session
        .as_deref()
        .and_then(|live| live.previous.as_ref())
        .and_then(|old| old.environment.traits.client_changes(&p.traits))
        .is_some_and(|changes| changes.is_empty());
    if !same_traits {
        supertraits_acyclic(p)?;
    }
    if let Some(live) = session.as_deref_mut()
        && let Some(result) = live.replace_runtime(st, p, filling, library, threads)
    {
        #[cfg(debug_assertions)]
        live.assert_replaced(st, p, filling, library, &result);
        return result;
    }
    let index = function_bodies(p, base)?;
    names::none_reserved(&index.functions, p, base, threads)?;
    super::consts::consts_ok(st, p, base)?;
    check_named(
        st, p, base, index, filling, library, threads, session, kept_logic,
    )
    .map_err(|error| match function_bodies(p, base) {
        Ok(index) => super::consts::first_error(p, &index.functions, index.jobs, error),
        Err(_) => error,
    })
}

/// [`check_program_bodies`] of a program whose names and written constants
/// are in order, those in its bodies aside.
#[allow(clippy::too_many_arguments)]
fn check_named(
    st: &mut Store,
    p: &Program,
    base: Option<&Program>,
    index: BodyIndex<'_>,
    filling: Option<Filling<'_>>,
    library: Option<&super::kernel::LibraryKernel>,
    threads: usize,
    session: Option<&mut Session>,
    kept_logic: Option<&mut Option<CheckedLogicEnv>>,
) -> Chk<Indexed> {
    let BodyIndex {
        functions,
        jobs: mut bodies,
    } = index;
    let given = p;
    let p = &*super::any::prepare_types(
        &functions,
        st,
        p,
        library.map(|lib| lib.body_types()),
        threads,
    )?;
    let directory = functions.directory.clone();
    let runtime =
        (session.is_some() && p.fns.shared_clients() && p.bodies.shared_clients()).then(|| {
            RuntimeBase {
                program: given.clone(),
                definitions: p.definitions.clone(),
                filled: None,
                directory: functions.directory.clone(),
                client_jobs: bodies.iter().filter(|b| !b.checked).count(),
                named: Default::default(),
                naming: None,
            }
        });
    super::foreign::check(st, p, base)?;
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
    let (k, mut logic) = Kernel::new_over(st, p, library, retained, functions);
    if old.is_none() {
        // None of it is a revision that this session checked.
        logic.count = pinned;
        logic.exact = false;
    }
    let admission_reused = logic.exact;
    if let Some(e) = k.admission_error() {
        return Err(unadmitted(e));
    }
    let snaps = base.map_or(0, |lib| lib.snaps.len())..p.snaps.len();
    // Capture before declaration and body checks populate local caches.
    // Publish only if every remaining check succeeds.
    let admission = (session.is_some() && !admission_reused).then(|| {
        let mut logic = k.fork_logic();
        logic.settle();
        logic
    });
    if let Some(out) = kept_logic {
        *out = Some(k.fork_logic());
    }
    let changes = old.and_then(|old| {
        let delta = old.environment_changes(p, &logic)?;
        // A signature change can change erased status or call expansion.
        // Recheck declarations and cycles even if no body reads the edit.
        let same_set = old.defined.defines_as(&directory);
        let declarations = same_set && delta.unchanged();
        // Permission steps can also live in ordinary body storage.
        let graph = same_set
            && delta.signatures.is_empty()
            && bodies.iter().all(|b| {
                b.checked || !b.sig.erased || matches!(b.slot, Slot::Erased(_)) || old.has_body(b)
            });
        Some((delta, declarations, graph))
    });
    let declarations_reused = changes.as_ref().is_some_and(|(_, reuse, _)| *reuse);
    let erased_graph_reused = changes.as_ref().is_some_and(|(_, _, graph)| *graph);
    let mut declarations = || {
        let primitives = match declarations_reused {
            true => 0,
            false => declaration_checks(&k, st, library)?,
        };
        if !erased_graph_reused {
            let erased_bodies: Vec<_> = bodies
                .iter()
                .filter(|b| b.sig.erased)
                .map(|b| (b.name, b.body.read()))
                .collect();
            erase::erased_acyclic(&p.traits, &p.impls, &erased_bodies)?;
        }
        if !declarations_reused {
            traits_ok(&k, st, base)?;
        }
        Ok(primitives)
    };
    // The snapshot types are checked beside the bodies. Where one is
    // wrong, that is the first error all the same.
    let primitives = match declarations() {
        Ok(primitives) => primitives,
        Err(e) => {
            super::snaps::checked(&k, st, p, snaps)?;
            return Err(e);
        }
    };
    // Implementation checking reads signatures, witnesses and the
    // pinned library prefix. Preserve its position after cycle diagnostics.
    let mut impls = vec![];
    if !declarations_reused {
        impls = p
            .impls
            .iter()
            .skip(base.map_or(0, |b| b.impls.len()))
            .collect();
    }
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
                    || old.has_body(job)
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
                } else if let Slot::Ordinary(i) = job.slot {
                    changed.push(i);
                }
            }
        }
        let mut fills = check_local(
            st,
            k,
            snaps,
            &impls,
            bodies,
            filling,
            threads,
            Some(&mut reads),
        )?;
        // Commit only after success. A changed body can refer to a new
        // layer, so even partial updates must advance the store lineage.
        if let Some((old, delta)) = previous {
            old.defined = directory.clone();
            let mut edits = std::collections::HashSet::new();
            if let Some(logic) = admission {
                old.admission = logic;
                old.environment.definitions = p.definitions.frozen_prefix();
            }
            let (fns, statics) = (&old.environment.fns, &old.environment.statics);
            let previous_signatures = delta.signatures.previous(|i| fns.get(i).cloned());
            let previous_statics = delta.statics.previous(|i| statics.get(i).cloned());
            if !delta.signatures.is_empty() {
                old.environment.fns = p.fns.clone();
            }
            if !delta.statics.is_empty() {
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
                for i in changed {
                    let body = p.bodies.shared(i);
                    edits.insert(body.name().to_owned());
                    old.bodies.insert(body.name().to_owned(), body);
                }
            }
            if old.bodies.len() != p.bodies.len() - prefix {
                let live: std::collections::HashSet<_> =
                    p.bodies.iter_after(prefix).map(BodyRow::name).collect();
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
                previous_statics,
                declarations_reused,
                erased_graph_reused,
                retyped: None,
            });
        } else {
            session.changed = None;
            session.previous = Some(Snapshot::capture(
                st,
                p,
                prefix,
                directory.clone(),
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
        session.work = AdmissionWork {
            sparse: false,
            admission_reused,
            definition_reuse: (logic.count - pinned, p.definitions.len() - logic.count),
            primitives,
        };
        session.reused = reused;
        session.placed = None;
        session.runtime = runtime;
        fills.append(&mut replay);
        return Ok((fills, directory));
    }
    check_local(st, k, snaps, &impls, bodies, filling, threads, None)
        .map(|fills| (fills, directory))
}

// Only the outer scheduled check owns the signature log. A search may
// itself call check_fn_with on the same kernel or one of its scoped views.
fn check_job(
    k: &Kernel<'_>,
    st: &mut Store,
    name: &str,
    sig: &FnSig,
    body: &Stmt,
    filling: Option<Filling<'_>>,
) -> Chk<BodyResult> {
    super::consts::Consts::of(k.program).body(&sig.type_params, body)?;
    // The types that the body opens are in scope in all of it: two of one
    // name would share their bounds.
    let mut named = std::collections::BTreeSet::new();
    if !k.scope.iter().all(|p| named.insert(p.name)) {
        let shared = "two types that a body opens have one name";
        return Err(CoreError::new(Rule::AnyOpen, shared).here());
    }
    super::foreign::Foreign::of(k.program).body(k.functions(), name, &sig.type_params, body)?;
    k.checking(name);
    let result = check_recorded(k, st, sig, body, filling);
    let (signatures, ran) = k.take_reads();
    let mut result = result?;
    result.reads.signatures = signatures;
    result.reads.ran = ran;
    Ok(result)
}

/// Check the snapshot types at these positions, the implementations, then
/// the bodies. All of them are independent jobs of one pass, so that no
/// worker waits between two of these. The first error is that of the
/// earliest job.
#[allow(clippy::too_many_arguments)]
fn check_local(
    st: &mut Store,
    mut k: Kernel<'_>,
    snaps: std::ops::Range<usize>,
    impls: &[&super::Impl],
    bodies: Vec<Body<'_>>,
    filling: Option<Filling<'_>>,
    threads: usize,
    mut dependencies: Option<&mut Dependencies>,
) -> Chk<Answers> {
    const JOBS_PER_STORE: usize = 64;
    let tracking = dependencies.is_some();
    let mut record = |name: &str, reads: BodyReads| {
        if !reads.is_empty()
            && let Some(map) = &mut dependencies
        {
            map.insert(name.to_owned(), reads);
        }
    };
    let mut out = vec![];
    let program = k.program;
    let first = snaps.len() + impls.len();
    if proverb_work::workers(threads) > 1
        && first + bodies.iter().filter(|b| !b.checked).take(2).count() > 1
    {
        use super::ids::{Ids, Moved};
        let parent = std::mem::take(st).seal();
        *st = Store::over_sealed(parent.clone());
        let mut jobs = bodies;
        // Library and replayed judgments own no work.
        jobs.retain(|b| !b.checked);
        let jobs = &jobs;
        let shared = &parent;
        let (own_snaps, snaps) = (snaps.len(), snaps.start);
        // Each worker copies the admitted logic once. Its cached
        // judgments and telescope never leave its own term store.
        let logic = k.shared();
        let mut failed = None;
        let result = proverb_work::ordered_with(
            first + jobs.len(),
            threads,
            || {
                let worker = logic.worker();
                move || {
                    let mut kernel = worker();
                    if tracking {
                        kernel.record_reads();
                    }
                    // A bounded store per worker: what declarations unfold
                    // and reduce goes with it, and the terms that they
                    // share are lowered once. With dependencies recorded
                    // each body has its own, as what it reads is its own.
                    let batch = if tracking { 1 } else { JOBS_PER_STORE };
                    let mut local = Store::over_sealed(shared.clone());
                    let start = local.counts().places;
                    let mut jobs_in_store = 0;
                    move |i: usize| {
                        if jobs_in_store == batch || local.counts().places - start >= 32 * 1024 {
                            local = Store::over_sealed(shared.clone());
                            jobs_in_store = 0;
                        }
                        jobs_in_store += 1;
                        let Some(i) = i.checked_sub(first) else {
                            kernel.rescope(vec![]);
                            if let Some(i) = i.checked_sub(own_snaps) {
                                kernel.checking(impl_owner(impls[i]));
                                impl_ok(&kernel, &mut local, impls[i])?;
                            } else {
                                let i = snaps + i;
                                super::snaps::row_ok(&kernel, &mut local, program, i)?;
                            }
                            // Only bodies record what they read.
                            kernel.take_reads();
                            return Ok(None);
                        };
                        let job = &jobs[i];
                        let body = &*job.body.read();
                        kernel.rescope(super::any::fn_scope(&mut local, job.sig, body));
                        let BodyResult { mut fills, reads } =
                            check_job(&kernel, &mut local, job.name, job.sig, body, filling)?;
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
                    Err(e) => {
                        failed = Some(i);
                        return Err(e.in_decl(job.name));
                    }
                }
                Ok::<_, CoreError>(())
            },
        );
        let result = result.map_err(|error| match failed {
            Some(at) => {
                let worker = logic.worker();
                let mut local = Store::over_sealed(parent.clone());
                first_written(&mut worker(), &mut local, jobs, at, filling, error)
            }
            None => error,
        });
        // A failed worker pass must not grow the next revision's lineage either.
        if tracking {
            st.rejoin(parent);
        }
        result?;
        return Ok(out);
    }
    super::snaps::checked(&k, st, program, snaps)?;
    for i in impls {
        k.checking(impl_owner(i));
        impl_ok(&k, st, i)?;
    }
    if tracking {
        k.record_reads();
    }
    for (at, job) in bodies.iter().enumerate() {
        let Body {
            signature: _,
            slot,
            name,
            sig,
            body,
            checked,
        } = job;
        let (slot, name) = (*slot, *name);
        if *checked {
            continue;
        }
        let body = body.read();
        k.rescope(super::any::fn_scope(st, sig, &body));
        match check_job(&k, st, name, sig, &body, filling) {
            Ok(BodyResult { fills, reads }) => {
                record(name, reads);
                if !fills.is_empty() {
                    out.push((slot, fills));
                }
            }
            Err(e) => {
                let error = e.in_decl(name);
                return Err(first_written(&mut k, st, &bodies, at, filling, error));
            }
        }
    }
    Ok(out)
}

/// `error` is that of the body at `at`, the first in `bodies` to fail. Where
/// the caller says where bodies are written, check those after it that are
/// written before it, and give the first error in the source.
fn first_written(
    k: &mut Kernel<'_>,
    st: &mut Store,
    bodies: &[Body<'_>],
    at: usize,
    filling: Option<Filling<'_>>,
    error: CoreError,
) -> CoreError {
    let Some(written) = filling.and_then(|f| f.written) else {
        return error;
    };
    let Some(failed) = written(bodies[at].name) else {
        return error;
    };
    let mut before: Vec<_> = (bodies[at + 1..].iter())
        .filter(|job| !job.checked)
        .filter_map(|job| Some((written(job.name)?, job)))
        .filter(|&(place, _)| place < failed)
        .collect();
    before.sort_unstable_by_key(|&(place, _)| place);
    for (_, job) in before {
        let body = job.body.read();
        k.rescope(super::any::fn_scope(st, job.sig, &body));
        if let Err(e) = check_job(k, st, job.name, job.sig, &body, filling) {
            return e.in_decl(job.name);
        }
    }
    error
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
        Ty::Ptr { target: e }
        | Ty::Static { target: e }
        | Ty::Array { elem: e, .. }
        | Ty::Slice { elem: e } => collect_indices(e, out),
        Ty::Tuple { elems, .. } => elems.iter().for_each(|e| collect_indices(e, out)),
        Ty::Named { args, indices, .. } | Ty::Assoc { args, indices, .. } => {
            args.iter().for_each(|e| collect_indices(e, out));
            out.extend(indices.iter().copied());
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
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
        Ty::Static { target } => Ty::Static {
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
            elems: each(elems, vs).into(),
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
                name: *name,
                args: args.into(),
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
                r#trait: *r#trait,
                name: *name,
                args: args.into(),
                indices: indices.iter().map(|i| vs.next().unwrap_or(*i)).collect(),
                evidence: Default::default(),
            }
        }
        Ty::FnPtr { modes, params, ret } => {
            let params = each(params, vs);
            Ty::FnPtr {
                modes: modes.clone(),
                params: params.into(),
                ret: Box::new(put_indices(ret, vs)),
            }
        }
        Ty::ExternFn { modes, params, ret } => {
            let params = each(params, vs);
            Ty::ExternFn {
                modes: modes.clone(),
                params: params.into(),
                ret: Box::new(put_indices(ret, vs)),
            }
        }
        _ => t.clone(),
    }
}

#[cfg(test)]
mod release_tests {
    use super::*;

    #[test]
    fn a_whole_component_is_not_a_reassembled_record() {
        let mut st = Store::new();
        let x = mk::var(&mut st, "field");
        let mut local = Local {
            ty: Ty::tuple(vec![Ty::Bool]),
            access: Access::Lent(true),
            content: Content::Opened(vec![("0".into(), Ty::Bool, Content::Whole(x))], true),
        };
        for exclusive in [true, false] {
            local.access = Access::Lent(exclusive);
            assert_eq!(
                Checker::accessor_values(&local).unwrap_err().rule,
                Rule::CheckRelease
            );
        }
        local.ty = Ty::tuple(vec![Ty::Bool, Ty::Bool]);
        local.access = Access::Yielded(vec![true, false]);
        local.content = Content::Opened(
            vec![
                ("0".into(), Ty::Bool, Content::Whole(x)),
                ("1".into(), Ty::Bool, Content::Whole(x)),
            ],
            false,
        );
        assert_eq!(Checker::accessor_values(&local).unwrap(), vec![x, x]);
    }
}
