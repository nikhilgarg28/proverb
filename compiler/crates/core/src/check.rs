//! The core checker: `D; J; G; L |- s` of chapter 13.
//!
//! It decides what `lean/Proverb/Check.lean` decides, and each rule here is
//! written beside the model's function of the same name; `cargo xtask
//! diff-core` compares the two on the litmus programs and on random ones.
//! The model passes its state by value and is written to be read. This
//! checker is written to be fast:
//!
//! * names are numbers and terms and types are ids (`intern`, `store`), so
//!   the comparisons the rules make are comparisons of integers;
//! * one state is changed in place, and copied only where control divides;
//! * a function is checked against the declarations alone, with stores and
//!   buffers its thread reuses, so functions are checked in parallel.
//!
//! Lending a local for a lifetime (`lend`, `unlend`, `store`, `deref`) is
//! not in the model; it is checked as the compiler's lifetime library
//! needs until that library is a `Scope`.

use crate::decls::{Decls, Sig, StaticD, StructD};
use crate::intern::{
    ADD, ALIVE, ARR, BAND, BOR, BXOR, DIV, EQ, FALSE, FINAL_RESULT, FN, HOLE, LE, LEN, LT, MOD,
    MUL, NE, NONE, Name, RESULT, SHL32, SHR32, SLICE, SPLICE, STATE, SUB, Scope, TRUE, UNIT,
    UPDATE,
};
use crate::ir::{
    IArg, IArm, ICaseInput, IIx, IOperand, IPlace, IRVal, IRoot, IStmt, Lists, Lower, Part,
};
use crate::search::Search;
use crate::store::{Binds, G, Node, Store, TY_BOOL, TY_U32, TY_UNIT, TermId, TyId, TyNode, find};
use crate::syntax::{CaseAccess, FnDecl, Mode, Program, Stmt};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

pub type Chk<T> = Result<T, String>;

/// The content of a local or of one field.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FC {
    Whole(TermId),
    /// a place of permission type holding a permission of this type
    Held(TyId),
    Moved,
}

impl FC {
    fn shape_eq(self, other: FC) -> bool {
        match (self, other) {
            (FC::Whole(_), FC::Whole(_)) => true,
            (FC::Held(a), FC::Held(b)) => a == b,
            (FC::Moved, FC::Moved) => true,
            _ => false,
        }
    }
}

/// An open place keeps its shape, so that the obligation of an enclosing
/// linear struct stays visible (the model's `Content.norm` is the identity).
#[derive(Debug, Clone, PartialEq, Eq)]
enum Content {
    Flat(FC),
    Opened(Vec<(Name, FC)>),
}

impl Content {
    fn whole(&self) -> Option<TermId> {
        match self {
            Content::Flat(FC::Whole(t)) => Some(*t),
            _ => None,
        }
    }

    fn shape_eq(&self, other: &Content) -> bool {
        match (self, other) {
            (Content::Flat(x), Content::Flat(y)) => x.shape_eq(*y),
            (Content::Opened(xs), Content::Opened(ys)) => {
                xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys)
                        .all(|((f, x), (g, y))| f == g && x.shape_eq(*y))
            }
            _ => false,
        }
    }
}

#[derive(Debug, Clone)]
struct Local {
    name: Name,
    ty: TyId,
    c: Content,
}

/// What a state term is the state of: a permission, or a place that holds
/// one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Key {
    Token(Name),
    Place(IPlace),
}

/// A hold in force (core.check.hold, core.check.accessor).
#[derive(Debug, Clone, PartialEq, Eq)]
struct Hold {
    name: Name,
    /// the mode of the path held, or of the accessor's result
    mode: Mode,
    /// the places the hold keeps, each with the mode it keeps it by
    keeps: Vec<(IPlace, Mode)>,
    /// Symbolic values of index locals at acquisition.
    indices: Vec<(Name, TermId)>,
    permissions: Vec<(Name, Mode)>,
    /// for a hold of a path: the path, which a hold of mode `&mut` writes
    /// back at its release
    path: Option<IPlace>,
    /// The selected constructor and field must agree at control-flow joins.
    payload: Option<(Name, usize)>,
    /// for a hold of an accessor call: its `final` facts
    finals: Vec<TermId>,
    entered: bool,
    mutable_loan: bool,
    /// the pinned token, and the `exit` it is passed to
    token: Option<(Name, Name)>,
    logical_results: Vec<(Option<Name>, TermId)>,
}

/// The symbolic state.
#[derive(Debug, Clone, Default)]
struct Sym {
    g: Vec<Local>,
    l: Vec<(Name, TyId)>,
    /// the value of each permission and of each place holding one, the
    /// latest last (the model keeps them latest first)
    states: Vec<(Key, TermId)>,
    facts: Vec<TermId>,
    source_facts: Option<crate::source_fact_scope::State>,
    /// locals lent for a lifetime, the latest first: the key, and whether
    /// exclusively
    lent: Vec<(Name, TermId, bool)>,
    holds: Vec<Hold>,
    /// open locals whose enclosing obligation was consumed, or not yet made
    consumed: Vec<Name>,
    /// whether two locals have one name: the arms of a case may reuse one
    shadowed: bool,
}

impl Sym {
    fn logical(&self, name: Name) -> Option<TermId> {
        self.holds.iter().rev().find_map(|hold| {
            hold.logical_results
                .iter()
                .find_map(|&(n, key)| (n == Some(name)).then_some(key))
        })
    }
    /// The locals of `b` that match those of `a` in order, if every name is
    /// in the same place in both and none is repeated: then finding a local
    /// by name, as the model does, finds the one in the same place.
    fn aligned(&self, other: &Sym) -> bool {
        !self.shadowed
            && !other.shadowed
            && self.g.len() == other.g.len()
            && self.g.iter().zip(&other.g).all(|(x, y)| x.name == y.name)
    }

    fn shape_eq(&self, other: &Sym) -> bool {
        let g = if self.aligned(other) {
            self.g
                .iter()
                .zip(&other.g)
                .all(|(x, y)| x.ty == y.ty && x.c.shape_eq(&y.c))
        } else {
            self.g.len() == other.g.len()
                && self.g.iter().all(|x| {
                    other
                        .find(x.name)
                        .is_some_and(|y| x.ty == y.ty && x.c.shape_eq(&y.c))
                })
        };
        g && self.l.iter().all(|e| other.l.contains(e))
            && other.l.iter().all(|e| self.l.contains(e))
            && self.lent == other.lent
            && self.holds == other.holds
            && self.consumed == other.consumed
    }

    fn find(&self, x: Name) -> Option<&Local> {
        self.g.iter().find(|l| l.name == x)
    }

    fn has_local(&self, x: Name) -> bool {
        self.g.iter().any(|l| l.name == x)
    }

    fn set_local(&mut self, x: Name, c: Content) {
        let mut same = self.g.iter_mut().filter(|l| l.name == x);
        if let Some(first) = same.next() {
            for other in same {
                other.c = c.clone();
            }
            first.c = c;
        }
    }

    fn remove_local(&mut self, x: Name) {
        self.g.retain(|l| l.name != x);
    }

    fn perm(&self, k: Name) -> Option<TyId> {
        self.l.iter().find(|(n, _)| *n == k).map(|(_, t)| *t)
    }

    fn remove_perm(&mut self, k: Name) {
        self.l.retain(|(n, _)| *n != k);
        self.states.retain(|(n, _)| *n != Key::Token(k));
    }

    fn state(&self, k: Key) -> Option<TermId> {
        self.states
            .iter()
            .rev()
            .find(|(n, _)| *n == k)
            .map(|(_, t)| *t)
    }

    fn set_state(&mut self, k: Key, v: TermId) {
        if let Some(i) = self.states.iter().position(|(n, _)| *n == k) {
            self.states.remove(i);
        }
        self.states.push((k, v));
    }

    fn lent_of(&self, x: Name) -> Option<(TermId, bool)> {
        self.lent
            .iter()
            .find(|(y, _, _)| *y == x)
            .map(|(_, k, e)| (*k, *e))
    }

    fn hold_of(&self, x: Name) -> Option<&Hold> {
        self.holds.iter().find(|h| h.name == x)
    }

    fn pinned(&self, k: Name) -> Option<&Hold> {
        self.holds
            .iter()
            .find(|h| h.token.is_some_and(|(t, _)| t == k))
    }

    fn remove_consumed(&mut self, x: Name) {
        self.consumed.retain(|n| *n != x);
    }
}

/// The locals whose content differs between a loop's entry and a back edge.
fn varying(entry: &Sym, back: &Sym, out: &mut Vec<Name>) {
    if entry.aligned(back) {
        for (x, y) in entry.g.iter().zip(&back.g) {
            if x.c != y.c {
                out.push(x.name);
            }
        }
    } else {
        for x in &entry.g {
            if back.find(x.name).is_none_or(|y| x.c != y.c) {
                out.push(x.name);
            }
        }
    }
}

/// What a thread keeps from one function to the next: memory, not meaning.
#[derive(Default)]
pub struct Worker<'p> {
    store: Store,
    search: Search,
    scope: Scope<'p>,
    lists: Lists,
}

/// How a call is made: by a call statement, as the head of a hold, or by
/// `enter`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CallKind {
    Plain,
    Accessor,
    Enter,
    ResourceStep,
}

struct Cx<'a, 'p> {
    d: &'a Decls<'p>,
    sig: &'a Sig,
    st: &'a mut Store,
    search: &'a mut Search,
    scope: &'a Scope<'p>,
    lists: &'a Lists,
    function_lookups: Option<&'a mut Vec<Name>>,
    /// how many names the checker has made
    fresh: u32,
    /// states that left a loop by `break`, the earliest first
    breaks: Vec<(Name, Sym)>,
    /// states that went back to a loop's head by `continue`
    conts: Vec<(Name, Sym)>,
    /// the labels of the enclosing loops
    heads: Vec<Name>,
    /// the permissions the function holds by `&` or `&mut`
    borrowed: Vec<Name>,
    /// each parameter and permission parameter with the term for the value
    /// it came in with
    param_terms: Binds,
    // buffers of one call
    m: Binds,
    lb: Binds,
    muts: Vec<IPlace>,
    all: Vec<IPlace>,
    lr: Binds,
    later: Binds,
    names: Vec<Name>,
}

impl<'a, 'p> Cx<'a, 'p> {
    fn n(&self, x: Name) -> String {
        self.scope.show(&self.d.names, x)
    }

    fn ix_text(&self, i: IIx) -> String {
        match i {
            IIx::Loc(x) => self.n(x),
            IIx::Lit(n) => n.to_string(),
        }
    }

    fn root_text(&self, r: IRoot) -> String {
        match r {
            IRoot::Loc(x) => self.n(x),
            IRoot::Stat(x) => format!("static {}", self.n(x)),
        }
    }

    fn place(&self, p: IPlace) -> String {
        match p {
            IPlace::Loc(x) => self.n(x),
            IPlace::Field(x, f) => format!("{}.{}", self.n(x), self.n(f)),
            IPlace::Stat(x) => format!("static {}", self.n(x)),
            IPlace::Part(i) => {
                let Part { root, lo, hi } = self.lists.part(i);
                match hi {
                    None => format!("{}[{}]", self.root_text(root), self.ix_text(lo)),
                    Some(hi) => format!(
                        "{}[{}..{}]",
                        self.root_text(root),
                        self.ix_text(lo),
                        self.ix_text(hi)
                    ),
                }
            }
        }
    }

    fn term(&self, t: TermId) -> String {
        match self.st.node(t) {
            Node::Var(x) | Node::Const(x) => self.n(x),
            Node::Nat(n) => n.to_string(),
            Node::BigNat(i) => self.st.big_nat_text(i),
            Node::Bytes(i) => format!("{:?}", self.st.byte_string(i)),
            Node::Bool(b) => b.to_string(),
            Node::App(..) => {
                // an application is written with its head first
                let mut parts = Vec::new();
                let mut head = t;
                while let Node::App(f, a) = self.st.node(head) {
                    parts.push(self.term(a));
                    head = f;
                }
                parts.push(self.term(head));
                parts.reverse();
                format!("({})", parts.join(" "))
            }
        }
    }

    fn ty(&self, t: TyId) -> String {
        match self.st.ty_node(t) {
            TyNode::Param(n) => self.n(n),
            TyNode::Generic(n) => format!("{:?}", self.st.generic_type(n)),
            TyNode::Int(w) => format!("u{w}"),
            TyNode::SInt(w) => format!("i{w}"),
            TyNode::TargetInt(w, signed) => {
                format!("{}size ({} bits)", if signed { "i" } else { "u" }, w)
            }
            TyNode::Bool => "bool".to_string(),
            TyNode::Char => "char".to_string(),
            TyNode::Float(w) => format!("f{w}"),
            TyNode::Unit => "()".to_string(),
            TyNode::Ptr(u) => format!("Ptr<{}>", self.ty(u)),
            TyNode::Named(n) => self.n(n),
            TyNode::Indexed(n, is) => {
                let is: Vec<String> = self.st.terms(is).map(|i| self.term(i)).collect();
                format!("{}<{}>", self.n(n), is.join(", "))
            }
            TyNode::Perm(k, i) => format!("{}({})", self.n(k), self.term(i)),
            TyNode::Ref(k, false, u) => format!("Ref<{}, {}>", self.term(k), self.ty(u)),
            TyNode::Ref(k, true, u) => format!("RefMut<{}, {}>", self.term(k), self.ty(u)),
            TyNode::Array(u, n) => format!("[{}; {}]", self.ty(u), self.term(n)),
            TyNode::Slice(u) => format!("[{}]", self.ty(u)),
            TyNode::Str => "str".into(),
            TyNode::FnPtr(ps, r) => {
                let ps: Vec<String> = self
                    .st
                    .modes_tys(ps)
                    .map(|(m, t)| match m {
                        Mode::Val => self.ty(t),
                        Mode::Shr => format!("&{}", self.ty(t)),
                        Mode::Mut => format!("&mut {}", self.ty(t)),
                    })
                    .collect();
                format!("fn({}) -> {}", ps.join(", "), self.ty(r))
            }
            TyNode::ExternFn(ps, r) => {
                let ps: Vec<String> = self.st.tys(ps).map(|t| self.ty(t)).collect();
                format!("extern fn({}) -> {}", ps.join(", "), self.ty(r))
            }
        }
    }

    fn fresh(&mut self) -> Chk<TermId> {
        let name = Name::fresh(self.fresh).ok_or("the checker ran out of names")?;
        self.fresh += 1;
        Ok(self.st.var(name))
    }

    fn provable(&mut self, facts: &[TermId], p: TermId) -> bool {
        self.search.provable(self.st, &self.d.ops, facts, p)
    }

    #[inline(always)]
    fn param_mode(&self, x: Name) -> Option<Mode> {
        self.sig.params.iter().find(|p| p.name == x).map(|p| p.mode)
    }

    /// The mode a name is borrowed by: a parameter's, or a hold's.
    #[inline(always)]
    fn mode_of(&self, s: &Sym, x: Name) -> Option<Mode> {
        match self.param_mode(x) {
            Some(m) => Some(m),
            None if s.holds.is_empty() => None,
            None => s.hold_of(x).map(|h| h.mode),
        }
    }

    /// The mode the root of a place is borrowed by; a static is not.
    #[inline(always)]
    fn root_mode(&self, s: &Sym, p: IPlace) -> Option<Mode> {
        let x = match p {
            IPlace::Loc(x) | IPlace::Field(x, _) => x,
            _ => self.lists.local_root(p)?,
        };
        self.mode_of(s, x)
    }

    #[inline]
    fn local<'s>(&self, s: &'s Sym, x: Name) -> Chk<&'s Local> {
        s.find(x)
            .ok_or_else(|| format!("unknown local {}", self.n(x)))
    }

    fn perm(&self, s: &Sym, k: Name) -> Chk<TyId> {
        s.perm(k)
            .ok_or_else(|| format!("no permission {} in scope", self.n(k)))
    }

    fn add_perm(&self, s: &mut Sym, k: Name, t: TyId) -> Chk<()> {
        if s.perm(k).is_some() {
            return Err(format!("permission name {} is already in use", self.n(k)));
        }
        s.l.push((k, t));
        Ok(())
    }

    /// The term for the value of a permission or place that was never set:
    /// one of its own, as the model's `#token:k` and `#place:p` are.
    fn unset_state(&mut self, k: Key) -> TermId {
        let (kind, a, b) = match k {
            Key::Token(n) => (0, n.0, NONE),
            Key::Place(IPlace::Loc(x)) => (1, x.0, NONE),
            Key::Place(IPlace::Field(x, f)) => (2, x.0, f.0),
            Key::Place(IPlace::Stat(x)) => (3, x.0, NONE),
            Key::Place(IPlace::Part(i)) => (4, i.index(), NONE),
        };
        let kind = self.st.nat(kind);
        let a = self.st.nat(u64::from(a));
        let b = self.st.nat(u64::from(b));
        let t = self.st.mk2(STATE, kind, a);
        self.st.app(t, b)
    }

    fn state_term(&mut self, s: &Sym, k: Key) -> TermId {
        match s.state(k) {
            Some(t) => t,
            None => self.unset_state(k),
        }
    }

    fn perm_term(&mut self, s: &Sym, k: Name) -> TermId {
        self.state_term(s, Key::Token(k))
    }

    fn struct_of(&self, t: TyId) -> Chk<&'a StructD> {
        match self.st.decl_name(t) {
            Some(n) => {
                let d = self
                    .d
                    .struct_(n)
                    .ok_or_else(|| format!("{} is not a struct", self.n(n)))?;
                if d.representation != crate::syntax::StructRepresentation::Ordinary {
                    return Err(format!("{} has a sealed runtime representation", self.n(n)));
                }
                Ok(d)
            }
            None => Err("not a struct type".to_string()),
        }
    }

    fn scoped_ty(&mut self, s: &Sym, ty: TyId) -> TyId {
        if s.holds.is_empty() {
            ty
        } else {
            self.st.subst_idx(ty, &mut |name| s.logical(name))
        }
    }

    fn is_copy(&self, t: TyId) -> bool {
        self.d.is_copy(self.st, t)
    }

    fn is_plain(&self, t: TyId) -> bool {
        self.d.is_plain(self.st, t)
    }

    fn is_linear_struct(&self, t: TyId) -> bool {
        self.d.any_linear
            && self
                .st
                .decl_name(t)
                .and_then(|n| self.d.struct_(n))
                .is_some_and(|d| d.linear)
    }

    fn proj(&mut self, t: TermId, field: Name) -> Chk<TermId> {
        let p = self
            .d
            .proj(field)
            .ok_or_else(|| format!("no struct declares a field {}", self.n(field)))?;
        Ok(self.st.proj(t, p))
    }

    fn alive(&mut self, k: TermId) -> TyId {
        self.st.ty(TyNode::Perm(ALIVE, k))
    }

    fn static_of(&self, x: Name) -> Chk<&'a StaticD> {
        let d = self
            .d
            .static_(x)
            .ok_or_else(|| format!("unknown static {}", self.n(x)))?;
        if d.is_mut {
            return Err(format!(
                "static mut {} is not a place: its storage is reached through acquire",
                self.n(x)
            ));
        }
        Ok(d)
    }

    fn static_whole(&mut self, x: Name) -> Chk<(TyId, TermId)> {
        let d = self.static_of(x)?;
        let ty = self.st.import_ty(&self.d.store, d.ty);
        let init = self.st.import(&self.d.store, d.init, &mut |_| None);
        Ok((ty, init))
    }

    fn field_ty(&mut self, struct_ty: TyId, x: Name, f: Name) -> Chk<TyId> {
        let decl = self.struct_of(struct_ty)?;
        let (_, ft) = decl
            .fields
            .iter()
            .find(|(g, _)| *g == f)
            .ok_or_else(|| format!("no field {} in {}", self.n(f), self.n(x)))?;
        let indices = self.shape_args(struct_ty, &decl.slots)?;
        Ok(self.import_shape_ty(*ft, &indices))
    }

    fn shape_args(&self, ty: TyId, slots: &[Name]) -> Chk<Binds> {
        if slots.is_empty() {
            return Ok(Binds::new());
        }
        let TyNode::Indexed(_, indices) = self.st.ty_node(ty) else {
            return Err("indexed aggregate is missing its logical arguments".into());
        };
        if self.st.words(indices).len() != slots.len() {
            return Err("indexed aggregate has the wrong number of logical arguments".into());
        }
        Ok(slots.iter().copied().zip(self.st.terms(indices)).collect())
    }

    fn import_shape_ty(&mut self, ty: G<TyId>, indices: &Binds) -> TyId {
        if indices.is_empty() {
            self.st.import_ty(&self.d.store, ty)
        } else {
            self.st
                .import_ty_with(&self.d.store, ty, &mut |x| find(indices, x))
        }
    }

    fn root_ty(&mut self, s: &Sym, r: IRoot) -> Chk<TyId> {
        match r {
            IRoot::Loc(x) => Ok(self.local(s, x)?.ty),
            IRoot::Stat(x) => Ok(self.static_whole(x)?.0),
        }
    }

    fn elem_ty(&self, t: TyId) -> Chk<TyId> {
        match self.st.ty_node(t) {
            TyNode::Array(u, _) | TyNode::Slice(u) => Ok(u),
            _ => Err("an element of a value that is not an array or a slice".into()),
        }
    }

    fn place_ty(&mut self, s: &Sym, p: IPlace) -> Chk<TyId> {
        match p {
            IPlace::Loc(x) => Ok(self.local(s, x)?.ty),
            IPlace::Field(x, f) => {
                let t = self.local(s, x)?.ty;
                self.field_ty(t, x, f)
            }
            IPlace::Stat(x) => Ok(self.static_whole(x)?.0),
            IPlace::Part(i) => {
                let part = self.lists.part(i);
                let rt = self.root_ty(s, part.root)?;
                let e = self.elem_ty(rt)?;
                Ok(match part.hi {
                    None => e,
                    Some(_) => self.st.ty(TyNode::Slice(e)),
                })
            }
        }
    }

    /// The term an index stands for: a whole integer local, or a literal.
    fn ix_term(&mut self, s: &Sym, i: IIx) -> Chk<TermId> {
        match i {
            IIx::Lit(n) => Ok(self.st.nat(n)),
            IIx::Loc(y) => {
                let l = self.local(s, y)?;
                if !matches!(
                    self.st.ty_node(l.ty),
                    TyNode::Int(32) | TyNode::TargetInt(32 | 64, false)
                ) {
                    return Err(format!("the index {} is not an integer", self.n(y)));
                }
                l.c.whole()
                    .ok_or_else(|| format!("the index {} is not whole", self.n(y)))
            }
        }
    }

    fn hold_place(
        &mut self,
        s: &mut Sym,
        name: Name,
        mode: Mode,
        place: IPlace,
        payload: Option<(Name, usize)>,
    ) -> Chk<()> {
        let keeps = vec![(place, mode)];
        let indices = self.capture_indices(s, &keeps)?;
        s.holds.push(Hold {
            name,
            mode,
            keeps,
            indices,
            path: payload.is_none().then_some(place),
            payload,
            permissions: Vec::new(),
            finals: Vec::new(),
            entered: false,
            mutable_loan: false,
            token: None,
            logical_results: Vec::new(),
        });
        Ok(())
    }

    fn capture_indices(&mut self, s: &Sym, keeps: &[(IPlace, Mode)]) -> Chk<Vec<(Name, TermId)>> {
        let mut indices = Vec::new();
        for &(place, _) in keeps {
            if let IPlace::Part(id) = place {
                let part = self.lists.part(id);
                for ix in std::iter::once(part.lo).chain(part.hi) {
                    if let IIx::Loc(name) = ix
                        && !indices.iter().any(|(n, _)| *n == name)
                    {
                        indices.push((name, self.ix_term(s, ix)?));
                    }
                }
            }
        }
        Ok(indices)
    }

    fn place_index(
        &mut self,
        s: &Sym,
        ix: IIx,
        captured: Option<&[(Name, TermId)]>,
    ) -> Chk<TermId> {
        match (ix, captured) {
            (IIx::Loc(x), Some(indices)) => indices
                .iter()
                .find(|(n, _)| *n == x)
                .map(|(_, value)| *value)
                .ok_or_else(|| format!("index {} missing from captured hold", self.n(x))),
            _ => self.ix_term(s, ix),
        }
    }

    /// The length of an array or slice whose content is `t`.
    fn len_term(&mut self, ty: TyId, t: TermId) -> Chk<TermId> {
        match self.st.ty_node(ty) {
            TyNode::Array(_, n) => Ok(n),
            TyNode::Slice(_) | TyNode::Str => {
                let len = self.st.konst(LEN);
                Ok(self.st.app(len, t))
            }
            _ => Err("the length of a value that is not an array or a slice".into()),
        }
    }

    fn whole_root(&mut self, s: &Sym, r: IRoot) -> Chk<(TyId, TermId)> {
        match r {
            IRoot::Loc(x) => {
                let l = self.local(s, x)?;
                match l.c.whole() {
                    Some(t) => Ok((l.ty, t)),
                    None => Err(format!("{} is not whole", self.n(x))),
                }
            }
            IRoot::Stat(x) => self.static_whole(x),
        }
    }

    /// core.check.element: the bound of an element or range place. Returns
    /// the content of the place and of its root.
    fn part_term(&mut self, s: &Sym, part: Part) -> Chk<(TermId, TermId)> {
        let (ty, t) = self.whole_root(s, part.root)?;
        let lo = self.ix_term(s, part.lo)?;
        let n = self.len_term(ty, t)?;
        match part.hi {
            None => {
                let goal = self.st.mk2(LT, lo, n);
                if !self.provable(&s.facts, goal) {
                    return Err(format!(
                        "cannot prove the index {} of {} is in bounds: {} < {}",
                        self.term(lo),
                        self.root_text(part.root),
                        self.term(lo),
                        self.term(n)
                    ));
                }
                Ok((self.st.mk2(crate::intern::INDEX, t, lo), t))
            }
            Some(hi) => {
                let hi = self.ix_term(s, hi)?;
                let a = self.st.mk2(LE, lo, hi);
                let b = self.st.mk2(LE, hi, n);
                if !(self.provable(&s.facts, a) && self.provable(&s.facts, b)) {
                    return Err(format!(
                        "cannot prove the range {}..{} of {} is in bounds",
                        self.term(lo),
                        self.term(hi),
                        self.root_text(part.root)
                    ));
                }
                let sl = self.st.konst(SLICE);
                let x = self.st.app(sl, t);
                let x = self.st.app(x, lo);
                Ok((self.st.app(x, hi), t))
            }
        }
    }

    /// The content of a place, for reading. A field of a whole struct reads
    /// as a projection of the struct's term; an element of a whole array as
    /// its index.
    fn read_fc(&mut self, s: &Sym, p: IPlace) -> Chk<FC> {
        match p {
            IPlace::Loc(x) => match &self.local(s, x)?.c {
                Content::Flat(fc) => Ok(*fc),
                Content::Opened(_) => Err(format!("{} is open", self.n(x))),
            },
            IPlace::Field(x, f) => match &self.local(s, x)?.c {
                Content::Flat(FC::Whole(t)) => {
                    let t = *t;
                    Ok(FC::Whole(self.proj(t, f)?))
                }
                Content::Flat(FC::Moved) => Ok(FC::Moved),
                Content::Flat(FC::Held(_)) => Err(format!("{} is not a struct", self.n(x))),
                Content::Opened(fs) => fs
                    .iter()
                    .find(|(g, _)| *g == f)
                    .map(|(_, c)| *c)
                    .ok_or_else(|| format!("no field {} in {}", self.n(f), self.n(x))),
            },
            IPlace::Stat(x) => Ok(FC::Whole(self.static_whole(x)?.1)),
            IPlace::Part(i) => {
                let part = self.lists.part(i);
                Ok(FC::Whole(self.part_term(s, part)?.0))
            }
        }
    }

    /// The content of a place that is about to be changed: a field of a
    /// whole struct must be opened first, and an element, a range and a
    /// static are never moved.
    #[inline]
    fn own_fc(&mut self, s: &Sym, p: IPlace) -> Chk<FC> {
        match p {
            IPlace::Loc(_) => self.read_fc(s, p),
            IPlace::Field(x, f) => {
                if self.local(s, x)?.c.whole().is_some() {
                    return Err(self.whole(x, f));
                }
                self.read_fc(s, p)
            }
            IPlace::Stat(x) => Err(format!("static {} is never moved or written", self.n(x))),
            IPlace::Part(_) => Err(format!(
                "an element or range, {}, is never moved, assigned, taken from or put into",
                self.place(p)
            )),
        }
    }

    fn whole(&self, x: Name, f: Name) -> String {
        let x = self.n(x);
        format!("{x} is whole: unpack it before changing {x}.{}", self.n(f))
    }

    /// Replace the content of a place. A moved-out struct local is treated
    /// as open with every field moved-out.
    fn set_fc(&mut self, s: &mut Sym, p: IPlace, c: FC) -> Chk<()> {
        match p {
            IPlace::Loc(x) => s.set_local(x, Content::Flat(c)),
            IPlace::Field(x, f) => {
                let local = self.local(s, x)?;
                let mut fs = match &local.c {
                    Content::Opened(fs) => fs.clone(),
                    Content::Flat(FC::Moved) => self
                        .struct_of(local.ty)?
                        .fields
                        .iter()
                        .map(|(g, _)| (*g, FC::Moved))
                        .collect(),
                    _ => return Err(self.whole(x, f)),
                };
                if !fs.iter().any(|(g, _)| *g == f) {
                    return Err(format!("no field {} in {}", self.n(f), self.n(x)));
                }
                for (g, d) in &mut fs {
                    if *g == f {
                        *d = c;
                    }
                }
                s.set_local(x, Content::Opened(fs));
            }
            _ => {
                return Err(format!(
                    "{} is never the target of an assignment",
                    self.place(p)
                ));
            }
        }
        Ok(())
    }

    /// core.check.call.part: after a part of a place is passed by `&mut`, or
    /// released from a hold of mode `&mut`, its content is `v`. A field of a
    /// whole struct, an element and a range update the whole's term.
    fn update_part(
        &mut self,
        s: &mut Sym,
        p: IPlace,
        v: TermId,
        captured: Option<&[(Name, TermId)]>,
    ) -> Chk<()> {
        match p {
            IPlace::Loc(x) => {
                let local = self.local(s, x)?;
                // A mutable borrow keeps its extent (core.ctx.unsized).
                if self.st.is_unsized(local.ty)
                    && let Some(old) = local.c.whole()
                {
                    let before = self.len_term(local.ty, old)?;
                    let after = self.len_term(local.ty, v)?;
                    s.facts.push(self.st.mk2(EQ, after, before));
                }
                s.set_local(x, Content::Flat(FC::Whole(v)));
                Ok(())
            }
            IPlace::Field(x, f) => {
                let local = self.local(s, x)?;
                let Some(t) = local.c.whole() else {
                    return self.set_fc(s, p, FC::Whole(v));
                };
                let ty = local.ty;
                let decl = self.struct_of(ty)?;
                let store = &self.d.store;
                if decl.fields.iter().any(|(_, ft)| store.ty_mentions(ft.0, f))
                    || decl.invariants.iter().any(|q| store.mentions(q.0, f))
                {
                    return Err(format!(
                        "{}.{} is mentioned by another field's type: unpack {} first",
                        self.n(x),
                        self.n(f),
                        self.n(x)
                    ));
                }
                let set = self
                    .d
                    .set(f)
                    .ok_or_else(|| format!("no struct declares a field {}", self.n(f)))?;
                let t = self.st.mk2(set, t, v);
                s.set_local(x, Content::Flat(FC::Whole(t)));
                Ok(())
            }
            IPlace::Part(i) => {
                let part = self.lists.part(i);
                let IRoot::Loc(x) = part.root else {
                    return Err(format!("{} is never changed", self.place(p)));
                };
                let (_, t) = self.whole_root(s, part.root)?;
                let lo = self.place_index(s, part.lo, captured)?;
                let t = match part.hi {
                    None => {
                        let u = self.st.konst(UPDATE);
                        let u = self.st.app(u, t);
                        let u = self.st.app(u, lo);
                        self.st.app(u, v)
                    }
                    Some(hi) => {
                        let hi = self.place_index(s, hi, captured)?;
                        let u = self.st.konst(SPLICE);
                        let u = self.st.app(u, t);
                        let u = self.st.app(u, lo);
                        let u = self.st.app(u, hi);
                        self.st.app(u, v)
                    }
                };
                s.set_local(x, Content::Flat(FC::Whole(t)));
                Ok(())
            }
            IPlace::Stat(_) => Err(format!("{} is never changed", self.place(p))),
        }
    }

    /// core.check.apart: whether two places may share storage, given what is
    /// known.
    fn overlaps(
        &mut self,
        s: &Sym,
        p: IPlace,
        q: IPlace,
        captured: Option<&[(Name, TermId)]>,
    ) -> bool {
        if self.lists.root(p) != self.lists.root(q) {
            return false;
        }
        match (p, q) {
            (IPlace::Field(_, f), IPlace::Field(_, g)) => f == g,
            (IPlace::Part(a), IPlace::Part(b)) => {
                let (a, b) = (self.lists.part(a), self.lists.part(b));
                let a_lo = self.ix_term(s, a.lo).ok();
                let b_lo = self.place_index(s, b.lo, captured).ok();
                let a_hi = a.hi.map(|hi| self.ix_term(s, hi).ok());
                let b_hi = b.hi.map(|hi| self.place_index(s, hi, captured).ok());
                match (a_hi, b_hi) {
                    (None, None) => !self.proved2(s, NE, a_lo, b_lo),
                    (None, Some(hi)) => {
                        !(self.proved2(s, LT, a_lo, b_lo) || self.proved2(s, LE, hi, a_lo))
                    }
                    (Some(hi), None) => {
                        !(self.proved2(s, LT, b_lo, a_lo) || self.proved2(s, LE, hi, b_lo))
                    }
                    (Some(h1), Some(h2)) => {
                        !(self.proved2(s, LE, h1, b_lo) || self.proved2(s, LE, h2, a_lo))
                    }
                }
            }
            _ => true,
        }
    }

    /// Whether `op i j` is proved of two indices; not if either is not one.
    fn proved2(&mut self, s: &Sym, op: Name, i: Option<TermId>, j: Option<TermId>) -> bool {
        match (i, j) {
            (Some(a), Some(b)) => {
                let goal = self.st.mk2(op, a, b);
                self.provable(&s.facts, goal)
            }
            _ => false,
        }
    }

    /// core.check.hold, and lending: a use of `q` against a hold in force,
    /// and of a lent local. A lent local may be read if lent shared, and
    /// nothing else.
    #[inline(always)]
    fn hold_check(&mut self, s: &Sym, q: IPlace, reading: bool) -> Chk<()> {
        if s.holds.is_empty() && s.lent.is_empty() {
            return Ok(());
        }
        self.hold_check_slow(s, q, reading)
    }

    #[inline(never)]
    fn hold_check_slow(&mut self, s: &Sym, q: IPlace, reading: bool) -> Chk<()> {
        if let IPlace::Part(id) = q {
            let part = self.lists.part(id);
            for ix in std::iter::once(part.lo).chain(part.hi) {
                if let IIx::Loc(x) = ix {
                    self.holds_check(s, IPlace::Loc(x), true)?;
                    self.lent_check(s, x, true)?;
                }
            }
        }
        self.holds_check(s, q, reading)?;
        match self.lists.local_root(q) {
            Some(x) => self.lent_check(s, x, reading),
            None => Ok(()),
        }
    }

    /// core.check.hold: a use of `q` against a hold in force. A read is
    /// allowed against a hold of mode `&`.
    fn holds_check(&mut self, s: &Sym, q: IPlace, reading: bool) -> Chk<()> {
        for h in &s.holds {
            if h.mutable_loan && self.lists.local_root(q) == Some(h.name) {
                return Err(format!(
                    "{} may only be used by the exit of its mutable lending scope",
                    self.n(h.name)
                ));
            }
            for &(p, m) in &h.keeps {
                if self.overlaps(s, q, p, Some(&h.indices)) {
                    if m == Mode::Mut {
                        return Err(format!(
                            "{} is held by &mut while {} lasts, and is used only through {}",
                            self.place(q),
                            self.n(h.name),
                            self.n(h.name)
                        ));
                    } else if !reading {
                        return Err(format!(
                            "{} is held by & while {} lasts, and is only read",
                            self.place(q),
                            self.n(h.name)
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn lent_check(&self, s: &Sym, x: Name, reading: bool) -> Chk<()> {
        match s.lent_of(x) {
            Some((_, exclusive)) if !(reading && !exclusive) => Err(format!(
                "{} is lent for a lifetime and cannot be used this way until it ends",
                self.n(x)
            )),
            _ => Ok(()),
        }
    }

    fn permission_access(&self, s: &Sym, k: Name, mode: Mode) -> Chk<()> {
        if s.holds.iter().any(|h| {
            h.permissions
                .iter()
                .any(|&(n, m)| n == k && (m != Mode::Shr || mode != Mode::Shr))
        }) {
            Err(format!(
                "permission {} is kept by an accessor hold",
                self.n(k)
            ))
        } else {
            Ok(())
        }
    }

    #[inline]
    fn lookup_function(&mut self, f: Name) -> Option<&'a Sig> {
        if let Some(lookups) = &mut self.function_lookups {
            lookups.push(f);
        }
        self.d.fn_(f)
    }

    #[inline]
    fn sig_of(&mut self, f: Name) -> Chk<&'a Sig> {
        self.lookup_function(f)
            .ok_or_else(|| format!("unknown function {}", self.n(f)))
    }

    /// core.check.move and core.check.copy. Returns the value's term and
    /// type.
    fn eval_op(&mut self, s: &mut Sym, o: IOperand) -> Chk<(TermId, TyId)> {
        match o {
            IOperand::UnpreparedGeneric => {
                Err("generic function entry has no checked instance".into())
            }
            IOperand::Nat(n) => {
                if n > u64::from(u32::MAX) {
                    return Err("runtime integer literal is outside u32".to_string());
                }
                Ok((self.st.nat(n), TY_U32))
            }
            IOperand::Int(t, ty) => Ok((t, ty)),
            IOperand::BadInt(true) => Err("invalid resolved integer literal".into()),
            IOperand::BadInt(false) => Err("integer literal is outside its resolved type".into()),
            IOperand::InvalidChar => Err("character literal is not a Unicode scalar value".into()),
            IOperand::Bool(b) => Ok((self.st.boolean(b), TY_BOOL)),
            IOperand::Unit => Ok((self.st.konst(UNIT), TY_UNIT)),
            IOperand::FnAddr(f) => {
                // core.check.fn-address
                let d = self.sig_of(f)?;
                if d.has_contract() {
                    return Err(format!(
                        "the address of {}: a function pointer is taken only of a function with no contract and no logical parameter",
                        self.n(f)
                    ));
                }
                if d.exit.is_some() || d.is_exit {
                    return Err(format!("the address of {}, a function of Scope", self.n(f)));
                }
                let ret = self.st.import_ty(&self.d.store, d.ret);
                let ty = if d.internal {
                    let ps: Vec<(Mode, TyId)> = d
                        .params
                        .iter()
                        .map(|p| (p.mode, self.st.import_ty(&self.d.store, p.ty)))
                        .collect();
                    let ps = self.st.mode_ty_list(&ps);
                    self.st.ty(TyNode::FnPtr(ps, ret))
                } else {
                    let ps: Vec<TyId> = d
                        .params
                        .iter()
                        .map(|p| self.st.import_ty(&self.d.store, p.ty))
                        .collect();
                    let ps = self.st.ty_list(&ps);
                    self.st.ty(TyNode::ExternFn(ps, ret))
                };
                let head = self.st.konst(FN);
                let name = self.st.konst(f);
                Ok((self.st.app(head, name), ty))
            }
            IOperand::Copy(p) => {
                let ty = self.place_ty(s, p)?;
                if !self.is_copy(ty) {
                    return Err("copy of a place whose type is not Copy".to_string());
                }
                self.hold_check(s, p, true)?;
                match self.read_fc(s, p)? {
                    FC::Whole(t) => Ok((t, ty)),
                    _ => Err(format!(
                        "copy of a place that is not whole: {}",
                        self.place(p)
                    )),
                }
            }
            IOperand::Move(p) => {
                let ty = self.place_ty(s, p)?;
                if self.st.is_perm(ty) {
                    return Err("a permission place is not moved; use take".to_string());
                }
                if self.st.is_unsized(ty) {
                    return Err("a place of an unsized type is not moved".to_string());
                }
                if self.root_mode(s, p) == Some(Mode::Shr) {
                    return Err(format!("move out of a place held by &: {}", self.place(p)));
                }
                self.hold_check(s, p, false)?;
                match self.own_fc(s, p)? {
                    FC::Whole(t) => {
                        self.set_fc(s, p, FC::Moved)?;
                        Ok((t, ty))
                    }
                    _ => Err(format!(
                        "use of a place that is not whole: {}",
                        self.place(p)
                    )),
                }
            }
        }
    }

    /// One runtime argument of a call, for the parameter `name` of mode
    /// `mode` and type `want`; `fin` names what a `&mut` argument goes out
    /// with. Adds to `m`, `muts` and `all`.
    #[allow(clippy::too_many_arguments)]
    #[inline]
    fn pass_arg(
        &mut self,
        s: &mut Sym,
        lps: &[Name],
        name: Name,
        fin: Name,
        mode: Mode,
        want: TyId,
        arg: IArg,
        exit_anchor: Option<Name>,
    ) -> Chk<()> {
        let wrong = |cx: &Self| format!("argument for {} has the wrong type", cx.n(name));
        match arg {
            IArg::Val(o) => {
                if mode != Mode::Val {
                    return Err(format!("argument for {} must be borrowed", self.n(name)));
                }
                let (t, ty) = self.eval_op(s, o)?;
                // a logical parameter of the callee is bound by the type of a
                // value passed
                if !self.st.match_ty(want, lps, ty, &mut self.m) {
                    return Err(wrong(self));
                }
                self.m.push((name, t));
            }
            IArg::Shr(p) => {
                if mode != Mode::Shr {
                    return Err(format!("argument for {} is not taken by &", self.n(name)));
                }
                let ty = self.place_ty(s, p)?;
                if !self.st.match_ty(want, lps, ty, &mut self.m) {
                    return Err(wrong(self));
                }
                if !matches!(p, IPlace::Loc(x) if Some(x) == exit_anchor) {
                    self.hold_check(s, p, true)?;
                }
                match self.read_fc(s, p)? {
                    FC::Whole(t) => {
                        self.m.push((name, t));
                        self.all.push(p);
                    }
                    _ => return Err(format!("&{}: the place is not whole", self.place(p))),
                }
            }
            IArg::Mut(p) => {
                if mode != Mode::Mut {
                    return Err(format!(
                        "argument for {} is not taken by &mut",
                        self.n(name)
                    ));
                }
                if self.root_mode(s, p) == Some(Mode::Shr) {
                    return Err("&mut of a place held by &".to_string());
                }
                let ty = self.place_ty(s, p)?;
                if !self.st.match_ty(want, lps, ty, &mut self.m) {
                    return Err(wrong(self));
                }
                self.hold_check(s, p, false)?;
                match self.read_fc(s, p)? {
                    FC::Whole(t) => {
                        let v = self.fresh()?;
                        self.update_part(s, p, v, None)?;
                        self.m.push((name, t));
                        self.m.push((fin, v));
                        self.muts.push(p);
                        self.all.push(p);
                    }
                    _ => {
                        return Err(format!("&mut {}: the place is not whole", self.place(p)));
                    }
                }
            }
        }
        Ok(())
    }

    /// The runtime arguments of a call. Fills `m` with the callee's
    /// parameters, and `muts` and `all` with the places borrowed.
    fn pass_args(
        &mut self,
        s: &mut Sym,
        callee: &Sig,
        args: &[IArg],
        exit_anchor: Option<Name>,
    ) -> Chk<()> {
        if callee.params.len() != args.len() {
            return Err("wrong number of arguments".to_string());
        }
        self.m.clear();
        self.muts.clear();
        self.all.clear();
        for (pm, &arg) in callee.params.iter().zip(args) {
            let want = if s.holds.is_empty() {
                self.st.import_ty(&self.d.store, pm.ty)
            } else {
                self.st.import_ty_with(&self.d.store, pm.ty, &mut |name| {
                    if callee.lparams.contains(&name) {
                        None
                    } else {
                        s.logical(name)
                    }
                })
            };
            self.pass_arg(
                s,
                &callee.lparams,
                pm.name,
                pm.fin,
                pm.mode,
                want,
                arg,
                exit_anchor,
            )?;
        }
        Ok(())
    }

    /// No place passed by `&mut` overlaps another argument.
    fn no_overlap(&mut self, s: &Sym) -> bool {
        if self.muts.is_empty() {
            return true;
        }
        let (muts, all) = (
            std::mem::take(&mut self.muts),
            std::mem::take(&mut self.all),
        );
        let mut ok = true;
        for &p in &muts {
            let mut n = 0;
            for &q in &all {
                if self.overlaps(s, p, q, None) {
                    n += 1;
                }
            }
            if n > 1 {
                ok = false;
                break;
            }
        }
        self.muts = muts;
        self.all = all;
        ok
    }

    /// Pass the permission arguments of a call or step. The callee's logical
    /// parameters are found by matching the needed types against the types
    /// held; their values go to `lb`. A pinned token is passed by value only
    /// where `allow` names it.
    fn pass_perms(
        &mut self,
        s: &mut Sym,
        callee: &Sig,
        largs: &[(Name, Mode)],
        allow: Option<Name>,
    ) -> Chk<()> {
        if callee.needs.len() != largs.len() {
            return Err("wrong number of permission arguments".to_string());
        }
        self.lb.clear();
        for (pp, &(k, mode)) in callee.needs.iter().zip(largs) {
            let m = &self.m;
            let want = self.st.import_ty_idx(&self.d.store, pp.ty, &mut |x| {
                find(m, x).or_else(|| {
                    if callee.lparams.contains(&x) {
                        None
                    } else {
                        s.logical(x)
                    }
                })
            });
            if mode != pp.mode {
                return Err(format!(
                    "permission {} is passed in the wrong mode",
                    self.n(k)
                ));
            }
            if mode == Mode::Mut
                && self
                    .sig
                    .needs
                    .iter()
                    .any(|p| p.name == k && p.mode == Mode::Shr)
            {
                return Err(format!("permission {} is borrowed by &", self.n(k)));
            }
            self.permission_access(s, k, mode)?;
            let have = self.perm(s, k)?;
            if !self.st.match_ty(want, &callee.lparams, have, &mut self.lb) {
                return Err(format!(
                    "permission {} has type {}, but {} is needed",
                    self.n(k),
                    self.ty(have),
                    self.ty(want)
                ));
            }
            if mode == Mode::Val {
                if self.borrowed.contains(&k) {
                    return Err(format!(
                        "permission {} is borrowed and cannot be given away",
                        self.n(k)
                    ));
                }
                if let Some(h) = s.pinned(k)
                    && allow != Some(k)
                {
                    return Err(format!(
                        "{} is the token of the scope entered on {}, and is passed by value only to its exit",
                        self.n(k),
                        self.n(h.name)
                    ));
                }
            }
            // the permission's value, where the callee's contract can name it
            if pp.named {
                let v = self.perm_term(s, k);
                self.lb.push((pp.name, v));
            }
            if mode == Mode::Val {
                s.remove_perm(k);
            }
        }
        Ok(())
    }

    /// core.check.call. Returns the result's term and type, and for an
    /// accessor the facts of its contract that mention a `final` value.
    fn check_call(
        &mut self,
        s: &mut Sym,
        f: Name,
        args: &[IArg],
        largs: &[(Name, Mode)],
        binds: &[Name],
        kind: CallKind,
    ) -> Chk<(TermId, TyId, Vec<TermId>)> {
        let callee = self.sig_of(f)?;
        if callee.requires_certificate && !self.sig.checks_requirements {
            return Err("call requires a checked typed requirement certificate".into());
        }
        if callee.resource_step != (kind == CallKind::ResourceStep) {
            return Err("an erased resource step must call a resource-step declaration".into());
        }
        if callee.exit.is_some() && kind != CallKind::Enter {
            return Err(format!(
                "{} implements Scope::enter and is called only by enter",
                self.n(f)
            ));
        }
        if kind == CallKind::Accessor && callee.ret_mode == Mode::Val {
            return Err(format!(
                "{} is not an accessor; a hold is of a place or an accessor call",
                self.n(f)
            ));
        }
        if kind != CallKind::Accessor && callee.ret_mode != Mode::Val {
            return Err(format!(
                "{} is an accessor and is called only as the head of a hold",
                self.n(f)
            ));
        }
        // core.check.enter.token: `exit` takes the token pinned to the place
        // it is called on
        let allow = if callee.is_exit {
            let [IArg::Shr(IPlace::Loc(x))] = args else {
                return Err(format!(
                    "{} implements Scope::exit and is called only on a held place",
                    self.n(f)
                ));
            };
            match s.hold_of(*x).and_then(|h| h.token) {
                Some((k, ex)) => {
                    if ex != f {
                        return Err(format!(
                            "{} is not the exit of the scope entered on {}",
                            self.n(f),
                            self.n(*x)
                        ));
                    }
                    Some(k)
                }
                None => {
                    return Err(format!(
                        "{} implements Scope::exit and is called only on a place whose scope was entered",
                        self.n(f)
                    ));
                }
            }
        } else {
            None
        };
        let exit_anchor = match (callee.intrinsic, allow, args) {
            (Some(crate::Intrinsic::EndMutableLifetime), Some(_), [IArg::Shr(IPlace::Loc(x))]) => {
                Some(*x)
            }
            _ => None,
        };
        self.pass_args(s, callee, args, exit_anchor)?;
        if !self.no_overlap(s) {
            return Err(format!(
                "call of {}: a place passed by &mut overlaps another argument",
                self.n(f)
            ));
        }
        if largs.iter().enumerate().any(|(i, &(k, mode))| {
            mode != Mode::Shr
                && largs
                    .iter()
                    .enumerate()
                    .any(|(j, &(n, _))| j != i && n == k)
        }) {
            return Err("an exclusive permission argument aliases another argument".into());
        }
        if callee.needs.is_empty() && largs.is_empty() {
            self.lb.clear();
        } else {
            self.pass_perms(s, callee, largs, allow)?;
        }
        let (lb, m) = (&self.lb, &self.m);
        if !callee
            .lparams
            .iter()
            .all(|x| find(lb, *x).is_some() || find(m, *x).is_some())
        {
            return Err(format!(
                "call of {}: a logical parameter is not determined by the arguments passed",
                self.n(f)
            ));
        }
        // each logical result is a fresh variable
        self.lr.clear();
        for &x in &callee.lresults {
            let v = self.fresh()?;
            self.lr.push((x, v));
        }
        let d = self.d;
        for p in &callee.needs_p {
            let (lr, lb, m) = (&self.lr, &self.lb, &self.m);
            let goal = self.st.import(&d.store, *p, &mut |x| {
                find(lr, x)
                    .or_else(|| find(lb, x))
                    .or_else(|| find(m, x))
                    .or_else(|| s.logical(x))
            });
            if !self.provable(&s.facts, goal) {
                return Err(format!(
                    "call of {}: cannot prove {}",
                    self.n(f),
                    self.term(goal)
                ));
            }
        }
        let r = self.fresh()?;
        if callee.gives.len() != binds.len() {
            return Err("wrong number of names for the permissions a call gives".to_string());
        }
        for (&(_, t), &b) in callee.gives.iter().zip(binds) {
            let (lr, lb, m) = (&self.lr, &self.lb, &self.m);
            let t = self.st.import_ty_idx(&d.store, t, &mut |x| {
                if x == RESULT {
                    Some(r)
                } else {
                    find(lr, x)
                        .or_else(|| find(lb, x))
                        .or_else(|| find(m, x))
                        .or_else(|| s.logical(x))
                }
            });
            self.add_perm(s, b, t)?;
        }
        // what a permission passed by `&mut` and one given go out with
        self.later.clear();
        for (pm, &(k, _)) in callee
            .needs
            .iter()
            .zip(largs)
            .filter(|(_, (_, m))| *m == Mode::Mut)
        {
            let v = self.fresh()?;
            s.set_state(Key::Token(k), v);
            self.later.push((pm.fin, v));
        }
        for (&(n, _), &k) in callee.gives.iter().zip(binds) {
            let v = self.fresh()?;
            s.set_state(Key::Token(k), v);
            self.later.push((n, v));
        }
        let mut finals = Vec::new();
        for (p, &has_final) in callee.gives_p.iter().zip(&callee.gives_p_final) {
            let (lr, lb, m, later) = (&self.lr, &self.lb, &self.m, &self.later);
            let fact = self.st.import(&d.store, *p, &mut |x| {
                if let Some(v) = find(later, x) {
                    return Some(v);
                }
                if x == RESULT {
                    Some(r)
                } else {
                    find(lr, x)
                        .or_else(|| find(lb, x))
                        .or_else(|| find(m, x))
                        .or_else(|| s.logical(x))
                }
            });
            if kind == CallKind::Accessor && has_final {
                finals.push(fact);
            } else {
                s.facts.push(fact);
            }
        }
        let (lr, lb, m) = (&self.lr, &self.lb, &self.m);
        let ret = self.st.import_ty_keys(&d.store, callee.ret, &mut |x| {
            if x == RESULT {
                Some(r)
            } else {
                find(lr, x)
                    .or_else(|| find(lb, x))
                    .or_else(|| find(m, x))
                    .or_else(|| s.logical(x))
            }
        });
        Ok((r, ret, finals))
    }

    /// Operands against the types they must have, one for one.
    fn check_operands(
        &mut self,
        s: &mut Sym,
        mut tys: impl ExactSizeIterator<Item = G<TyId>>,
        ops: impl ExactSizeIterator<Item = IOperand>,
        indices: &Binds,
    ) -> Chk<()> {
        let wrong_number = tys.len() != ops.len();
        for o in ops {
            let Some(want) = tys.next() else {
                return Err("wrong number of operands".to_string());
            };
            let (_, ty) = self.eval_op(s, o)?;
            if ty != self.import_shape_ty(want, indices) {
                return Err("operand has the wrong type".to_string());
            }
        }
        if wrong_number {
            return Err("wrong number of operands".to_string());
        }
        Ok(())
    }

    fn float_bits(&mut self, op: crate::UnaryOp, value: TermId, ty: TyId) -> Chk<(TermId, TyId)> {
        use crate::intern::{BITS_32, BITS_64, FLOAT_32, FLOAT_64};
        let from = op == crate::UnaryOp::FloatFromBits;
        let bits = match (from, self.st.ty_node(ty)) {
            (true, TyNode::Int(bits @ (32 | 64))) | (false, TyNode::Float(bits @ (32 | 64))) => {
                bits
            }
            (true, _) => return Err("float_from_bits requires u32 or u64".into()),
            (false, _) => return Err("float_to_bits requires a float".into()),
        };
        let (float, integer) = if bits == 32 {
            (FLOAT_32, BITS_32)
        } else {
            (FLOAT_64, BITS_64)
        };
        let (wrap, unwrap, result) = if from {
            (float, integer, TyNode::Float(bits))
        } else {
            (integer, float, TyNode::Int(bits))
        };
        let term = match self.st.node(value) {
            Node::App(f, v) if self.st.node(f) == Node::Const(unwrap) => v,
            _ => {
                let f = self.st.konst(wrap);
                self.st.app(f, value)
            }
        };
        Ok((term, self.st.ty(result)))
    }

    fn eval_r(&mut self, s: &mut Sym, r: &IRVal) -> Chk<(TermId, TyId)> {
        let lists = self.lists;
        match r {
            IRVal::UnpreparedGeneric => Err("generic operation has no checked instance".into()),
            IRVal::Use(o) => self.eval_op(s, *o),
            IRVal::ExistPacked(exist, content, o) => {
                // gen.any.construct: preparation checked the witnesses and bounds
                let (_, actual) = self.eval_op(s, *o)?;
                if actual != *content {
                    return Err(
                        "the content does not have the body's type at these witnesses".into(),
                    );
                }
                Ok((self.fresh()?, *exist))
            }
            IRVal::Unary(op, value) => {
                let (tx, tyx) = self.eval_op(s, *value)?;
                if matches!(
                    op,
                    crate::UnaryOp::FloatFromBits | crate::UnaryOp::FloatToBits
                ) {
                    return self.float_bits(*op, tx, tyx);
                }
                use crate::intern::UNICODE_SCALAR;
                if *op == crate::UnaryOp::CharCode {
                    if self.st.ty_node(tyx) != TyNode::Char {
                        return Err("char_code requires a character".into());
                    }
                    let scalar = self.st.konst(UNICODE_SCALAR);
                    s.facts.push(self.st.app(scalar, tx));
                    let max = self.st.nat(0x10ffff);
                    s.facts.push(self.st.mk2(LE, tx, max));
                    return Ok((tx, TY_U32));
                }
                if tyx != TY_U32 {
                    return Err("char_from requires u32".into());
                }
                let scalar = self.st.konst(UNICODE_SCALAR);
                let scalar = self.st.app(scalar, tx);
                if !self.provable(&s.facts, scalar) {
                    let max = self.st.nat(0x10ffff);
                    let first_surrogate = self.st.nat(0xd800);
                    let past_surrogates = self.st.nat(0xe000);
                    let in_range = self.st.mk2(LE, tx, max);
                    let before = self.st.mk2(LT, tx, first_surrogate);
                    let after = self.st.mk2(LE, past_surrogates, tx);
                    if !(self.provable(&s.facts, in_range)
                        && (self.provable(&s.facts, before) || self.provable(&s.facts, after)))
                    {
                        return Err(
                            "cannot prove the character code is a Unicode scalar value".into()
                        );
                    }
                }
                Ok((tx, self.st.ty(TyNode::Char)))
            }
            IRVal::Prim(op, x, y) => {
                let (tx, tyx) = self.eval_op(s, *x)?;
                let (ty_, tyy) = self.eval_op(s, *y)?;
                let typed = op.integer_op();
                let (base, bits, signed) = typed.unwrap_or((*op, 32, false));
                let shift = matches!(base, SHL32 | SHR32);
                if if shift && typed.is_some() {
                    tyy != TY_U32
                } else {
                    tyx != tyy
                } {
                    return Err(format!("{}: operands differ in type", self.n(*op)));
                }
                let node = self.st.ty_node(tyx);
                let numeric = match node {
                    TyNode::Int(w) | TyNode::SInt(w) => [8, 16, 32, 64, 128].contains(&w),
                    TyNode::TargetInt(w, _) => [32, 64].contains(&w),
                    _ => false,
                };
                let res = if matches!(*op, EQ | LT | NE)
                    && (numeric || matches!(node, TyNode::Bool | TyNode::Char))
                {
                    TY_BOOL
                } else if typed.is_some()
                    && (node
                        == (if signed {
                            TyNode::SInt(bits)
                        } else {
                            TyNode::Int(bits)
                        })
                        || node == TyNode::TargetInt(bits, signed))
                {
                    tyx
                } else {
                    match (*op, node) {
                        (ADD | SUB | MUL | DIV | MOD | SHL32 | SHR32, TyNode::Int(32)) => tyx,
                        (BAND | BOR | BXOR, TyNode::Int(32) | TyNode::Bool) => tyx,
                        _ => {
                            return Err(format!(
                                "{}: unsupported primitive or operand type",
                                self.n(*op)
                            ));
                        }
                    }
                };
                if matches!(base, DIV | MOD) {
                    let zero = self.st.nat(0);
                    let goal = self.st.mk2(NE, ty_, zero);
                    if !self.provable(&s.facts, goal) {
                        return Err("division: the divisor is not known to be non-zero".into());
                    }
                }
                if base == MOD && signed {
                    let min = self.st.integer_term(crate::IntegerValue::signed_min(bits));
                    let minus_one = self.st.integer_term(-1);
                    let x_ok = self.st.mk2(NE, tx, min);
                    let y_ok = self.st.mk2(NE, ty_, minus_one);
                    if !self.provable(&s.facts, x_ok) && !self.provable(&s.facts, y_ok) {
                        return Err(
                            "remainder: cannot exclude signed minimum with divisor minus one"
                                .into(),
                        );
                    }
                }
                if shift {
                    let width = self.st.nat(u64::from(bits));
                    let goal = self.st.mk2(LT, ty_, width);
                    if !self.provable(&s.facts, goal) {
                        return Err(format!(
                            "shift: the count is not known to be less than {bits}"
                        ));
                    }
                }
                let result = self.st.mk2(*op, tx, ty_);
                if base == MOD && !signed {
                    s.facts.push(self.st.mk2(LT, result, ty_));
                }
                if base == SUB && !signed {
                    s.facts.push(self.st.mk2(LE, result, tx));
                }
                Ok((result, res))
            }
            IRVal::Call {
                f,
                args,
                largs,
                binds,
            } => {
                let (r, ty, _) = self.check_call(
                    s,
                    *f,
                    lists.args(*args),
                    lists.largs(*largs),
                    lists.names(*binds),
                    CallKind::Plain,
                )?;
                Ok((r, ty))
            }
            IRVal::Struct(ty, fields) => {
                let ty = self.scoped_ty(s, *ty);
                let d = self.struct_of(ty)?;
                if matches!(self.st.ty_node(ty), TyNode::Indexed(..)) && d.slots.is_empty() {
                    return Err(
                        "an indexed construction requires a generic struct declaration".into(),
                    );
                }
                if d.holds_perm || !d.invariants.is_empty() {
                    return Err(format!(
                        "{} holds a permission: initialize its fields one by one, then pack",
                        self.n(d.name)
                    ));
                }
                let fields = lists.fields(*fields);
                if !d
                    .fields
                    .iter()
                    .map(|(f, _)| f)
                    .eq(fields.iter().map(|(f, _)| f))
                {
                    return Err(format!("{}: fields do not match", self.n(d.name)));
                }
                let indices = self.shape_args(ty, &d.slots)?;
                self.check_operands(
                    s,
                    d.fields.iter().map(|(_, t)| *t),
                    fields.iter().map(|(_, o)| *o),
                    &indices,
                )?;
                Ok((self.fresh()?, ty))
            }
            IRVal::Enum(ty, v, ops) => {
                let ty = self.scoped_ty(s, *ty);
                let n = self
                    .st
                    .decl_name(ty)
                    .ok_or("variant of a type without a declaration")?;
                let d = self
                    .d
                    .enum_(n)
                    .ok_or_else(|| format!("unknown enum {}", self.n(n)))?;
                if matches!(self.st.ty_node(ty), TyNode::Indexed(..)) && d.slots.is_empty() {
                    return Err("an indexed variant requires a generic enum declaration".into());
                }
                let (_, tys) = d
                    .variants
                    .iter()
                    .find(|(w, _)| w == v)
                    .ok_or_else(|| format!("{} has no variant {}", self.n(n), self.n(*v)))?;
                let indices = self.shape_args(ty, &d.slots)?;
                self.check_operands(
                    s,
                    tys.iter().copied(),
                    lists.operands(*ops).iter().copied(),
                    &indices,
                )?;
                Ok((self.fresh()?, ty))
            }
            IRVal::Array(ops) => {
                let ops = lists.operands(*ops);
                let mut t = self.st.konst(ARR);
                let mut elem = None;
                for &o in ops {
                    let (e, ty) = self.eval_op(s, o)?;
                    if elem.is_some_and(|u| u != ty) {
                        return Err("the elements of an array value differ in type".into());
                    }
                    elem = Some(ty);
                    t = self.st.app(t, e);
                }
                let Some(ty) = elem else {
                    return Err("an array value with no elements has no type in this model".into());
                };
                let n = self.st.nat(ops.len() as u64);
                Ok((t, self.st.ty(TyNode::Array(ty, n))))
            }
            IRVal::EmptyArray(t) => {
                let n = self.st.nat(0);
                let t = self.scoped_ty(s, *t);
                Ok((self.st.konst(ARR), self.st.ty(TyNode::Array(t, n))))
            }
            IRVal::ArrayRepeat(o, n) => {
                if *n == 0 {
                    return Err("array repetition needs a positive count".into());
                }
                let (v, ty) = self.eval_op(s, *o)?;
                if *n > 1 && !self.is_copy(ty) {
                    return Err("a repeated element is not Copy".into());
                }
                let n = self.st.nat(*n);
                let term = self.st.mk2(crate::intern::ARR_REPEAT, v, n);
                Ok((term, self.st.ty(TyNode::Array(ty, n))))
            }
            IRVal::Len(p) => {
                // core.check.len: targetless core fixtures use the original u32 result.
                let result = match self.d.target {
                    Some(target) => self
                        .st
                        .ty(TyNode::TargetInt(target.pointer_width.bits(), false)),
                    None => TY_U32,
                };
                let ty = self.place_ty(s, *p)?;
                self.hold_check(s, *p, true)?;
                match self.read_fc(s, *p)? {
                    FC::Whole(t) => {
                        let n = self.len_term(ty, t)?;
                        Ok((n, result))
                    }
                    _ => Err(format!("len of {}: the place is not whole", self.place(*p))),
                }
            }
            IRVal::CallPtr(o, args) => {
                // core.check.call-pointer
                let (_, ty) = self.eval_op(s, *o)?;
                match self.st.ty_node(ty) {
                    TyNode::FnPtr(ps, ret) => {
                        let ps: Vec<(Mode, TyId)> = self.st.modes_tys(ps).collect();
                        let args = lists.args(*args);
                        if ps.len() != args.len() {
                            return Err("wrong number of arguments".to_string());
                        }
                        self.m.clear();
                        self.muts.clear();
                        self.all.clear();
                        for (&(mode, want), &arg) in ps.iter().zip(args) {
                            self.pass_arg(s, &[], HOLE, HOLE, mode, want, arg, None)?;
                        }
                        if !self.no_overlap(s) {
                            return Err("call through a pointer: a place passed by &mut overlaps another argument".into());
                        }
                        Ok((self.fresh()?, ret))
                    }
                    TyNode::ExternFn(..) => Err(
                        "a value of an extern fn type is not called in the core (trust.abi.call)"
                            .into(),
                    ),
                    _ => Err("call through a value that is not a function pointer".into()),
                }
            }
            IRVal::Deref(r, alive) => {
                let local = self.local(s, *r)?;
                match (self.st.ty_node(local.ty), &local.c) {
                    (TyNode::Ref(k, _, t), Content::Flat(FC::Whole(_))) => {
                        if !self.is_copy(t) {
                            return Err(format!(
                                "read through {}: the referent's type is not Copy",
                                self.n(*r)
                            ));
                        }
                        if self.perm(s, *alive)? != self.alive(k) {
                            return Err(format!(
                                "read through {}: {} is not the token of its lifetime",
                                self.n(*r),
                                self.n(*alive)
                            ));
                        }
                        Ok((self.fresh()?, t))
                    }
                    _ => Err(format!("{} is not a whole reference", self.n(*r))),
                }
            }
        }
    }

    /// Keep what two states agree on; name the rest afresh.
    fn merge_fc(&mut self, x: FC, y: FC) -> Chk<FC> {
        match (x, y) {
            (FC::Whole(t), FC::Whole(u)) if t != u => Ok(FC::Whole(self.fresh()?)),
            _ => Ok(x),
        }
    }

    fn merge_content(&mut self, x: &mut Content, y: &Content) -> Chk<()> {
        match (&mut *x, y) {
            (Content::Flat(p), Content::Flat(q)) => *p = self.merge_fc(*p, *q)?,
            (Content::Opened(ps), Content::Opened(qs)) => {
                for ((_, p), (_, q)) in ps.iter_mut().zip(qs) {
                    *p = self.merge_fc(*p, *q)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Whole/moved joins of owned, unborrowed plain locals lose
    /// availability: the names of the locals that do.
    fn unavailable_at_join(&self, x: &Sym, y: &Sym, out: &mut Vec<Name>) {
        let aligned = x.aligned(y);
        for (i, lx) in x.g.iter().enumerate() {
            let ly = if aligned {
                &y.g[i]
            } else {
                match y.find(lx.name) {
                    Some(l) => l,
                    None => continue,
                }
            };
            let mismatch = matches!(
                (&lx.c, &ly.c),
                (Content::Flat(FC::Whole(_)), Content::Flat(FC::Moved))
                    | (Content::Flat(FC::Moved), Content::Flat(FC::Whole(_)))
            );
            if !mismatch {
                continue;
            }
            let owned = self.mode_of(x, lx.name).is_none_or(|m| m == Mode::Val);
            let unheld = !x.holds.iter().chain(&y.holds).any(|h| {
                h.name == lx.name
                    || h.keeps
                        .iter()
                        .any(|(p, _)| self.lists.local_root(*p) == Some(lx.name))
            });
            if owned
                && unheld
                && self.is_plain(lx.ty)
                && !x.lent.iter().any(|(n, _, _)| *n == lx.name)
            {
                out.push(lx.name);
            }
        }
    }

    /// Join `y` into `x`, two states that both continue (core.check.join).
    fn join_sym(&mut self, what: &str, x: &mut Sym, y: &Sym) -> Chk<()> {
        let mut y = std::borrow::Cow::Borrowed(y);
        if !x.shape_eq(&y) {
            let mut lost = Vec::new();
            self.unavailable_at_join(x, &y, &mut lost);
            for &n in &lost {
                x.set_local(n, Content::Flat(FC::Moved));
                y.to_mut().set_local(n, Content::Flat(FC::Moved));
            }
            if !x.shape_eq(&y) {
                return Err(format!(
                    "{what}: the branches leave places, permissions or holds in different states"
                ));
            }
        }
        if x.aligned(&y) {
            for (lx, ly) in x.g.iter_mut().zip(&y.g) {
                self.merge_content(&mut lx.c, &ly.c)?;
            }
        } else {
            for lx in x.g.iter_mut() {
                if let Some(ly) = y.find(lx.name) {
                    self.merge_content(&mut lx.c, &ly.c)?;
                }
            }
        }
        // latest first, as the model goes through them
        for i in (0..x.states.len()).rev() {
            let (k, v) = x.states[i];
            if y.state(k) != Some(v) {
                x.states[i].1 = self.fresh()?;
            }
        }
        // a fact survives if both branches have it; the facts both started
        // with are at the front of both lists, in the same places
        let source_before = x.source_facts.as_ref().map(|_| x.facts.clone());
        let shared = x
            .facts
            .iter()
            .zip(&y.facts)
            .take_while(|(a, b)| a == b)
            .count();
        let mut keep = shared;
        for i in shared..x.facts.len() {
            let f = x.facts[i];
            if y.facts.contains(&f) {
                x.facts[keep] = f;
                keep += 1;
            }
        }
        x.facts.truncate(keep);
        match (&x.source_facts, &y.source_facts, source_before) {
            (Some(a), Some(b), Some(before)) => {
                x.source_facts = Some(a.joined(&before, b, &y.facts, &x.facts)?)
            }
            (None, None, None) => {}
            _ => return Err("source fact scope: a join lost its source metadata".into()),
        }
        Ok(())
    }

    /// Join the states in order into the first. `false` if there are none.
    fn join_all(&mut self, what: &str, outs: Vec<Sym>, s: &mut Sym) -> Chk<bool> {
        let mut outs = outs.into_iter();
        let Some(first) = outs.next() else {
            return Ok(false);
        };
        *s = first;
        for o in outs {
            self.join_sym(what, s, &o)?;
        }
        Ok(true)
    }

    /// A local that may go out of scope: moved-out, of plain type, or open
    /// with every field moved-out or of plain type; but not an open linear
    /// struct whose own obligation was not consumed.
    fn discardable(&self, ty: TyId, c: &Content, consumed: bool) -> bool {
        if !consumed && matches!(c, Content::Opened(_)) && self.is_linear_struct(ty) {
            return false;
        }
        if self.is_plain(ty) {
            return true;
        }
        match c {
            Content::Flat(FC::Moved) => true,
            Content::Opened(fs) => match self.st.decl_name(ty).and_then(|n| self.d.struct_(n)) {
                Some(d) => fs.iter().all(|(f, fc)| match fc {
                    FC::Moved => true,
                    FC::Whole(_) => d
                        .fields
                        .iter()
                        .find(|(g, _)| g == f)
                        .is_some_and(|(_, ft)| self.d.is_plain(&self.d.store, ft.0)),
                    FC::Held(_) => false,
                }),
                None => false,
            },
            _ => false,
        }
    }

    /// The term for a name in a proposition written in the body: a
    /// permission's value (unless an accessor hold keeps it by `&mut`), the
    /// content of a whole local, or a logical key introduced by a scope.
    fn local_term(&mut self, s: &Sym, x: Name) -> Option<TermId> {
        if s.perm(x).is_some()
            && !s
                .holds
                .iter()
                .any(|h| h.permissions.contains(&(x, Mode::Mut)))
        {
            return Some(self.perm_term(s, x));
        }
        s.g.iter()
            .find_map(|l| match l.c {
                Content::Flat(FC::Whole(t)) if l.name == x => Some(t),
                _ => None,
            })
            .or_else(|| s.logical(x))
    }

    /// core.check.return.
    fn check_return(&mut self, s: &mut Sym, o: IOperand, gives: &[Name]) -> Chk<()> {
        if self.sig.ret_mode != Mode::Val {
            return Err("an accessor must return a place".into());
        }
        if let Some(h) = s.holds.first() {
            return Err(format!(
                "at return, the hold {} is still in force (core.check.hold.exit)",
                self.n(h.name)
            ));
        }
        let (t, ty) = self.eval_op(s, o)?;
        self.finish_return(s, t, ty, gives)
    }

    fn check_return_place(&mut self, s: &mut Sym, place: IPlace, gives: &[Name]) -> Chk<()> {
        let mode = self.sig.ret_mode;
        if mode == Mode::Val {
            return Err("an accessor result is required".into());
        }
        if let IPlace::Loc(alias) = place
            && let Some(hold) = s.hold_of(alias).filter(|h| h.payload.is_some())
        {
            let [(IPlace::Loc(parent), kept)] = hold.keeps.as_slice() else {
                return Err("payload return requires a shared parameter".into());
            };
            if *kept != mode
                || self.param_mode(*parent) != Some(mode)
                || !s
                    .holds
                    .iter()
                    .all(|h| h.payload.is_some() && h.mode == mode && h.keeps == hold.keeps)
            {
                return Err("payload return requires sibling holds of one shared parameter".into());
            }
            let ty = self.place_ty(s, place)?;
            let FC::Whole(value) = self.read_fc(s, place)? else {
                return Err("the returned payload is not whole".into());
            };
            for sibling in std::mem::take(&mut s.holds) {
                s.remove_local(sibling.name);
            }
            return self.finish_return(s, value, ty, gives);
        }
        if mode != Mode::Shr
            || self
                .lists
                .local_root(place)
                .and_then(|name| self.param_mode(name))
                != Some(Mode::Shr)
            || matches!(place, IPlace::Part(id) if self.lists.part(id).hi.is_some())
        {
            return Err("the returned place must be rooted in a shared parameter".into());
        }
        if !s.holds.is_empty() {
            return Err("passing an outstanding hold is not yet supported".into());
        }
        let ty = self.place_ty(s, place)?;
        let FC::Whole(value) = self.read_fc(s, place)? else {
            return Err("the returned place is not whole".into());
        };
        self.finish_return(s, value, ty, gives)
    }

    fn finish_return(&mut self, s: &mut Sym, t: TermId, ty: TyId, gives: &[Name]) -> Chk<()> {
        let (d, sig) = (self.d, self.sig);
        if ty != self.st.import_ty(&d.store, sig.ret) {
            return Err("the returned value has the wrong type".to_string());
        }
        if sig.gives.len() != gives.len() {
            return Err("wrong number of returned permissions".to_string());
        }
        // what each permission given goes out with, before it is given
        let mut given = Binds::with_capacity(gives.len());
        for (&(n, _), &k) in sig.gives.iter().zip(gives) {
            let v = self.perm_term(s, k);
            given.push((n, v));
        }
        for (&(_, gt), &k) in sig.gives.iter().zip(gives) {
            let have = self.perm(s, k)?;
            let params = &self.param_terms;
            let want = self.st.import_ty_idx(&d.store, gt, &mut |x| {
                if x == RESULT {
                    Some(t)
                } else {
                    find(params, x)
                }
            });
            if have != want {
                return Err(format!(
                    "returned permission {} has type {}, not {}",
                    self.n(k),
                    self.ty(have),
                    self.ty(want)
                ));
            }
            if self.borrowed.contains(&k) {
                return Err(format!(
                    "permission {} is borrowed and cannot be returned",
                    self.n(k)
                ));
            }
            s.remove_perm(k);
        }
        if !s.lent.is_empty() {
            return Err("at return, a local is still lent".to_string());
        }
        // `final k` for a permission parameter held by `&mut`
        let mut pf = Binds::new();
        for p in sig.needs.iter().filter(|p| p.mode == Mode::Mut) {
            let v = self.perm_term(s, p.name);
            pf.push((p.fin, v));
        }
        for p in &sig.gives_p {
            let params = &self.param_terms;
            let (given, pf, g) = (&given, &pf, &s.g);
            let goal = self.st.import(&d.store, *p, &mut |x| {
                if let Some(v) = find(given, x).or_else(|| find(pf, x)) {
                    return Some(v);
                }
                // `final y` is what the `&mut` parameter `y` now holds
                for l in g {
                    if let Content::Flat(FC::Whole(v)) = l.c
                        && let Some(pm) = sig.params.iter().find(|pm| pm.name == l.name)
                        && pm.mode == Mode::Mut
                        && pm.fin == x
                    {
                        return Some(v);
                    }
                }
                if x == RESULT {
                    Some(t)
                } else {
                    find(params, x)
                }
            });
            if !self.provable(&s.facts, goal) {
                return Err(format!("at return, cannot prove {}", self.term(goal)));
            }
        }
        for l in &s.g {
            match self.param_mode(l.name) {
                Some(Mode::Shr) | Some(Mode::Mut) => {
                    if l.c.whole().is_none() {
                        return Err(format!(
                            "at return, the borrowed parameter {} is not whole",
                            self.n(l.name)
                        ));
                    }
                }
                _ => {
                    if !self.discardable(l.ty, &l.c, s.consumed.contains(&l.name)) {
                        return Err(format!(
                            "at return, {} still holds a value that cannot be discarded",
                            self.n(l.name)
                        ));
                    }
                }
            }
        }
        for &(k, ty) in &s.l {
            let linear = match self.st.ty_node(ty) {
                TyNode::Perm(kind, _) => d.perm_linear(kind),
                _ => false,
            };
            if linear && !self.borrowed.contains(&k) {
                return Err(format!(
                    "at return, the linear permission {} is still held",
                    self.n(k)
                ));
            }
        }
        for &k in &self.borrowed {
            if s.perm(k).is_none() {
                return Err(format!(
                    "at return, the borrowed permission {} is gone",
                    self.n(k)
                ));
            }
        }
        Ok(())
    }

    /// Open a struct whose content is the whole `t`: its fields read as
    /// projections of `t`, its permission fields hold the types their
    /// declarations give, its invariants are known.
    fn open(&mut self, s: &mut Sym, x: Name, ty: TyId, t: TermId) -> Chk<()> {
        let d = self.d;
        let decl = self.struct_of(ty)?;
        let mut sibs = self.shape_args(ty, &decl.slots)?;
        let start = sibs.len();
        sibs.reserve(decl.fields.len());
        for (f, _) in &decl.fields {
            sibs.push((*f, self.proj(t, *f)?));
        }
        let mut fs = Vec::with_capacity(decl.fields.len());
        for (i, (f, ft)) in decl.fields.iter().enumerate() {
            let c = if d.store.is_perm(ft.0) {
                FC::Held(
                    self.st
                        .import_ty_idx(&d.store, *ft, &mut |y| find(&sibs, y)),
                )
            } else {
                FC::Whole(sibs[start + i].1)
            };
            fs.push((*f, c));
        }
        for q in &decl.invariants {
            let fact = self.st.import(&d.store, *q, &mut |y| find(&sibs, y));
            s.facts.push(fact);
        }
        for (i, (f, ft)) in decl.fields.iter().enumerate() {
            if d.store.is_perm(ft.0) {
                s.set_state(Key::Place(IPlace::Field(x, *f)), sibs[start + i].1);
            }
        }
        s.set_local(x, Content::Opened(fs));
        Ok(())
    }

    /// `D; J; G; L |- s`. On `true`, `s` is the state after the statement;
    /// on `false`, no path through the statement reaches its end and `s`
    /// means nothing.
    fn contains_source_proof(&self, stmt: &IStmt) -> bool {
        match stmt {
            IStmt::Prove(_) => true,
            IStmt::Block(code) => self
                .lists
                .stmts(*code)
                .iter()
                .any(|s| self.contains_source_proof(s)),
            IStmt::SourceScope(_, body)
            | IStmt::SourceLocation(_, body)
            | IStmt::Loop(_, body)
            | IStmt::ExistOpened { body, .. } => self.contains_source_proof(self.lists.stmt(*body)),
            IStmt::Ite(_, a, b) => {
                self.contains_source_proof(self.lists.stmt(*a))
                    || self.contains_source_proof(self.lists.stmt(*b))
            }
            IStmt::Case(_, arms) => self
                .lists
                .arms(*arms)
                .iter()
                .any(|a| self.contains_source_proof(&a.body)),
            _ => false,
        }
    }
    fn stmt(&mut self, stmt: &IStmt, s: &mut Sym) -> Chk<bool> {
        if s.source_facts.is_none() {
            return self.stmt_inner(stmt, s);
        }
        use crate::source_fact_scope::Origin;
        let structural = matches!(
            stmt,
            IStmt::Block(_)
                | IStmt::SourceScope(..)
                | IStmt::SourceLocation(..)
                | IStmt::Ite(..)
                | IStmt::Case(..)
                | IStmt::Loop(..)
                | IStmt::ExistOpened { .. }
        );
        let before = s.facts.len();
        let owner = s.source_facts.as_ref().map(|m| m.owner());
        let continuing = self.stmt_inner(stmt, s)?;
        if continuing
            && !structural
            && let Some(owner) = owner
        {
            let origin = if matches!(
                stmt,
                IStmt::Assign(_, IRVal::Call { .. })
                    | IStmt::Step(..)
                    | IStmt::Prove(_)
                    | IStmt::Assert(_)
                    | IStmt::HoldCall { .. }
                    | IStmt::Release(_)
                    | IStmt::Enter { .. }
            ) {
                Origin::Anonymous(owner)
            } else {
                Origin::Ambient
            };
            s.source_facts
                .as_mut()
                .ok_or("source fact scope: lost fact journal")?
                .added(before, s.facts.len(), origin)?;
        }
        Ok(continuing)
    }
    fn stmt_inner(&mut self, stmt: &IStmt, s: &mut Sym) -> Chk<bool> {
        let lists = self.lists;
        match stmt {
            IStmt::Skip => Ok(true),
            IStmt::SourceLocation(id, body) => self
                .stmt(lists.stmt(*body), s)
                .map_err(|e| format!("source site {id}: {e}")),
            IStmt::SourceScope(id, body) => {
                s.source_facts
                    .as_mut()
                    .ok_or("source fact scope: policy wrapper outside a source check")?
                    .enter(*id)?;
                let continuing = self.stmt(lists.stmt(*body), s)?;
                if continuing {
                    s.source_facts.as_mut().unwrap().leave(*id, &mut s.facts)?;
                }
                for (_, state) in self.breaks.iter_mut().chain(self.conts.iter_mut()) {
                    if let Some(source) = state.source_facts.as_mut()
                        && source.scopes.contains(id)
                    {
                        source.leave(*id, &mut state.facts)?;
                    }
                }
                Ok(continuing)
            }
            IStmt::Block(stmts) => {
                let source = s.source_facts.is_some();
                let code = lists.stmts(*stmts);
                for (index, st) in code.iter().enumerate() {
                    if !self.stmt(st, s)? {
                        if source
                            && code[index + 1..]
                                .iter()
                                .any(|s| self.contains_source_proof(s))
                        {
                            return Err(
                                "source fact scope: an unreachable proof was not checked".into()
                            );
                        }
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            IStmt::UnpreparedInstance => {
                Err("a scope or accessor instance was not prepared".into())
            }
            IStmt::Var(x, t) => {
                let t = self.scoped_ty(s, *t);
                if !self.st.target_widths_valid(t) {
                    return Err("unsupported resolved pointer width".into());
                }
                if !self.d.type_prepared(self.st, t) {
                    return Err("a local has an unbound or unprepared generic type".into());
                }
                if self.st.is_unsized(t) {
                    return Err(format!(
                        "{}: a local of an unsized type is not declared (core.ctx.unsized)",
                        self.n(*x)
                    ));
                }
                if s.has_local(*x) {
                    return Err(format!("{} is already declared", self.n(*x)));
                }
                s.g.push(Local {
                    name: *x,
                    ty: t,
                    c: Content::Flat(FC::Moved),
                });
                if self.is_linear_struct(t) {
                    s.consumed.push(*x);
                }
                Ok(true)
            }
            IStmt::Assign(p, r) => {
                let p = *p;
                let ty = self.place_ty(s, p)?;
                if self.st.is_perm(ty) {
                    return Err("a permission place is not assigned; use put".to_string());
                }
                if self.root_mode(s, p) == Some(Mode::Shr) {
                    return Err("assignment to a place held by &".to_string());
                }
                self.hold_check(s, p, false)?;
                let not_empty = |cx: &Self| {
                    format!("assignment to {}: the place is not moved-out", cx.place(p))
                };
                if self.own_fc(s, p)? != FC::Moved {
                    return Err(not_empty(self));
                }
                let (t, rty) = self.eval_r(s, r)?;
                // a local declared with type `_` takes the type of its first value
                if self.st.ty_node(ty) == TyNode::Named(HOLE) && matches!(p, IPlace::Loc(_)) {
                    let root = self.lists.local_root(p);
                    for l in s.g.iter_mut().filter(|l| Some(l.name) == root) {
                        l.ty = rty;
                    }
                } else if rty != ty {
                    return Err(format!("assignment to {}: wrong type", self.place(p)));
                }
                // the target is checked again: the right side may have filled it
                if self.read_fc(s, p)? != FC::Moved {
                    return Err(not_empty(self));
                }
                self.set_fc(s, p, FC::Whole(t))?;
                if let IPlace::Loc(x) = p {
                    s.remove_consumed(x);
                }
                Ok(true)
            }
            IStmt::Step(g, largs, binds) => {
                self.check_call(
                    s,
                    *g,
                    &[],
                    lists.largs(*largs),
                    lists.names(*binds),
                    CallKind::ResourceStep,
                )?;
                Ok(true)
            }
            IStmt::Take(k, p) => {
                let (k, p) = (*k, *p);
                self.hold_check(s, p, false)?;
                match self.own_fc(s, p)? {
                    FC::Held(ty) => {
                        let v = self.state_term(s, Key::Place(p));
                        self.set_fc(s, p, FC::Moved)?;
                        self.add_perm(s, k, ty)?;
                        s.set_state(Key::Token(k), v);
                        Ok(true)
                    }
                    _ => Err(format!(
                        "take from {}: the place does not hold a permission",
                        self.place(p)
                    )),
                }
            }
            IStmt::Put(p, k) => {
                let (p, k) = (*p, *k);
                let ty = self.place_ty(s, p)?;
                if !self.st.is_perm(ty) {
                    return Err(format!(
                        "put into {}: not a permission place",
                        self.place(p)
                    ));
                }
                self.permission_access(s, k, Mode::Val)?;
                let kty = self.perm(s, k)?;
                if self.borrowed.contains(&k) {
                    return Err(format!(
                        "permission {} is borrowed and cannot be stored",
                        self.n(k)
                    ));
                }
                if s.pinned(k).is_some() {
                    return Err(format!(
                        "{} is the token of a scope and is never put in a place",
                        self.n(k)
                    ));
                }
                self.holds_check(s, p, false)?;
                if self.own_fc(s, p)? != FC::Moved {
                    return Err(format!(
                        "put into {}: the place is not moved-out",
                        self.place(p)
                    ));
                }
                // a field's declared type mentions its siblings; it is checked at pack
                if matches!(p, IPlace::Loc(_)) && kty != ty {
                    return Err(format!(
                        "put into {}: the permission has type {}",
                        self.place(p),
                        self.ty(kty)
                    ));
                }
                let v = self.perm_term(s, k);
                self.set_fc(s, p, FC::Held(kty))?;
                s.remove_perm(k);
                s.set_state(Key::Place(p), v);
                Ok(true)
            }
            IStmt::Unpack(x) => {
                let x = *x;
                self.hold_check(s, IPlace::Loc(x), false)?;
                if self.mode_of(s, x) == Some(Mode::Shr) && s.hold_of(x).is_some() {
                    return Err(format!("unpack {}: it is held by &", self.n(x)));
                }
                let local = self.local(s, x)?;
                match local.c {
                    Content::Flat(FC::Moved) => {
                        let fs = self
                            .struct_of(local.ty)?
                            .fields
                            .iter()
                            .map(|(f, _)| (*f, FC::Moved))
                            .collect();
                        s.set_local(x, Content::Opened(fs));
                        Ok(true)
                    }
                    Content::Flat(FC::Whole(t)) => {
                        let ty = local.ty;
                        self.open(s, x, ty, t)?;
                        Ok(true)
                    }
                    _ => Err(format!("unpack {}: the place is not whole", self.n(x))),
                }
            }
            IStmt::Destruct(x) => {
                let x = *x;
                if self.mode_of(s, x).is_some_and(|m| m != Mode::Val) {
                    return Err(format!(
                        "destruct {}: a borrowed enclosing value cannot be consumed",
                        self.n(x)
                    ));
                }
                self.hold_check(s, IPlace::Loc(x), false)?;
                let local = self.local(s, x)?;
                let Content::Flat(FC::Whole(t)) = local.c else {
                    return Err(format!("destruct {}: the place is not whole", self.n(x)));
                };
                let ty = local.ty;
                self.open(s, x, ty, t)?;
                s.consumed.push(x);
                Ok(true)
            }
            IStmt::Pack(x) => {
                let x = *x;
                let local = self.local(s, x)?;
                let Content::Opened(fs) = &local.c else {
                    return Err(format!("pack {}: the place is not open", self.n(x)));
                };
                let fs = fs.clone();
                let d = self.d;
                let ty = local.ty;
                let decl = self.struct_of(ty)?;
                let indices = self.shape_args(ty, &decl.slots)?;
                let sibs: Binds = fs
                    .iter()
                    .filter_map(|(f, c)| match c {
                        FC::Whole(v) => Some((*f, *v)),
                        _ => None,
                    })
                    .collect();
                for (f, ft) in &decl.fields {
                    match fs.iter().find(|(g, _)| g == f).map(|(_, c)| *c) {
                        Some(FC::Whole(_)) => {
                            if d.store.is_perm(ft.0) {
                                return Err(format!(
                                    "pack {}: field {} holds no permission",
                                    self.n(x),
                                    self.n(*f)
                                ));
                            }
                        }
                        Some(FC::Held(have)) => {
                            let want = self.st.import_ty_idx(&d.store, *ft, &mut |y| {
                                find(&indices, y).or_else(|| find(&sibs, y))
                            });
                            if have != want {
                                return Err(format!(
                                    "pack {}: field {} holds {}, but {} is needed",
                                    self.n(x),
                                    self.n(*f),
                                    self.ty(have),
                                    self.ty(want)
                                ));
                            }
                        }
                        _ => {
                            return Err(format!(
                                "pack {}: field {} is moved-out",
                                self.n(x),
                                self.n(*f)
                            ));
                        }
                    }
                }
                // the value of each permission field
                let mut states = Binds::new();
                for (f, c) in &fs {
                    if let FC::Held(_) = c {
                        let v = self.state_term(s, Key::Place(IPlace::Field(x, *f)));
                        states.push((*f, v));
                    }
                }
                for q in &decl.invariants {
                    let goal = self.st.import(&d.store, *q, &mut |y| {
                        find(&indices, y)
                            .or_else(|| find(&sibs, y))
                            .or_else(|| find(&states, y))
                    });
                    if !self.provable(&s.facts, goal) {
                        return Err(format!("pack {}: a proof field is not restored", self.n(x)));
                    }
                }
                let v = self.fresh()?;
                let mut known = Vec::with_capacity(sibs.len() + states.len());
                for &(f, t) in sibs.iter().chain(&states) {
                    let field = self.proj(v, f)?;
                    known.push(self.st.mk2(EQ, field, t));
                }
                s.set_local(x, Content::Flat(FC::Whole(v)));
                s.facts.extend(known);
                s.remove_consumed(x);
                Ok(true)
            }
            IStmt::Ite(o, t, e) => {
                let (c, ty) = self.eval_op(s, *o)?;
                if self.st.ty_node(ty) != TyNode::Bool {
                    return Err("the condition is not a bool".to_string());
                }
                let mut other = s.clone();
                s.facts.push(c);
                other.facts.push(self.st.negated(c));
                if let Some(source) = s.source_facts.as_mut() {
                    source.flow();
                }
                if let Some(source) = other.source_facts.as_mut() {
                    source.flow();
                }
                let then_ends = self.stmt(lists.stmt(*t), s)?;
                let else_ends = self.stmt(lists.stmt(*e), &mut other)?;
                match (then_ends, else_ends) {
                    (true, true) => {
                        self.join_sym("if", s, &other)?;
                        Ok(true)
                    }
                    (true, false) => Ok(true),
                    (false, true) => {
                        *s = other;
                        Ok(true)
                    }
                    (false, false) => Ok(false),
                }
            }
            IStmt::Case(input, arms) => {
                let place_case = matches!(input, ICaseInput::Place(..));
                let (c, ty) = match input {
                    ICaseInput::Value(o) => self.eval_op(s, *o)?,
                    ICaseInput::Place(access, place) => {
                        let mode = match access {
                            CaseAccess::Borrow(mode) => *mode,
                            CaseAccess::MoveBound | CaseAccess::ShareBound => Mode::Shr,
                        };
                        if mode == Mode::Val {
                            return Err("a borrowed case requires & or &mut".into());
                        }
                        if mode == Mode::Mut
                            && (matches!(lists.root(*place), IRoot::Stat(_))
                                || self.root_mode(s, *place) == Some(Mode::Shr))
                        {
                            return Err(
                                "a mutable case requires an exclusively accessible place".into()
                            );
                        }
                        self.hold_check(s, *place, mode == Mode::Shr)?;
                        let FC::Whole(value) = self.read_fc(s, *place)? else {
                            return Err("a borrowed case requires a whole place".into());
                        };
                        (value, self.place_ty(s, *place)?)
                    }
                };
                let arms = lists.arms(*arms);
                if self.st.ty_node(ty) == TyNode::Bool {
                    if place_case {
                        return Err("a borrowed case requires an enum".into());
                    }
                    // a branch on a bool: each arm knows c, or not c
                    let names_ok = arms.len() == 2
                        && arms
                            .iter()
                            .any(|a| a.variant == TRUE && lists.names(a.binds).is_empty())
                        && arms
                            .iter()
                            .any(|a| a.variant == FALSE && lists.names(a.binds).is_empty());
                    if !names_ok {
                        return Err(
                            "case on a bool has exactly the arms true and false, with no names bound"
                                .into(),
                        );
                    }
                    let mut outs = Vec::new();
                    for arm in arms {
                        let mut a = s.clone();
                        let fact = if arm.variant == TRUE {
                            c
                        } else {
                            self.st.negated(c)
                        };
                        a.facts.push(fact);
                        if let Some(source) = a.source_facts.as_mut() {
                            source.flow();
                        }
                        if self.stmt(&arm.body, &mut a)? {
                            outs.push(a);
                        }
                    }
                    return self.join_all("case", outs, s);
                }
                let Some(n) = self.st.decl_name(ty) else {
                    return Err("case on a value that is not an enum or a bool".to_string());
                };
                let d = self.d;
                let decl = d
                    .enum_(n)
                    .ok_or_else(|| format!("{} is not an enum", self.n(n)))?;
                let indices = self.shape_args(ty, &decl.slots)?;
                let mut covered = vec![false; decl.variants.len()];
                let mut outs = Vec::new();
                for IArm {
                    variant,
                    binds,
                    body,
                } in arms
                {
                    let (index, (_, tys)) = decl
                        .variants
                        .iter()
                        .enumerate()
                        .find(|(_, (v, _))| v == variant)
                        .ok_or_else(|| {
                            format!("{} has no variant {}", self.n(decl.name), self.n(*variant))
                        })?;
                    if std::mem::replace(&mut covered[index], true) {
                        return Err(format!(
                            "case on {}: duplicate arm {}",
                            self.n(decl.name),
                            self.n(*variant)
                        ));
                    }
                    let binds = lists.names(*binds);
                    if matches!(
                        input,
                        ICaseInput::Place(CaseAccess::Borrow(Mode::Val | Mode::Shr), _)
                    ) && !binds.is_empty()
                    {
                        return Err(format!(
                            "borrowed case arm {}: payload aliases are not represented",
                            self.n(*variant)
                        ));
                    }
                    if (!place_case || !binds.is_empty()) && tys.len() != binds.len() {
                        return Err(format!("arm {}: wrong number of names", self.n(*variant)));
                    }
                    let mut arm = s.clone();
                    if let ICaseInput::Place(CaseAccess::MoveBound, place) = input
                        && !binds.is_empty()
                    {
                        self.eval_op(&mut arm, IOperand::Move(*place))?;
                    }
                    for (field, (x, t)) in binds.iter().zip(tys).enumerate() {
                        let v = self.fresh()?;
                        if let ICaseInput::Place(
                            access @ (CaseAccess::ShareBound | CaseAccess::Borrow(Mode::Mut)),
                            p,
                        ) = input
                        {
                            if arm.has_local(*x) {
                                return Err(format!(
                                    "arm {}: payload hold {} is already declared",
                                    self.n(*variant),
                                    self.n(*x)
                                ));
                            }
                            let mode = if *access == CaseAccess::ShareBound {
                                Mode::Shr
                            } else {
                                Mode::Mut
                            };
                            self.hold_place(&mut arm, *x, mode, *p, Some((*variant, field)))?;
                        } else if arm.has_local(*x) {
                            arm.shadowed = true;
                        }
                        arm.g.push(Local {
                            name: *x,
                            ty: self.import_shape_ty(*t, &indices),
                            c: Content::Flat(FC::Whole(v)),
                        });
                    }
                    if self.stmt(body, &mut arm)? {
                        outs.push(arm);
                    }
                }
                if covered.contains(&false) {
                    return Err(format!(
                        "case on {}: a variant has no arm",
                        self.n(decl.name)
                    ));
                }
                self.join_all("case", outs, s)
            }
            IStmt::Loop(l, body) => self.check_loop(*l, lists.stmt(*body), s),
            IStmt::ExistOpened {
                exist,
                content,
                names,
                x,
                src,
                body,
            } => {
                // gen.any.destructure, gen.any.scope
                let held = match *src {
                    crate::ir::IExistSource::Value(o) => {
                        let (_, actual) = self.eval_op(s, o)?;
                        if actual != *exist {
                            return Err("the destructured value does not have the declared trait value type".into());
                        }
                        None
                    }
                    crate::ir::IExistSource::Held(m, p) => {
                        // under `&` or `&mut`: a hold of the content, by the
                        // alias rules, which the body releases
                        if m == Mode::Val {
                            return Err("a destructure of a place is by & or &mut".into());
                        }
                        let actual = self.place_ty(s, p)?;
                        if actual != *exist {
                            return Err("the destructured value does not have the declared trait value type".into());
                        }
                        if m == Mode::Mut && self.root_mode(s, p) == Some(Mode::Shr) {
                            return Err("a destructure by &mut of a place held by &".into());
                        }
                        if m == Mode::Mut && self.lists.local_root(p).is_none() {
                            return Err("a static is never held by &mut".into());
                        }
                        self.hold_check(s, p, m == Mode::Shr)?;
                        let FC::Whole(_) = self.read_fc(s, p)? else {
                            return Err(format!("a destructure of {}, which is not whole", self.place(p)));
                        };
                        Some((m, p))
                    }
                };
                if s.has_local(*x) {
                    return Err(format!("{} is already declared", self.n(*x)));
                }
                // gen.any.model: nothing is known of the content
                let v = self.fresh()?;
                s.g.push(Local {
                    name: *x,
                    ty: *content,
                    c: Content::Flat(FC::Whole(v)),
                });
                if let Some((m, p)) = held {
                    // a payload hold: an exclusive one leaves a new term
                    // in the trait value at its release
                    self.hold_place(s, *x, m, p, Some((*x, 0)))?;
                }
                let scoped = lists.names(*names);
                let (breaks, conts) = (self.breaks.len(), self.conts.len());
                let continuing = self.stmt(lists.stmt(*body), s)?;
                let in_scope = |cx: &Self, state: &Sym| -> Chk<()> {
                    for local in &state.g {
                        if cx.st.ty_scoped(local.ty, scoped) {
                            return Err(format!(
                                "{}: its type mentions a type introduced by the destructure, whose scope has ended (gen.any.scope)",
                                cx.n(local.name)
                            ));
                        }
                    }
                    for &(k, t) in &state.l {
                        if cx.st.ty_scoped(t, scoped) {
                            return Err(format!(
                                "{}: its type mentions a type introduced by the destructure, whose scope has ended (gen.any.scope)",
                                cx.n(k)
                            ));
                        }
                    }
                    Ok(())
                };
                for (_, state) in self.breaks[breaks.min(self.breaks.len())..]
                    .iter()
                    .chain(&self.conts[conts.min(self.conts.len())..])
                {
                    in_scope(self, state)?;
                }
                if continuing {
                    in_scope(self, s)?;
                }
                Ok(continuing)
            }
            IStmt::Brk(l) => {
                if !self.heads.contains(l) {
                    return Err(format!("break {}: no such loop", self.n(*l)));
                }
                self.breaks.push((*l, std::mem::take(s)));
                Ok(false)
            }
            IStmt::Cont(l) => {
                if !self.heads.contains(l) {
                    return Err(format!("continue {}: no such loop", self.n(*l)));
                }
                self.conts.push((*l, std::mem::take(s)));
                Ok(false)
            }
            IStmt::ReturnPlace(place, gives) => {
                self.check_return_place(s, *place, lists.names(*gives))?;
                Ok(false)
            }
            IStmt::Ret(o, gives) => {
                self.check_return(s, *o, lists.names(*gives))?;
                Ok(false)
            }
            IStmt::EliminateFalse if !self.sig.typed_postcondition => {
                Err("elimination of False requires a checked body certificate".into())
            }
            IStmt::EliminateFalse | IStmt::Abort => Ok(false),
            IStmt::Prove(p) => {
                // the proposition is written with the names of locals
                let q = {
                    let mut names = std::mem::take(&mut self.names);
                    let mut binds = std::mem::take(&mut self.later);
                    names.clear();
                    binds.clear();
                    self.st.vars(*p, &mut names);
                    for &x in &names {
                        if let Some(t) = self.local_term(s, x) {
                            binds.push((x, t));
                        }
                    }
                    let q = self.st.subst(*p, &mut |x| find(&binds, x));
                    self.names = names;
                    self.later = binds;
                    q
                };
                if !self.provable(&s.facts, q) {
                    return Err(format!("cannot prove {}", self.term(q)));
                }
                s.facts.push(q);
                Ok(true)
            }
            IStmt::Assert(o) => {
                let (c, ty) = self.eval_op(s, *o)?;
                if self.st.ty_node(ty) != TyNode::Bool {
                    return Err("assert of a value that is not a bool".to_string());
                }
                s.facts.push(c);
                Ok(true)
            }
            IStmt::Lend(r, x, alive, exclusive) => {
                let (r, x) = (*r, *x);
                let local = self.local(s, x)?;
                let (ty, whole) = (local.ty, local.c.whole().is_some());
                if s.lent_of(x).is_some() {
                    return Err(format!("{} is already lent", self.n(x)));
                }
                if self.param_mode(x).is_some_and(|m| m != Mode::Val) {
                    return Err("lending a borrowed parameter is outside this model".to_string());
                }
                if s.has_local(r) {
                    return Err(format!("{} is already declared", self.n(r)));
                }
                if !whole {
                    return Err(format!("{} is not whole, so it cannot be lent", self.n(x)));
                }
                // a fresh lifetime: no name in the program can denote it
                let k = self.fresh()?;
                let rv = self.fresh()?;
                let token = self.alive(k);
                self.add_perm(s, *alive, token)?;
                s.g.push(Local {
                    name: r,
                    ty: self.st.ty(TyNode::Ref(k, *exclusive, ty)),
                    c: Content::Flat(FC::Whole(rv)),
                });
                s.lent.insert(0, (x, k, *exclusive));
                Ok(true)
            }
            IStmt::Unlend(x, alive) => {
                let (x, alive) = (*x, *alive);
                let (k, exclusive) = s
                    .lent_of(x)
                    .ok_or_else(|| format!("{} is not lent", self.n(x)))?;
                if self.perm(s, alive)? != self.alive(k) {
                    return Err(format!(
                        "{} is not the token of the lifetime {} is lent for",
                        self.n(alive),
                        self.n(x)
                    ));
                }
                s.remove_perm(alive);
                s.lent.retain(|(y, _, _)| *y != x);
                if exclusive {
                    // the place now holds whatever the reference last held
                    let v = self.fresh()?;
                    s.set_local(x, Content::Flat(FC::Whole(v)));
                }
                Ok(true)
            }
            IStmt::Store(r, o, alive) => {
                let local = self.local(s, *r)?;
                match (self.st.ty_node(local.ty), &local.c) {
                    (TyNode::Ref(k, true, t), Content::Flat(FC::Whole(_))) => {
                        if !self.is_plain(t) {
                            return Err(format!(
                                "write through {}: the old value could not be discarded",
                                self.n(*r)
                            ));
                        }
                        if self.perm(s, *alive)? != self.alive(k) {
                            return Err(format!(
                                "write through {}: {} is not the token of its lifetime",
                                self.n(*r),
                                self.n(*alive)
                            ));
                        }
                        let (_, ty) = self.eval_op(s, *o)?;
                        if ty != t {
                            return Err(format!("write through {}: wrong type", self.n(*r)));
                        }
                        Ok(true)
                    }
                    _ => Err(format!("{} is not a whole exclusive reference", self.n(*r))),
                }
            }
            IStmt::Drop(p) => {
                let ty = self.place_ty(s, *p)?;
                if !self.d.is_discard(self.st, ty) {
                    return Err("drop requires Discard evidence".into());
                }
                if self.root_mode(s, *p) == Some(Mode::Shr) {
                    return Err("drop through a shared borrow".into());
                }
                self.hold_check(s, *p, false)?;
                if !matches!(self.own_fc(s, *p)?, FC::Whole(_)) {
                    return Err("drop requires a whole value".into());
                }
                self.set_fc(s, *p, FC::Moved)?;
                Ok(true)
            }
            IStmt::End(x) => {
                let x = *x;
                let local = self.local(s, x)?;
                let discardable = self.discardable(local.ty, &local.c, s.consumed.contains(&x));
                if self.mode_of(s, x).is_some_and(|m| m != Mode::Val) {
                    return Err(format!(
                        "end {}: a borrowed parameter or a held name does not leave scope",
                        self.n(x)
                    ));
                }
                self.hold_check(s, IPlace::Loc(x), false)?;
                if !discardable {
                    return Err(format!(
                        "end {}: it still holds a value that cannot be discarded",
                        self.n(x)
                    ));
                }
                s.remove_local(x);
                s.remove_consumed(x);
                Ok(true)
            }
            IStmt::Hold(x, m, p) => {
                // core.check.hold
                let (x, m, p) = (*x, *m, *p);
                if m == Mode::Val {
                    return Err(format!("hold {}: a hold is by & or &mut", self.n(x)));
                }
                let ty = self.place_ty(s, p)?;
                if m == Mode::Mut && self.root_mode(s, p) == Some(Mode::Shr) {
                    return Err(format!("hold {}: &mut of a place held by &", self.n(x)));
                }
                if m == Mode::Mut && self.lists.local_root(p).is_none() {
                    return Err(format!(
                        "hold {}: a static is never held by &mut",
                        self.n(x)
                    ));
                }
                self.hold_check(s, p, m == Mode::Shr)?;
                let FC::Whole(t) = self.read_fc(s, p)? else {
                    return Err(format!(
                        "hold {}: {} is not whole",
                        self.n(x),
                        self.place(p)
                    ));
                };
                if s.has_local(x) {
                    return Err(format!("{} is already declared", self.n(x)));
                }
                s.g.push(Local {
                    name: x,
                    ty,
                    c: Content::Flat(FC::Whole(t)),
                });
                self.hold_place(s, x, m, p, None)?;
                Ok(true)
            }
            IStmt::HoldCall {
                x,
                f,
                args,
                largs,
                binds,
            } => {
                // core.check.accessor
                let args = lists.args(*args);
                let largs = lists.largs(*largs);
                let keeps: Vec<_> = args
                    .iter()
                    .filter_map(|a| match a {
                        IArg::Shr(p) => Some((*p, Mode::Shr)),
                        IArg::Mut(p) => Some((*p, Mode::Mut)),
                        IArg::Val(_) => None,
                    })
                    .collect();
                let indices = self.capture_indices(s, &keeps)?;
                let (r, ty, finals) =
                    self.check_call(s, *f, args, largs, lists.names(*binds), CallKind::Accessor)?;
                let mode = self.sig_of(*f)?.ret_mode;
                let permissions = largs
                    .iter()
                    .filter(|(_, m)| *m != Mode::Val)
                    .copied()
                    .collect();
                if s.has_local(*x) {
                    return Err(format!("{} is already declared", self.n(*x)));
                }
                s.g.push(Local {
                    name: *x,
                    ty,
                    c: Content::Flat(FC::Whole(r)),
                });
                s.holds.push(Hold {
                    indices,
                    name: *x,
                    mode,
                    keeps,
                    permissions,
                    path: None,
                    payload: None,
                    finals,
                    entered: false,
                    mutable_loan: false,
                    token: None,
                    logical_results: Vec::new(),
                });
                Ok(true)
            }
            IStmt::Release(x) => {
                // core.check.release
                let x = *x;
                let Some(i) = s.holds.iter().position(|h| h.name == x) else {
                    return Err(format!(
                        "release {}: no hold of that name is in force",
                        self.n(x)
                    ));
                };
                if s.holds.iter().any(|g| {
                    g.name != x
                        && g.keeps
                            .iter()
                            .any(|(q, _)| self.lists.local_root(*q) == Some(x))
                }) {
                    return Err(format!(
                        "release {}: another hold still keeps it",
                        self.n(x)
                    ));
                }
                if let Some((k, _)) = s.holds[i].token
                    && s.perm(k).is_some()
                {
                    return Err(format!(
                        "release {}: the scope entered on {} has not been exited; its token {} is still held",
                        self.n(x),
                        self.n(x),
                        self.n(k)
                    ));
                }
                for &(_, key) in &s.holds[i].logical_results {
                    if let Node::Var(name) = self.st.node(key)
                        && (s.g.iter().any(|local| {
                            local.name != x
                                && !matches!(local.c, Content::Flat(FC::Moved))
                                && self.st.ty_mentions(local.ty, name)
                        }) || s.l.iter().any(|(_, ty)| self.st.ty_mentions(*ty, name)))
                    {
                        return Err(format!(
                            "release {}: a value or permission still carries the scope's key",
                            self.n(x)
                        ));
                    }
                }
                let content = self.local(s, x)?.c.whole();
                let h = s.holds.remove(i);
                if h.mode == Mode::Mut && content.is_none() {
                    return Err(format!("release {}: the place is not whole", self.n(x)));
                }
                s.remove_local(x);
                if h.mode == Mode::Mut
                    && let Some(t) = content
                {
                    match h.path {
                        Some(p) => self.update_part(s, p, t, Some(&h.indices))?,
                        None if h.payload.is_some() => {
                            let [(parent, Mode::Mut)] = h.keeps.as_slice() else {
                                return Err("invalid exclusive payload origin".into());
                            };
                            let latest = self.fresh()?;
                            self.update_part(s, *parent, latest, Some(&h.indices))?;
                        }
                        None => {
                            for f in h.finals {
                                let fact =
                                    self.st.subst(f, &mut |y| (y == FINAL_RESULT).then_some(t));
                                s.facts.push(fact);
                            }
                        }
                    }
                }
                Ok(true)
            }
            IStmt::Enter { v, f, x, binds } => {
                // core.check.enter
                let (v, f, x) = (*v, *f, *x);
                let Some(h) = s.hold_of(x) else {
                    return Err(format!("enter: {} is not a held place", self.n(x)));
                };
                if h.mode != Mode::Shr {
                    return Err(format!(
                        "enter: {} is held by &mut; a scope is entered on a place held by &",
                        self.n(x)
                    ));
                }
                if h.entered {
                    return Err(format!(
                        "enter: the scope of {} has already been entered",
                        self.n(x)
                    ));
                }
                let Some(ex) = self.lookup_function(f).and_then(|d| d.exit) else {
                    return Err(format!(
                        "enter: {} does not implement Scope::enter",
                        self.n(f)
                    ));
                };
                let inputs = lists.names(*binds);
                let callee = self.sig_of(f)?;
                let (logical_names, binds) = if inputs.len() == callee.gives.len() {
                    (&[][..], inputs)
                } else if inputs.len() == callee.gives.len() + callee.lresults.len() {
                    inputs.split_at(callee.lresults.len())
                } else {
                    return Err("enter: wrong number of result names".into());
                };
                let binds_lifetime = callee
                    .intrinsic
                    .is_some_and(crate::Intrinsic::lifetime_entry);
                let mutable_parent =
                    if callee.intrinsic == Some(crate::Intrinsic::BeginMutableLifetime) {
                        let Some(IPlace::Loc(parent)) = h.path else {
                            return Err(
                                "mutable lending requires a direct exclusive parent hold".into()
                            );
                        };
                        if !s
                            .hold_of(parent)
                            .is_some_and(|owner| owner.mode == Mode::Mut)
                        {
                            return Err("mutable lending requires an exclusive parent hold".into());
                        }
                        if s.holds.iter().any(|other| {
                            other.name != x
                                && other.keeps.iter().any(|(p, _)| {
                                    self.lists
                                        .local_root(*p)
                                        .is_some_and(|origin| origin == parent || origin == x)
                                })
                        }) {
                            return Err("another hold overlaps the mutable lending scope".into());
                        }
                        Some(parent)
                    } else {
                        None
                    };
                for (i, &name) in logical_names.iter().enumerate() {
                    if s.logical(name).is_some() || logical_names[..i].contains(&name) {
                        return Err("enter: a logical result name is already bound".into());
                    }
                }
                let Some(&k) = binds.last() else {
                    return Err("enter: the token is not named".into());
                };
                let (r, ty, _) = self.check_call(
                    s,
                    f,
                    &[IArg::Shr(IPlace::Loc(x))],
                    &[],
                    binds,
                    CallKind::Enter,
                )?;
                if s.has_local(v) {
                    return Err(format!("{} is already declared", self.n(v)));
                }
                if let Some(parent) = mutable_parent {
                    // Only the reference can reach the referent now. Its
                    // prior value says nothing about the restored place.
                    let unknown = self.fresh()?;
                    self.update_part(s, IPlace::Loc(parent), unknown, None)?;
                }
                s.g.push(Local {
                    name: v,
                    ty,
                    c: Content::Flat(FC::Whole(r)),
                });
                for h in &mut s.holds {
                    if h.name == x {
                        h.entered = true;
                        if let Some(parent) = mutable_parent {
                            h.mutable_loan = true;
                            h.keeps = vec![(IPlace::Loc(parent), Mode::Mut)];
                        }
                        h.token = Some((k, ex));
                        h.logical_results
                            .extend(self.lr.iter().enumerate().filter_map(|(i, &(_, key))| {
                                let binder = logical_names.get(i).copied();
                                (binder.is_some() || binds_lifetime).then_some((binder, key))
                            }));
                    }
                }
                Ok(true)
            }
        }
    }

    /// A loop is checked twice: once to find the locals and permissions an
    /// iteration changes, and once knowing nothing about those.
    fn check_loop(&mut self, l: Name, body: &IStmt, s: &mut Sym) -> Chk<bool> {
        let outer_conts = std::mem::take(&mut self.conts);
        let (fresh, outer_breaks) = (self.fresh, self.breaks.len());
        self.heads.push(l);

        // First pass. What it makes of names and breaks is thrown away.
        let mut first = s.clone();
        let ends = self.stmt(body, &mut first)?;
        let mut vs = Vec::new();
        let mut keys = Vec::new();
        {
            let backs = self
                .conts
                .iter()
                .filter(|(n, _)| *n == l)
                .map(|(_, b)| b)
                .chain(ends.then_some(&first));
            for back in backs {
                varying(s, back, &mut vs);
                for &(k, v) in &s.states {
                    if back.state(k) != Some(v) && !keys.contains(&k) {
                        keys.push(k);
                    }
                }
            }
        }
        self.conts.clear();
        self.breaks.truncate(outer_breaks);
        self.fresh = fresh;

        // Second pass, from an entry state that says nothing of them.
        for i in 0..s.g.len() {
            if vs.contains(&s.g[i].name) && s.g[i].c.whole().is_some() {
                s.g[i].c = Content::Flat(FC::Whole(self.fresh()?));
            }
        }
        for i in (0..s.states.len()).rev() {
            if keys.contains(&s.states[i].0) {
                s.states[i].1 = self.fresh()?;
            }
        }
        let entry = &*s;
        let mut second = entry.clone();
        let ends = self.stmt(body, &mut second)?;
        let backs = self
            .conts
            .iter()
            .filter(|(n, _)| *n == l)
            .map(|(_, b)| b)
            .chain(ends.then_some(&second));
        for back in backs {
            if !entry.shape_eq(back) {
                return Err(format!(
                    "loop {}: an iteration leaves places, permissions or holds in a different state",
                    self.n(l)
                ));
            }
            let mut changed = Vec::new();
            varying(entry, back, &mut changed);
            if !changed.iter().all(|x| vs.contains(x)) {
                return Err(format!(
                    "loop {}: the state does not settle (limit of this model)",
                    self.n(l)
                ));
            }
        }

        // The loop ends where a `break` of its label was: those of this
        // pass, the latest first, then any an enclosing loop of the same
        // label had already collected, which stay collected.
        let mut outs = Vec::new();
        let mut i = self.breaks.len();
        while i > outer_breaks {
            i -= 1;
            if self.breaks[i].0 == l {
                outs.push(self.breaks.remove(i).1);
            }
        }
        for (n, b) in self.breaks[..outer_breaks].iter().rev() {
            if *n == l {
                outs.push(b.clone());
            }
        }
        // a `continue` of an enclosing loop met in this body goes on to
        // that loop
        let mut conts = outer_conts;
        conts.extend(self.conts.drain(..).filter(|(n, _)| *n != l));
        self.conts = conts;
        self.heads.pop();
        let what = format!("loop {}", self.n(l));
        self.join_all(&what, outs, s)
    }
}

impl<'p> Worker<'p> {
    /// A function definition.
    pub fn check_fn(&mut self, d: &Decls<'p>, f: &'p FnDecl, sig: &Sig) -> Chk<()> {
        self.check_fn_with_context(d, f, sig, None, None)
    }
    fn check_fn_with_context(
        &mut self,
        d: &Decls<'p>,
        f: &'p FnDecl,
        sig: &Sig,
        source: Option<&'p crate::source_fact_scope::Code>,
        function_lookups: Option<&mut Vec<Name>>,
    ) -> Chk<()> {
        if let Some(code) = source {
            if f.typed_postcondition.is_some() {
                return Err("source fact scope: typed certificates require the typed source-control checker".into());
            }
            code.validate()?;
            if !f.body.as_ref().is_some_and(|body| code.agrees(body)) {
                return Err("source fact scope: metadata does not erase to the exact body".into());
            }
        }

        if std::iter::once(sig.ret)
            .chain(sig.params.iter().map(|p| p.ty))
            .chain(sig.needs.iter().map(|p| p.ty))
            .chain(sig.gives.iter().map(|(_, t)| *t))
            .any(|t| !d.type_prepared(&d.store, t.0))
        {
            return Err("function signature has an unbound or unprepared generic type".into());
        }
        for (p, pd) in sig.params.iter().zip(&f.params) {
            if p.mode == Mode::Val && d.store.is_unsized(p.ty.0) {
                return Err(format!(
                    "parameter {}: a value of an unsized type is not passed by value",
                    pd.name
                ));
            }
        }
        if sig.exit.is_some() && sig.is_exit {
            return Err(format!("{} implements both enter and exit", f.name));
        }
        let Some(body) = &f.body else { return Ok(()) };
        if sig.ret_mode != Mode::Val {
            fn payload_return(body: &Stmt, bindings: &[String]) -> bool {
                match body {
                    Stmt::ReturnPlace(crate::Place::Loc(name), _) => bindings.contains(name),
                    Stmt::Block(stmts) => {
                        let mut code = stmts.iter().filter(|s| !matches!(s, Stmt::Skip));
                        match (code.next(), code.next(), code.next(), code.next()) {
                            (Some(s), None, None, None) => payload_return(s, bindings),
                            (
                                Some(Stmt::Var(name, _)),
                                Some(Stmt::Assign(
                                    crate::Place::Loc(dst),
                                    crate::RVal::Call(..) | crate::RVal::Instance(..),
                                )),
                                Some(Stmt::CaseE(
                                    crate::Operand::Move(crate::Place::Loc(value)),
                                    arms,
                                )),
                                None,
                            ) => name == dst && dst == value && arms.is_empty(),
                            _ => false,
                        }
                    }
                    _ => false,
                }
            }
            fn direct_projection(body: &Stmt) -> bool {
                match body {
                    Stmt::ReturnPlace(..) => true,
                    Stmt::CasePlace(CaseAccess::ShareBound, crate::Place::Loc(_), arms) => {
                        arms.iter().all(|arm| payload_return(&arm.body, &arm.binds))
                    }
                    Stmt::Ite(_, yes, no) => direct_projection(yes) && direct_projection(no),
                    Stmt::CaseE(_, arms) => matches!(arms.as_slice(), [yes, no] if
                        yes.variant == "true" && no.variant == "false" &&
                        yes.binds.is_empty() && no.binds.is_empty() &&
                        direct_projection(&yes.body) && direct_projection(&no.body)),
                    Stmt::Block(stmts) => {
                        let mut body = stmts.iter().filter(|s| !matches!(s, Stmt::Skip));
                        body.next().is_some_and(direct_projection) && body.next().is_none()
                    }
                    _ => false,
                }
            }
            fn projection_prefix(s: &Stmt) -> bool {
                match s {
                    Stmt::Skip
                    | Stmt::Var(..)
                    | Stmt::Drop(..)
                    | Stmt::End(..)
                    | Stmt::Assign(..) => true,
                    Stmt::Block(statements) => statements.iter().all(projection_prefix),
                    _ => false,
                }
            }
            fn bound_projection(body: &Stmt, bindings: &[String]) -> bool {
                if payload_return(body, bindings) {
                    return true;
                }
                let Stmt::Block(stmts) = body else {
                    return false;
                };
                let mut code = stmts.iter().rev().filter(|s| !matches!(s, Stmt::Skip));
                code.next()
                    .is_some_and(|last| bound_projection(last, bindings))
                    && code.all(projection_prefix)
            }
            fn exclusive_projection(body: &Stmt, parent: &str) -> bool {
                match body {
                    Stmt::CasePlace(
                        CaseAccess::Borrow(Mode::Mut),
                        crate::Place::Loc(name),
                        arms,
                    ) => {
                        name == parent
                            && arms.iter().all(|arm| {
                                arm.binds.len() <= 1
                                    && (bound_projection(&arm.body, &arm.binds)
                                        || (arm.binds.is_empty()
                                            && exclusive_projection(&arm.body, parent)))
                            })
                    }
                    Stmt::Block(stmts) => {
                        let mut code = stmts.iter().rev().filter(|s| !matches!(s, Stmt::Skip));
                        code.next()
                            .is_some_and(|last| exclusive_projection(last, parent))
                            && code.all(projection_prefix)
                    }
                    _ => false,
                }
            }
            let direct = match (sig.ret_mode, f.params.as_slice()) {
                (Mode::Mut, params) => {
                    let mut borrowed = params.iter().filter(|p| p.mode != Mode::Val);
                    matches!((borrowed.next(), borrowed.next()), (Some(p), None) if p.mode == Mode::Mut && exclusive_projection(body, &p.name))
                        && f.gives_p.is_empty()
                        && f.gives.is_empty()
                        && f.needs.is_empty()
                }
                (Mode::Shr, _) => {
                    direct_projection(body) && sig.params.iter().all(|p| p.mode != Mode::Mut)
                }
                _ => false,
            };
            if !direct
                || d.store.is_unsized(sig.ret.0)
                || !sig.lresults.is_empty()
                || sig
                    .params
                    .iter()
                    .enumerate()
                    .any(|(i, p)| sig.params[..i].iter().any(|q| q.name == p.name))
                || sig.needs.iter().any(|p| p.mode == Mode::Mut)
                || sig.gives_p_final.contains(&true)
            {
                return Err("this accessor body requires a restoration certificate".into());
            }
        }
        if sig.perm_param {
            return Err("a permission is not a runtime parameter".to_string());
        }
        self.store.clear();
        self.search.reset();
        self.scope.reset(&d.names);
        self.lists.clear();
        let mut lower = Lower {
            names: &d.names,
            scope: &mut self.scope,
            store: &mut self.store,
            lists: &mut self.lists,
        };
        let body = match source {
            Some(code) => lower.source_stmt(code),
            None => lower.stmt(body),
        };

        let st = &mut self.store;
        let mut param_terms = Binds::with_capacity(sig.params.len() + sig.needs.len());
        for p in &sig.params {
            param_terms.push((p.name, st.var(p.entry)));
        }
        for p in &sig.needs {
            param_terms.push((p.name, st.var(p.entry)));
        }
        let mut entry = |x: Name| find(&param_terms, x);
        let mut s = Sym {
            g: sig
                .params
                .iter()
                .zip(&param_terms)
                .map(|(p, (_, v))| Local {
                    name: p.name,
                    ty: st.import_ty(&d.store, p.ty),
                    c: Content::Flat(FC::Whole(*v)),
                })
                .collect(),
            l: sig
                .needs
                .iter()
                .map(|p| (p.name, st.import_ty_idx(&d.store, p.ty, &mut entry)))
                .collect(),
            // the model's list is in the order of the permission
            // parameters, the first first: here the first is last
            states: sig
                .needs
                .iter()
                .rev()
                .map(|p| (Key::Token(p.name), st.var(p.entry)))
                .collect(),
            facts: sig
                .needs_p
                .iter()
                .map(|p| st.import(&d.store, *p, &mut entry))
                .collect(),
            ..Sym::default()
        };
        if source.is_some() {
            s.source_facts = Some(crate::source_fact_scope::State::new(s.facts.len()));
        }
        let mut cx = Cx {
            d,
            sig,
            st,
            search: &mut self.search,
            scope: &self.scope,
            lists: &self.lists,
            function_lookups,
            fresh: 0,
            breaks: Vec::new(),
            conts: Vec::new(),
            heads: Vec::new(),
            borrowed: sig
                .needs
                .iter()
                .filter(|p| p.mode != Mode::Val)
                .map(|p| p.name)
                .collect(),
            param_terms,
            m: Binds::new(),
            lb: Binds::new(),
            muts: Vec::new(),
            all: Vec::new(),
            lr: Binds::new(),
            later: Binds::new(),
            names: Vec::new(),
        };
        if cx.stmt(&body, &mut s)? {
            return Err("control reaches the end of the function without a return".to_string());
        }
        Ok(())
    }
}

/// Every function of a program, on as many threads as the machine has.
pub fn check_program(prog: &Program) -> Chk<()> {
    check_program_on(prog, 0)
}

/// Statements a thread should have to itself before it is worth starting:
/// starting one costs about what checking a few hundred statements does.
const WORTH_A_THREAD: usize = 2000;

/// The length of a function, near enough to decide how many threads to use.
fn weight(f: &FnDecl) -> usize {
    match &f.body {
        Some(Stmt::Block(stmts)) => stmts.len(),
        Some(_) => 1,
        None => 0,
    }
}

/// Every function of a program on `threads` threads; 0 means as many as the
/// machine has. The answer does not depend on the number: if functions are
/// rejected, the error is that of the first in the program's order.
pub fn check_program_on(prog: &Program, threads: usize) -> Chk<()> {
    check_program_impl(prog, threads, &[], None)
}

pub(crate) fn check_program_with_sources(
    prog: &Program,
    threads: usize,
    sources: &[crate::source_fact_scope::ScopedFunction],
    memo: Option<&mut crate::check_memo::CheckMemo>,
) -> Chk<()> {
    check_program_impl(prog, threads, sources, memo)
}

/// Revalidate declarations and check bodies whose receipts cannot be replayed.
pub fn check_program_with_memo(
    prog: &Program,
    threads: usize,
    memo: &mut crate::check_memo::CheckMemo,
) -> Chk<()> {
    check_program_impl(prog, threads, &[], Some(memo))
}

fn check_program_impl(
    prog: &Program,
    threads: usize,
    sources: &[crate::source_fact_scope::ScopedFunction],
    mut memo: Option<&mut crate::check_memo::CheckMemo>,
) -> Chk<()> {
    crate::typed_postcondition::check_requirement_coverage(prog)?;
    let mut source_ids = std::collections::BTreeSet::new();
    for source in sources {
        if !source_ids.insert(source.declaration) {
            return Err("source fact scope: duplicate source declaration".into());
        }
        source.declaration.validate(prog, &source.code)?;
    }
    let mut logic = (!prog.logical_definitions.is_empty()
        || prog.structs.iter().any(|d| d.model_origin.is_some())
        || prog.enums.iter().any(|d| d.model_origin.is_some())
        || prog
            .generics
            .enums
            .iter()
            .any(|d| d.definition.model_origin.is_some())
        || prog
            .generics
            .structs
            .iter()
            .any(|d| d.definition.model_origin.is_some())
        || prog.fns.iter().any(|f| f.typed_postcondition.is_some())
        || prog
            .generics
            .functions
            .iter()
            .any(|f| f.definition.typed_postcondition.is_some())
        || prog.generics.traits.iter().any(|t| {
            t.logical_interface.is_some()
                || !t.logical_models.is_empty()
                || t.logical_self_snapshot
                || t.members
                    .iter()
                    .any(|m| m.definition.typed_postcondition.is_some())
        })
        || prog.generics.impls.iter().any(|d| {
            d.logical_witness.is_some()
                || d.members
                    .iter()
                    .any(|m| m.definition.typed_postcondition.is_some())
        }))
    .then(|| crate::proof_kernel::CheckedLogicEnv::new(prog.logical_definitions.clone()))
    .transpose()?;
    if let Some(environment) = &mut logic {
        crate::runtime_model::validate(environment, prog)?;
        crate::logical_witness::check(environment, prog)?;
        for f in &prog.fns {
            crate::typed_postcondition::check(environment, prog, f, &[], &[])
                .map_err(|e| format!("{}: {e}", f.name))?;
        }
    }
    if let Some(environment) = &mut logic {
        for f in &prog.generics.functions {
            crate::typed_postcondition::check(
                environment,
                prog,
                &f.definition,
                &f.parameters,
                &f.bounds,
            )
            .map_err(|e| format!("{}: {e}", f.definition.name))?;
        }
    }
    if let Some(environment) = &mut logic {
        use crate::generics::{
            calls::member_scope,
            declarations::{impl_scope, trait_scope},
        };
        for declaration in &prog.generics.traits {
            for member in &declaration.members {
                if member.definition.typed_postcondition.is_none() {
                    continue;
                }
                let scope = member_scope(&trait_scope(declaration), member);
                if member.definition.body.is_none() {
                    crate::typed_postcondition::check_declaration(
                        environment,
                        prog,
                        &member.definition,
                        &scope.parameters,
                        &scope.bounds,
                    )?;
                } else {
                    crate::typed_postcondition::check(
                        environment,
                        prog,
                        &member.definition,
                        &scope.parameters,
                        &scope.bounds,
                    )?;
                }
            }
        }
        for implementation in &prog.generics.impls {
            for member in &implementation.members {
                if member.definition.typed_postcondition.is_none() {
                    continue;
                }
                let scope = member_scope(&impl_scope(implementation), member);
                crate::typed_postcondition::check(
                    environment,
                    prog,
                    &member.definition,
                    &scope.parameters,
                    &scope.bounds,
                )?;
            }
        }
    }

    for f in prog.fns.iter().chain(
        prog.generics
            .functions
            .iter()
            .chain(
                prog.generics
                    .impls
                    .iter()
                    .flat_map(|implementation| &implementation.members),
            )
            .map(|function| &function.definition),
    ) {
        f.check_trust()?;
    }
    crate::resource_steps::check(prog)?;
    for f in &prog.fns {
        crate::intrinsics::check(prog, f, &Default::default())?;
    }
    for f in &prog.generics.functions {
        if f.definition.intrinsic.is_some() {
            let scope = crate::generics::calls::member_scope(&Default::default(), f);
            crate::intrinsics::check(prog, &f.definition, &scope)?;
        }
    }
    for member in prog.generics.impls.iter().flat_map(|d| &d.members) {
        if member.definition.intrinsic.is_some() || member.definition.resource_step {
            return Err(
                "an intrinsic or erased resource-step binding requires a free declaration".into(),
            );
        }
    }
    if let Some(member) = prog
        .generics
        .traits
        .iter()
        .flat_map(|t| &t.members)
        .find(|member| {
            member.definition.trusted.is_some()
                || member.definition.intrinsic.is_some()
                || member.definition.resource_step
        })
    {
        return Err(format!(
            "{}: a trait member cannot declare a trusted body",
            member.definition.name
        ));
    }

    if prog.generics.is_empty() && !has_trait_values(prog) {
        let scoped = sources
            .iter()
            .map(|s| match s.declaration {
                crate::source_fact_scope::Declaration::Ordinary(i) => {
                    Ok((i, (s.diagnostic_name.clone(), s.code.clone())))
                }
                _ => Err("source fact scope: template in an ordinary program".to_string()),
            })
            .collect::<Result<std::collections::BTreeMap<_, _>, _>>()?;
        check_prepared(prog, threads, &[], &[], &Default::default(), &scoped, memo)
    } else {
        for prepared in crate::generics::prepare::prepare(prog)? {
            let mut scoped = std::collections::BTreeMap::new();
            for (identity, index) in &prepared.bodies {
                if let Some(source) = sources.iter().find(|s| s.declaration == *identity) {
                    let function = &prepared.program.fns[*index];
                    let body = function
                        .body
                        .as_ref()
                        .ok_or("source fact scope: prepared body is missing")?;
                    scoped.insert(
                        *index,
                        (source.diagnostic_name.clone(), source.code.prepared(body)?),
                    );
                }
            }
            check_prepared(
                &prepared.program,
                threads,
                &prepared.abstract_types,
                &prepared.discard_types,
                &prepared.shape_slots,
                &scoped,
                memo.as_deref_mut(),
            )?;
        }
        Ok(())
    }
}

/// Whether a program builds, takes apart or names a trait value type: those
/// are prepared even in a program with no generic declaration.
pub fn has_trait_values(prog: &Program) -> bool {
    serde_json::to_string(prog).is_ok_and(|text| text.contains("\"Exist"))
}

fn check_prepared(
    prog: &Program,
    threads: usize,
    abstract_types: &[crate::syntax::TypeParameter],
    discard_types: &[(String, bool)],
    shape_slots: &std::collections::BTreeMap<String, Vec<String>>,
    sources: &std::collections::BTreeMap<usize, (String, crate::source_fact_scope::Code)>,
    mut memo: Option<&mut crate::check_memo::CheckMemo>,
) -> Chk<()> {
    crate::generics::declarations::target_widths(prog)?;
    let d = Decls::with_generic_evidence(prog, abstract_types, discard_types, shape_slots);
    // static.class: a static holds no permission and no linear value
    for (s, sd) in d.statics.iter().zip(&prog.statics) {
        if sd.ty == crate::Ty::Str {
            if sd.is_mut {
                return Err("a text literal is immutable".into());
            }
            if !matches!(sd.init, crate::Term::Bytes(_)) {
                return Err("a text static needs a UTF-8 literal".into());
            }
        } else if !d.is_plain(&d.store, s.ty.0) {
            return Err(format!("static {}: its type is not plain", sd.name));
        }
    }
    let foreign = crate::foreign::Interface::new(prog);
    let plan = memo
        .as_deref_mut()
        .map(|memo| memo.plan(prog, abstract_types, discard_types, shape_slots, sources));
    let pending = plan.as_ref().map(|plan| &plan.pending);
    let n = pending.map_or(prog.fns.len(), Vec::len);
    let work: usize = match pending {
        Some(pending) => pending.iter().map(|&i| weight(&prog.fns[i])).sum(),
        None => prog.fns.iter().map(weight).sum(),
    };
    let threads = match threads {
        0 => std::thread::available_parallelism().map_or(1, |t| t.get()),
        t => t,
    }
    .min(work / WORTH_A_THREAD)
    .min(n)
    .max(1);
    // Functions are handed out in batches: small enough that threads finish
    // together, large enough that the shared counter is rarely touched.
    let batch = (n / (threads * 8)).clamp(1, 16);

    let next = AtomicUsize::new(0);
    let first_bad = AtomicUsize::new(usize::MAX);
    let error: Mutex<Option<(usize, String)>> = Mutex::new(None);
    let work = || {
        let mut worker = Worker::default();
        let mut lookups = Vec::new();
        let mut receipts = Vec::new();
        loop {
            let start = next.fetch_add(batch, Ordering::Relaxed);
            if start >= n {
                break;
            }
            for slot in start..(start + batch).min(n) {
                let i = pending.map_or(slot, |items| items[slot]);
                // a function after one already rejected cannot be the first
                if i > first_bad.load(Ordering::Relaxed) {
                    continue;
                }
                let source = sources.get(&i).map(|(_, code)| code);
                let result =
                    foreign.check_definition(&prog.fns[i]).and_then(|()| {
                        if let Some(plan) = &plan {
                            worker.check_fn_with_context(
                                &d,
                                &prog.fns[i],
                                &d.fns[i],
                                source,
                                Some(&mut lookups),
                            )?;
                            lookups.sort_unstable_by_key(|n| n.index());
                            lookups.dedup();
                            receipts.push(plan.receipt(
                                i,
                                lookups.drain(..).map(|n| worker.scope.show(&d.names, n)),
                            ));
                            Ok(())
                        } else {
                            worker.check_fn_with_context(&d, &prog.fns[i], &d.fns[i], source, None)
                        }
                    });
                if let Err(e) = result {
                    lookups.clear();
                    first_bad.fetch_min(i, Ordering::Relaxed);
                    let mut slot = error.lock().unwrap_or_else(|p| p.into_inner());
                    if slot.as_ref().is_none_or(|(j, _)| i < *j) {
                        *slot = Some((i, e));
                    }
                }
            }
        }
        receipts
    };
    let receipts = std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for _ in 1..threads {
            workers.push(scope.spawn(work));
        }
        let mut receipts = work();
        for worker in workers {
            receipts.extend(worker.join().unwrap());
        }
        receipts
    });
    match error.into_inner().unwrap_or_else(|p| p.into_inner()) {
        Some((i, e)) => Err(format!(
            "{}: {e}",
            sources
                .get(&i)
                .map_or(prog.fns[i].name.as_str(), |(name, _)| name.as_str())
        )),
        None => {
            if let Some(memo) = memo {
                memo.record(receipts);
            }
            Ok(())
        }
    }
}
