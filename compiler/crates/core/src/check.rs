//! The core checker: `D; J; G; L |- s` of chapter 13.
//!
//! It decides what `reference::check` decides, which is what
//! `lean/Proverb/Check.lean` decides; `cargo xtask diff-core` compares all
//! three. The reference passes its state by value and is written to be read
//! beside the model. This one is written to be fast:
//!
//! * names are numbers and terms and types are ids (`intern`, `store`), so
//!   the comparisons the rules make are comparisons of integers;
//! * one state is changed in place, and copied only where control divides;
//! * a function is checked against the declarations alone, with stores and
//!   buffers its thread reuses, so functions are checked in parallel.

use crate::decls::{Decls, Sig, StructD};
use crate::intern::{ADD, ALIVE, DIV, EQ, HOLE, LT, MUL, NE, Name, RESULT, SUB, Scope, UNIT};
use crate::ir::{IArg, IArm, IOperand, IPlace, IRVal, IStmt, Lists, Lower};
use crate::search::Search;
use crate::store::{Binds, G, Node, Store, TermId, TyId, TyNode, find};
use crate::syntax::{FnDecl, Mode, Program, Stmt};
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

#[derive(Debug, Clone, PartialEq, Eq)]
enum Content {
    Flat(FC),
    Opened(Vec<(Name, FC)>),
}

impl Content {
    /// The content as one piece, if it is one: an open place whose every
    /// field is moved-out is moved-out.
    fn flat(&self) -> Option<FC> {
        match self {
            Content::Flat(fc) => Some(*fc),
            Content::Opened(fs) if fs.iter().all(|(_, c)| *c == FC::Moved) => Some(FC::Moved),
            Content::Opened(_) => None,
        }
    }

    fn is_whole(&self) -> bool {
        matches!(self, Content::Flat(FC::Whole(_)))
    }

    /// Equality after the reading `flat` gives.
    fn same(&self, other: &Content) -> bool {
        match (self.flat(), other.flat()) {
            (Some(a), Some(b)) => a == b,
            (None, None) => self == other,
            _ => false,
        }
    }

    fn shape_eq(&self, other: &Content) -> bool {
        match (self.flat(), other.flat()) {
            (Some(a), Some(b)) => a.shape_eq(b),
            (None, None) => match (self, other) {
                (Content::Opened(xs), Content::Opened(ys)) => {
                    xs.len() == ys.len()
                        && xs
                            .iter()
                            .zip(ys)
                            .all(|((f, x), (g, y))| f == g && x.shape_eq(*y))
                }
                _ => false,
            },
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

/// The symbolic state.
#[derive(Debug, Clone, Default)]
struct Sym {
    g: Vec<Local>,
    l: Vec<(Name, TyId)>,
    facts: Vec<TermId>,
    /// locals lent for a lifetime, the latest first: the key, and whether
    /// exclusively
    lent: Vec<(Name, TermId, bool)>,
}

impl Sym {
    fn shape_eq(&self, other: &Sym) -> bool {
        self.g.len() == other.g.len()
            && self
                .g
                .iter()
                .zip(&other.g)
                .all(|(x, y)| x.name == y.name && x.ty == y.ty && x.c.shape_eq(&y.c))
            && self.l.iter().all(|e| other.l.contains(e))
            && other.l.iter().all(|e| self.l.contains(e))
            && self.lent == other.lent
    }

    fn find(&self, x: Name) -> Option<&Local> {
        self.g.iter().find(|l| l.name == x)
    }

    fn has_local(&self, x: Name) -> bool {
        self.g.iter().any(|l| l.name == x)
    }

    fn set_local(&mut self, x: Name, c: Content) {
        let mut same = self.g.iter_mut().filter(|l| l.name == x);
        // one local has a name, unless the arms of a case reused it
        if let Some(first) = same.next() {
            for other in same {
                other.c = c.clone();
            }
            first.c = c;
        }
    }

    fn perm(&self, k: Name) -> Option<TyId> {
        self.l.iter().find(|(n, _)| *n == k).map(|(_, t)| *t)
    }

    fn remove_perm(&mut self, k: Name) {
        self.l.retain(|(n, _)| *n != k);
    }

    fn lent_of(&self, x: Name) -> Option<(TermId, bool)> {
        self.lent
            .iter()
            .find(|(y, _, _)| *y == x)
            .map(|(_, k, e)| (*k, *e))
    }
}

/// The locals whose content differs between a loop's entry and a back edge.
fn varying(entry: &Sym, back: &Sym, out: &mut Vec<Name>) {
    for (x, y) in entry.g.iter().zip(&back.g) {
        if !x.c.same(&y.c) {
            out.push(x.name);
        }
    }
}

fn overlaps(p: IPlace, q: IPlace) -> bool {
    match (p, q) {
        (IPlace::Loc(x), q) => x == q.root(),
        (p, IPlace::Loc(y)) => p.root() == y,
        (IPlace::Field(x, f), IPlace::Field(y, g)) => x == y && f == g,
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

struct Cx<'a, 'p> {
    d: &'a Decls<'p>,
    sig: &'a Sig,
    st: &'a mut Store,
    search: &'a mut Search,
    scope: &'a Scope<'p>,
    lists: &'a Lists,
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
    /// each parameter with the term for the value it came in with
    param_terms: Binds,
    // buffers of one call
    m: Binds,
    lb: Binds,
    muts: Vec<IPlace>,
    all: Vec<IPlace>,
}

impl<'a, 'p> Cx<'a, 'p> {
    fn n(&self, x: Name) -> String {
        self.scope.show(&self.d.names, x)
    }

    fn place(&self, p: IPlace) -> String {
        match p {
            IPlace::Loc(x) => self.n(x),
            IPlace::Field(x, f) => format!("{}.{}", self.n(x), self.n(f)),
        }
    }

    fn term(&self, t: TermId) -> String {
        match self.st.node(t) {
            Node::Var(x) | Node::Const(x) => self.n(x),
            Node::Nat(n) => n.to_string(),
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
            TyNode::Int(w) => format!("i{w}"),
            TyNode::Bool => "bool".to_string(),
            TyNode::Unit => "()".to_string(),
            TyNode::Ptr(u) => format!("Ptr<{}>", self.ty(u)),
            TyNode::Named(n) => self.n(n),
            TyNode::Perm(k, i) => format!("{}({})", self.n(k), self.term(i)),
            TyNode::Ref(k, false, u) => format!("Ref<{}, {}>", self.term(k), self.ty(u)),
            TyNode::Ref(k, true, u) => format!("RefMut<{}, {}>", self.term(k), self.ty(u)),
        }
    }

    fn fresh(&mut self) -> Chk<TermId> {
        let name = Name::fresh(self.fresh).ok_or("the checker ran out of names")?;
        self.fresh += 1;
        Ok(self.st.var(name))
    }

    fn param_mode(&self, x: Name) -> Option<Mode> {
        self.sig.params.iter().find(|p| p.name == x).map(|p| p.mode)
    }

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

    fn struct_of(&self, t: TyId) -> Chk<&'a StructD> {
        match self.st.ty_node(t) {
            TyNode::Named(n) => self
                .d
                .struct_(n)
                .ok_or_else(|| format!("{} is not a struct", self.n(n))),
            _ => Err("not a struct type".to_string()),
        }
    }

    fn is_copy(&self, t: TyId) -> bool {
        self.d.is_copy(self.st.ty_node(t))
    }

    fn is_plain(&self, t: TyId) -> bool {
        self.d.is_plain(self.st.ty_node(t))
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

    fn place_ty(&mut self, s: &Sym, p: IPlace) -> Chk<TyId> {
        match p {
            IPlace::Loc(x) => Ok(self.local(s, x)?.ty),
            IPlace::Field(x, f) => {
                let t = self.local(s, x)?.ty;
                let decl = self.struct_of(t)?;
                let (_, ft) = decl
                    .fields
                    .iter()
                    .find(|(g, _)| *g == f)
                    .ok_or_else(|| format!("no field {} in {}", self.n(f), self.n(x)))?;
                Ok(self.st.import_ty(&self.d.store, *ft))
            }
        }
    }

    /// The content of a place, for reading.
    fn read_fc(&mut self, s: &Sym, p: IPlace) -> Chk<FC> {
        match p {
            IPlace::Loc(x) => self
                .local(s, x)?
                .c
                .flat()
                .ok_or_else(|| format!("{} is open", self.n(x))),
            IPlace::Field(x, f) => match &self.local(s, x)?.c {
                Content::Flat(FC::Whole(t)) => Ok(FC::Whole(self.proj(*t, f)?)),
                Content::Flat(FC::Moved) => Ok(FC::Moved),
                Content::Flat(FC::Held(_)) => Err(format!("{} is not a struct", self.n(x))),
                Content::Opened(fs) => fs
                    .iter()
                    .find(|(g, _)| *g == f)
                    .map(|(_, c)| *c)
                    .ok_or_else(|| format!("no field {} in {}", self.n(f), self.n(x))),
            },
        }
    }

    /// The content of a place that is about to be changed.
    fn own_fc(&mut self, s: &Sym, p: IPlace) -> Chk<FC> {
        if let IPlace::Field(x, f) = p
            && self.local(s, x)?.c.is_whole()
        {
            return Err(self.whole(x, f));
        }
        self.read_fc(s, p)
    }

    fn whole(&self, x: Name, f: Name) -> String {
        let x = self.n(x);
        format!("{x} is whole: unpack it before changing {x}.{}", self.n(f))
    }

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
        }
        Ok(())
    }

    /// A place that is lent may be read if lent shared, and nothing else.
    fn lent_check(&self, s: &Sym, x: Name, reading: bool) -> Chk<()> {
        match s.lent_of(x) {
            Some((_, exclusive)) if !(reading && !exclusive) => Err(format!(
                "{} is lent for a lifetime and cannot be used this way until it ends",
                self.n(x)
            )),
            _ => Ok(()),
        }
    }

    fn eval_op(&mut self, s: &mut Sym, o: IOperand) -> Chk<(TermId, TyId)> {
        match o {
            IOperand::Nat(n) => {
                if n > u64::from(u32::MAX) {
                    return Err("runtime integer literal is outside u32".to_string());
                }
                Ok((self.st.nat(n), self.st.ty(TyNode::Int(32))))
            }
            IOperand::Bool(b) => Ok((self.st.boolean(b), self.st.ty(TyNode::Bool))),
            IOperand::Unit => Ok((self.st.konst(UNIT), self.st.ty(TyNode::Unit))),
            IOperand::Copy(p) => {
                let ty = self.place_ty(s, p)?;
                if !self.is_copy(ty) {
                    return Err("copy of a place whose type is not Copy".to_string());
                }
                self.lent_check(s, p.root(), true)?;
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
                if self.param_mode(p.root()) == Some(Mode::Shr) {
                    return Err(format!("move out of a place held by &: {}", self.place(p)));
                }
                self.lent_check(s, p.root(), false)?;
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

    /// The runtime arguments of a call. Fills `m` with the callee's
    /// parameters, and `muts` and `all` with the places borrowed.
    fn pass_args(&mut self, s: &mut Sym, callee: &Sig, args: &[IArg]) -> Chk<()> {
        if callee.params.len() != args.len() {
            return Err("wrong number of arguments".to_string());
        }
        self.m.clear();
        self.muts.clear();
        self.all.clear();
        for (pm, arg) in callee.params.iter().zip(args) {
            let want = self.st.import_ty(&self.d.store, pm.ty);
            let wrong = |cx: &Self| format!("argument for {} has the wrong type", cx.n(pm.name));
            match *arg {
                IArg::Val(o) => {
                    if pm.mode != Mode::Val {
                        return Err(format!("argument for {} must be borrowed", self.n(pm.name)));
                    }
                    let (t, ty) = self.eval_op(s, o)?;
                    // a lifetime parameter of the callee is bound by the type of a reference passed
                    if !self.st.match_ty(want, &callee.lparams, ty, &mut self.m) {
                        return Err(wrong(self));
                    }
                    self.m.push((pm.name, t));
                }
                IArg::Shr(p) => {
                    if pm.mode != Mode::Shr {
                        return Err(format!(
                            "argument for {} is not taken by &",
                            self.n(pm.name)
                        ));
                    }
                    if self.place_ty(s, p)? != want {
                        return Err(wrong(self));
                    }
                    self.lent_check(s, p.root(), true)?;
                    match self.read_fc(s, p)? {
                        FC::Whole(t) => {
                            self.m.push((pm.name, t));
                            self.all.push(p);
                        }
                        _ => return Err(format!("&{}: the place is not whole", self.place(p))),
                    }
                }
                IArg::Mut(p) => {
                    if pm.mode != Mode::Mut {
                        return Err(format!(
                            "argument for {} is not taken by &mut",
                            self.n(pm.name)
                        ));
                    }
                    if self.param_mode(p.root()) == Some(Mode::Shr) {
                        return Err("&mut of a place held by &".to_string());
                    }
                    if self.place_ty(s, p)? != want {
                        return Err(wrong(self));
                    }
                    self.lent_check(s, p.root(), false)?;
                    match self.own_fc(s, p)? {
                        FC::Whole(t) => {
                            let v = self.fresh()?;
                            self.set_fc(s, p, FC::Whole(v))?;
                            self.m.push((pm.name, t));
                            self.m.push((pm.fin, v));
                            self.muts.push(p);
                            self.all.push(p);
                        }
                        _ => {
                            return Err(format!("&mut {}: the place is not whole", self.place(p)));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Pass the permission arguments of a call or step. The callee's logical
    /// parameters are found by matching the needed types against the types
    /// held; their values go to `lb`.
    fn pass_perms(&mut self, s: &mut Sym, callee: &Sig, largs: &[(Name, Mode)]) -> Chk<()> {
        if callee.needs.len() != largs.len() {
            return Err("wrong number of permission arguments".to_string());
        }
        if largs.iter().enumerate().any(|(i, (k, mode))| {
            largs[..i]
                .iter()
                .any(|(other, prior)| other == k && (*mode != Mode::Shr || *prior != Mode::Shr))
        }) {
            return Err("an exclusive permission argument aliases another argument".into());
        }
        self.lb.clear();
        for (pp, &(k, mode)) in callee.needs.iter().zip(largs) {
            let m = &self.m;
            let want = self
                .st
                .import_ty_idx(&self.d.store, pp.ty, &mut |x| find(m, x));
            if mode != pp.mode {
                return Err(format!(
                    "permission {} is passed in the wrong mode",
                    self.n(k)
                ));
            }
            let have = self.perm(s, k)?;
            let matched = match (self.st.ty_node(want), self.st.ty_node(have)) {
                (TyNode::Perm(kw, iw), TyNode::Perm(kh, ih)) if kw == kh => {
                    self.st.match_term(iw, &callee.lparams, ih, &mut self.lb)
                }
                _ => false,
            };
            if !matched {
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
                s.remove_perm(k);
            }
        }
        Ok(())
    }

    fn check_call(
        &mut self,
        s: &mut Sym,
        f: Name,
        args: &[IArg],
        largs: &[(Name, Mode)],
        binds: &[Name],
    ) -> Chk<(TermId, TyId)> {
        let d = self.d;
        let callee = d
            .fn_(f)
            .ok_or_else(|| format!("unknown function {}", self.n(f)))?;
        self.pass_args(s, callee, args)?;
        let (muts, all) = (&self.muts, &self.all);
        if !muts
            .iter()
            .all(|p| all.iter().filter(|q| overlaps(*p, **q)).count() <= 1)
        {
            return Err(format!(
                "call of {}: a place passed by &mut overlaps another argument",
                self.n(f)
            ));
        }
        self.pass_perms(s, callee, largs)?;
        // a name of the callee: bound by a permission, else by an argument
        let (lb, m) = (&self.lb, &self.m);
        let mut bound = |x: Name| find(lb, x).or_else(|| find(m, x));
        if !callee.lparams.iter().all(|x| bound(*x).is_some()) {
            return Err(format!(
                "call of {}: a logical parameter is not determined by the permissions passed",
                self.n(f)
            ));
        }
        for p in &callee.needs_p {
            let goal = self.st.import(&d.store, *p, &mut bound);
            if !self.search.provable(self.st, &s.facts, goal) {
                return Err(format!(
                    "call of {}: cannot prove {}",
                    self.n(f),
                    self.term(goal)
                ));
            }
        }
        let r = self.fresh()?;
        let (lb, m) = (&self.lb, &self.m);
        let mut bound = |x: Name| {
            if x == RESULT {
                Some(r)
            } else {
                find(lb, x).or_else(|| find(m, x))
            }
        };
        if callee.gives.len() != binds.len() {
            return Err("wrong number of names for the permissions a call gives".to_string());
        }
        for ((_, t), b) in callee.gives.iter().zip(binds) {
            let t = self.st.import_ty_idx(&d.store, *t, &mut bound);
            if s.perm(*b).is_some() {
                return Err(format!(
                    "permission name {} is already in use",
                    self.scope.show(&d.names, *b)
                ));
            }
            s.l.push((*b, t));
        }
        for p in &callee.gives_p {
            let fact = self.st.import(&d.store, *p, &mut bound);
            s.facts.push(fact);
        }
        let ret = self.st.import_ty_keys(&d.store, callee.ret, &mut bound);
        Ok((r, ret))
    }

    /// Operands against the types they must have, one for one.
    fn check_operands(
        &mut self,
        s: &mut Sym,
        tys: impl Iterator<Item = G<TyId>>,
        ops: impl Iterator<Item = IOperand>,
    ) -> Chk<()> {
        for (want, o) in tys.zip(ops) {
            let (_, ty) = self.eval_op(s, o)?;
            if ty != self.st.import_ty(&self.d.store, want) {
                return Err("operand has the wrong type".to_string());
            }
        }
        Ok(())
    }

    fn eval_r(&mut self, s: &mut Sym, r: &IRVal) -> Chk<(TermId, TyId)> {
        let lists = self.lists;
        match r {
            IRVal::Use(o) => self.eval_op(s, *o),
            IRVal::Prim(op, x, y) => {
                let (tx, tyx) = self.eval_op(s, *x)?;
                let (ty_, tyy) = self.eval_op(s, *y)?;
                if tyx != tyy {
                    return Err(format!("{}: operands differ in type", self.n(*op)));
                }
                let res = match (*op, self.st.ty_node(tyx)) {
                    (ADD | SUB | MUL | DIV, TyNode::Int(32)) => tyx,
                    (EQ, TyNode::Int(32) | TyNode::Bool) | (LT | NE, TyNode::Int(32)) => {
                        self.st.ty(TyNode::Bool)
                    }
                    _ => {
                        return Err(format!(
                            "{}: unsupported primitive or operand type",
                            self.n(*op)
                        ));
                    }
                };
                // a proved operation: the obligation is discharged here
                if *op == DIV {
                    let zero = self.st.nat(0);
                    let goal = self.st.mk2(NE, ty_, zero);
                    if !self.search.provable(self.st, &s.facts, goal) {
                        return Err("division: the divisor is not known to be non-zero".to_string());
                    }
                }
                Ok((self.st.mk2(*op, tx, ty_), res))
            }
            IRVal::Call {
                f,
                args,
                largs,
                binds,
            } => self.check_call(
                s,
                *f,
                lists.args(*args),
                lists.largs(*largs),
                lists.names(*binds),
            ),
            IRVal::Struct(n, fields) => {
                let d = self
                    .d
                    .struct_(*n)
                    .ok_or_else(|| format!("unknown struct {}", self.n(*n)))?;
                if d.holds_perm {
                    return Err(format!(
                        "{} holds a permission: initialize its fields one by one, then pack",
                        self.n(*n)
                    ));
                }
                let fields = lists.fields(*fields);
                if !d
                    .fields
                    .iter()
                    .map(|(f, _)| f)
                    .eq(fields.iter().map(|(f, _)| f))
                {
                    return Err(format!("{}: fields do not match", self.n(*n)));
                }
                self.check_operands(
                    s,
                    d.fields.iter().map(|(_, t)| *t),
                    fields.iter().map(|(_, o)| *o),
                )?;
                Ok((self.fresh()?, self.st.ty(TyNode::Named(*n))))
            }
            IRVal::Enum(n, v, ops) => {
                let d = self
                    .d
                    .enum_(*n)
                    .ok_or_else(|| format!("unknown enum {}", self.n(*n)))?;
                let (_, tys) = d
                    .variants
                    .iter()
                    .find(|(w, _)| w == v)
                    .ok_or_else(|| format!("{} has no variant {}", self.n(*n), self.n(*v)))?;
                let ops = lists.operands(*ops);
                if tys.len() != ops.len() {
                    return Err("wrong number of operands".to_string());
                }
                self.check_operands(s, tys.iter().copied(), ops.iter().copied())?;
                Ok((self.fresh()?, self.st.ty(TyNode::Named(*n))))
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

    fn merge_fc(&mut self, x: FC, y: FC) -> Chk<FC> {
        match (x, y) {
            (FC::Whole(t), FC::Whole(u)) if t != u => Ok(FC::Whole(self.fresh()?)),
            _ => Ok(x),
        }
    }

    /// Join `y` into `x`, two states that both continue.
    fn join_sym(&mut self, what: &str, x: &mut Sym, y: &Sym) -> Chk<()> {
        let mut y = std::borrow::Cow::Borrowed(y);
        if !x.shape_eq(&y) {
            for (lx, ly) in x.g.iter_mut().zip(&mut y.to_mut().g) {
                let mismatch = matches!(
                    (&lx.c, &ly.c),
                    (Content::Flat(FC::Whole(_)), Content::Flat(FC::Moved))
                        | (Content::Flat(FC::Moved), Content::Flat(FC::Whole(_)))
                );
                if lx.name == ly.name
                    && self.is_plain(lx.ty)
                    && mismatch
                    && self.param_mode(lx.name).is_none_or(|m| m == Mode::Val)
                    && !x.lent.iter().any(|(n, _, _)| *n == lx.name)
                {
                    lx.c = Content::Flat(FC::Moved);
                    ly.c = Content::Flat(FC::Moved);
                }
            }
            if !x.shape_eq(&y) {
                return Err(format!(
                    "{what}: the branches leave places or permissions in different states"
                ));
            }
        }
        for (lx, ly) in x.g.iter_mut().zip(&y.g) {
            match (lx.c.flat(), ly.c.flat()) {
                (Some(p), Some(q)) => lx.c = Content::Flat(self.merge_fc(p, q)?),
                (None, None) => {
                    if let (Content::Opened(xs), Content::Opened(ys)) = (&mut lx.c, &ly.c) {
                        for ((_, p), (_, q)) in xs.iter_mut().zip(ys) {
                            *p = self.merge_fc(*p, *q)?;
                        }
                    }
                }
                (Some(p), None) => lx.c = Content::Flat(p),
                (None, Some(_)) => {}
            }
        }
        // a fact survives if both branches have it; the facts both started
        // with are at the front of both lists, in the same places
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
    /// with every field moved-out or of plain type.
    fn discardable(&self, ty: TyId, c: &Content) -> bool {
        if self.is_plain(ty) {
            return true;
        }
        match (c.flat(), c) {
            (Some(FC::Moved), _) => true,
            (None, Content::Opened(fs)) => match self.st.ty_node(ty) {
                TyNode::Named(n) => match self.d.struct_(n) {
                    Some(d) => fs.iter().all(|(f, fc)| match fc {
                        FC::Moved => true,
                        FC::Whole(_) => d
                            .fields
                            .iter()
                            .find(|(g, _)| g == f)
                            .is_some_and(|(_, ft)| self.d.is_plain(self.d.store.ty_node(ft.0))),
                        FC::Held(_) => false,
                    }),
                    None => false,
                },
                _ => false,
            },
            _ => false,
        }
    }

    fn check_return(&mut self, s: &mut Sym, o: IOperand, gives: &[Name]) -> Chk<()> {
        let (d, sig) = (self.d, self.sig);
        let (t, ty) = self.eval_op(s, o)?;
        if ty != self.st.import_ty(&d.store, sig.ret) {
            return Err("the returned value has the wrong type".to_string());
        }
        if sig.gives.len() != gives.len() {
            return Err("wrong number of returned permissions".to_string());
        }
        for ((_, gt), &k) in sig.gives.iter().zip(gives) {
            let have = self.perm(s, k)?;
            let params = &self.param_terms;
            let want = self.st.import_ty_idx(&d.store, *gt, &mut |x| {
                if x == RESULT {
                    Some(t)
                } else {
                    params.iter().find(|(p, _)| *p == x).map(|(_, v)| *v)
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
        for p in &sig.gives_p {
            let params = &self.param_terms;
            let goal = self.st.import(&d.store, *p, &mut |x| {
                // `final y` is what the `&mut` parameter `y` now holds
                for l in &s.g {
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
                    params.iter().find(|(p, _)| *p == x).map(|(_, v)| *v)
                }
            });
            if !self.search.provable(self.st, &s.facts, goal) {
                return Err(format!("at return, cannot prove {}", self.term(goal)));
            }
        }
        for l in &s.g {
            match self.param_mode(l.name) {
                Some(Mode::Shr) | Some(Mode::Mut) => {
                    if !l.c.is_whole() {
                        return Err(format!(
                            "at return, the borrowed parameter {} is not whole",
                            self.n(l.name)
                        ));
                    }
                }
                _ => {
                    if !self.discardable(l.ty, &l.c) {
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

    /// `D; J; G; L |- s`. On `true`, `s` is the state after the statement;
    /// on `false`, no path through the statement reaches its end and `s`
    /// means nothing.
    fn stmt(&mut self, stmt: &IStmt, s: &mut Sym) -> Chk<bool> {
        let lists = self.lists;
        match stmt {
            IStmt::Skip => Ok(true),
            IStmt::Block(stmts) => {
                for st in lists.stmts(*stmts) {
                    if !self.stmt(st, s)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            IStmt::Var(x, t) => {
                if s.has_local(*x) {
                    return Err(format!("{} is already declared", self.n(*x)));
                }
                s.g.push(Local {
                    name: *x,
                    ty: *t,
                    c: Content::Flat(FC::Moved),
                });
                Ok(true)
            }
            IStmt::Assign(p, r) => {
                let p = *p;
                let ty = self.place_ty(s, p)?;
                if self.st.is_perm(ty) {
                    return Err("a permission place is not assigned; use put".to_string());
                }
                if self.param_mode(p.root()) == Some(Mode::Shr) {
                    return Err("assignment to a place held by &".to_string());
                }
                self.lent_check(s, p.root(), false)?;
                let not_empty = |cx: &Self| {
                    format!("assignment to {}: the place is not moved-out", cx.place(p))
                };
                if self.read_fc(s, p)? != FC::Moved {
                    return Err(not_empty(self));
                }
                let (t, rty) = self.eval_r(s, r)?;
                // a local declared with type `_` takes the type of its first value
                if self.st.ty_node(ty) == TyNode::Named(HOLE) && matches!(p, IPlace::Loc(_)) {
                    for l in s.g.iter_mut().filter(|l| l.name == p.root()) {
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
                Ok(true)
            }
            IStmt::Step(g, largs, binds) => {
                self.check_call(s, *g, &[], lists.largs(*largs), lists.names(*binds))?;
                Ok(true)
            }
            IStmt::Take(k, p) => {
                self.lent_check(s, p.root(), false)?;
                match self.own_fc(s, *p)? {
                    FC::Held(ty) => {
                        self.set_fc(s, *p, FC::Moved)?;
                        self.add_perm(s, *k, ty)?;
                        Ok(true)
                    }
                    _ => Err(format!(
                        "take from {}: the place does not hold a permission",
                        self.place(*p)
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
                let kty = self.perm(s, k)?;
                if self.borrowed.contains(&k) {
                    return Err(format!(
                        "permission {} is borrowed and cannot be stored",
                        self.n(k)
                    ));
                }
                if self.read_fc(s, p)? != FC::Moved {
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
                self.set_fc(s, p, FC::Held(kty))?;
                s.remove_perm(k);
                Ok(true)
            }
            IStmt::Unpack(x) => {
                let x = *x;
                self.lent_check(s, x, false)?;
                let local = self.local(s, x)?;
                let Content::Flat(FC::Whole(t)) = local.c else {
                    return Err(format!("unpack {}: the place is not whole", self.n(x)));
                };
                let d = self.d;
                let decl = self.struct_of(local.ty)?;
                // the index of a field's permission type names its siblings
                let mut sibs = Binds::with_capacity(decl.fields.len());
                for (f, _) in &decl.fields {
                    sibs.push((*f, self.proj(t, *f)?));
                }
                let mut fs = Vec::with_capacity(decl.fields.len());
                for (i, (f, ft)) in decl.fields.iter().enumerate() {
                    let c = if d.store.is_perm(ft.0) {
                        FC::Held(self.st.import_ty_idx(&d.store, *ft, &mut |y| {
                            sibs.iter().find(|(g, _)| *g == y).map(|(_, v)| *v)
                        }))
                    } else {
                        FC::Whole(sibs[i].1)
                    };
                    fs.push((*f, c));
                }
                s.set_local(x, Content::Opened(fs));
                Ok(true)
            }
            IStmt::Pack(x) => {
                let x = *x;
                let local = self.local(s, x)?;
                let Content::Opened(fs) = &local.c else {
                    return Err(format!("pack {}: the place is not open", self.n(x)));
                };
                let d = self.d;
                let decl = self.struct_of(local.ty)?;
                let mut sib = |y: Name| {
                    fs.iter().find_map(|(g, c)| match c {
                        FC::Whole(v) if *g == y => Some(*v),
                        _ => None,
                    })
                };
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
                            let want = self.st.import_ty_idx(&d.store, *ft, &mut sib);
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
                let v = self.fresh()?;
                let mut known = Vec::new();
                for (f, c) in fs {
                    if let FC::Whole(t) = *c {
                        let field = self.proj(v, *f)?;
                        known.push(self.st.mk2(EQ, field, t));
                    }
                }
                s.set_local(x, Content::Flat(FC::Whole(v)));
                s.facts.extend(known);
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
            IStmt::Case(o, arms) => {
                let (_, ty) = self.eval_op(s, *o)?;
                let TyNode::Named(n) = self.st.ty_node(ty) else {
                    return Err("case on a value that is not an enum".to_string());
                };
                let d = self.d;
                let decl = d
                    .enum_(n)
                    .ok_or_else(|| format!("{} is not an enum", self.n(n)))?;
                let mut outs = Vec::new();
                for IArm {
                    variant,
                    binds,
                    body,
                } in lists.arms(*arms)
                {
                    let (_, tys) = decl
                        .variants
                        .iter()
                        .find(|(v, _)| v == variant)
                        .ok_or_else(|| {
                            format!("{} has no variant {}", self.n(decl.name), self.n(*variant))
                        })?;
                    let binds = lists.names(*binds);
                    if tys.len() != binds.len() {
                        return Err(format!("arm {}: wrong number of names", self.n(*variant)));
                    }
                    let mut arm = s.clone();
                    for (x, t) in binds.iter().zip(tys) {
                        let v = self.fresh()?;
                        arm.g.push(Local {
                            name: *x,
                            ty: self.st.import_ty(&d.store, *t),
                            c: Content::Flat(FC::Whole(v)),
                        });
                    }
                    if self.stmt(body, &mut arm)? {
                        outs.push(arm);
                    }
                }
                // each arm is taken to cover a variant not yet covered
                if lists.arms(*arms).len() < decl.variants.len() {
                    return Err(format!(
                        "case on {}: a variant has no arm",
                        self.n(decl.name)
                    ));
                }
                self.join_all("case", outs, s)
            }
            IStmt::Loop(l, body) => self.check_loop(*l, lists.stmt(*body), s),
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
            IStmt::Ret(o, gives) => {
                self.check_return(s, *o, lists.names(*gives))?;
                Ok(false)
            }
            IStmt::Abort => Ok(false),
            IStmt::Prove(p) => {
                // the proposition is written with the names of locals
                let q = self.st.subst(*p, &mut |x| {
                    s.g.iter().find_map(|l| match l.c {
                        Content::Flat(FC::Whole(t)) if l.name == x => Some(t),
                        _ => None,
                    })
                });
                if !self.search.provable(self.st, &s.facts, q) {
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
                let (ty, whole) = (local.ty, local.c.is_whole());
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
            IStmt::End(x) => {
                let x = *x;
                let local = self.local(s, x)?;
                if self.param_mode(x).is_some_and(|m| m != Mode::Val) {
                    return Err(format!(
                        "end {}: a borrowed parameter does not leave scope",
                        self.n(x)
                    ));
                }
                self.lent_check(s, x, false)?;
                if !self.discardable(local.ty, &local.c) {
                    return Err(format!(
                        "end {}: it still holds a value that cannot be discarded",
                        self.n(x)
                    ));
                }
                s.g.retain(|l| l.name != x);
                Ok(true)
            }
        }
    }

    /// A loop is checked twice: once to find the locals an iteration
    /// changes, and once knowing nothing about those.
    fn check_loop(&mut self, l: Name, body: &IStmt, s: &mut Sym) -> Chk<bool> {
        let outer_conts = std::mem::take(&mut self.conts);
        let (fresh, outer_breaks) = (self.fresh, self.breaks.len());
        self.heads.push(l);

        // First pass. What it makes of names and breaks is thrown away.
        let mut first = s.clone();
        let ends = self.stmt(body, &mut first)?;
        let mut vs = Vec::new();
        for (_, back) in self.conts.iter().filter(|(n, _)| *n == l) {
            varying(s, back, &mut vs);
        }
        if ends {
            varying(s, &first, &mut vs);
        }
        self.conts.clear();
        self.breaks.truncate(outer_breaks);
        self.fresh = fresh;

        // Second pass, from an entry state that says nothing of them.
        for i in 0..s.g.len() {
            if vs.contains(&s.g[i].name) {
                s.g[i].c = match s.g[i].c.flat() {
                    Some(FC::Whole(_)) => Content::Flat(FC::Whole(self.fresh()?)),
                    Some(other) => Content::Flat(other),
                    None => continue,
                };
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
                    "loop {}: an iteration leaves places or permissions in a different state",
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
        let Some(body) = &f.body else { return Ok(()) };
        if sig.perm_param {
            return Err("a permission is not a runtime parameter".to_string());
        }
        self.store.clear();
        self.search.reset();
        self.scope.reset(&d.names);
        self.lists.clear();
        let body = Lower {
            names: &d.names,
            scope: &mut self.scope,
            store: &mut self.store,
            lists: &mut self.lists,
        }
        .stmt(body);

        let st = &mut self.store;
        let param_terms: Binds = sig
            .params
            .iter()
            .map(|p| (p.name, st.var(p.entry)))
            .collect();
        let mut entry = |x: Name| param_terms.iter().find(|(p, _)| *p == x).map(|(_, v)| *v);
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
            facts: sig
                .needs_p
                .iter()
                .map(|p| st.import(&d.store, *p, &mut entry))
                .collect(),
            lent: Vec::new(),
        };
        let mut cx = Cx {
            d,
            sig,
            st,
            search: &mut self.search,
            scope: &self.scope,
            lists: &self.lists,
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
    let legacy = crate::dispatch::legacy(prog);
    if !legacy {
        crate::reference::check::check_statics(prog)?;
    }
    let foreign = legacy.then(|| crate::foreign::Interface::new(prog));
    let d = legacy.then(|| Decls::new(prog));
    let n = prog.fns.len();
    let work: usize = prog.fns.iter().map(weight).sum();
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
        loop {
            let start = next.fetch_add(batch, Ordering::Relaxed);
            if start >= n {
                break;
            }
            for i in start..(start + batch).min(n) {
                // a function after one already rejected cannot be the first
                if i > first_bad.load(Ordering::Relaxed) {
                    continue;
                }
                let result = match (&foreign, &d) {
                    (Some(foreign), Some(d)) => foreign
                        .check_definition(&prog.fns[i])
                        .and_then(|()| worker.check_fn(d, &prog.fns[i], &d.fns[i])),
                    _ => crate::reference::check_fn(prog, &prog.fns[i]),
                };
                if let Err(e) = result {
                    first_bad.fetch_min(i, Ordering::Relaxed);
                    let mut slot = error.lock().unwrap_or_else(|p| p.into_inner());
                    if slot.as_ref().is_none_or(|(j, _)| i < *j) {
                        *slot = Some((i, e));
                    }
                }
            }
        }
    };
    std::thread::scope(|scope| {
        for _ in 1..threads {
            scope.spawn(work);
        }
        work();
    });
    match error.into_inner().unwrap_or_else(|p| p.into_inner()) {
        Some((i, e)) => Err(format!("{}: {e}", prog.fns[i].name)),
        None => Ok(()),
    }
}
