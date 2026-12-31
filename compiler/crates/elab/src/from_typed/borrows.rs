//! Spike S2: where borrows end. A function's `using` scopes are borrows; each
//! may end before its block does, right after the last thing that needs it.
//!
//! A borrow's key is in the type of every value that holds it, so what needs
//! a borrow can be read off the types: no lifetimes are inferred. A borrow is
//! begun once, where its block starts, so its live range is from there to the
//! last mention on each path. One backward walk finds that, with no fixpoint:
//! a borrow from outside a loop that the loop mentions lasts until after it.
//!
//! The result is the same body with markers where borrows end. Every path to
//! a join ends the same borrows, as the core asks. The core checks it all, so
//! a mistake here can refuse a program but not accept a wrong one.

use super::t;
use t::ExprKind as K;

/// A set of borrows, by number.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
struct Set(Vec<u64>);

impl Set {
    fn one(i: usize) -> Self {
        let mut s = Self::default();
        s.insert(i);
        s
    }
    fn insert(&mut self, i: usize) {
        if self.0.len() <= i / 64 {
            self.0.resize(i / 64 + 1, 0);
        }
        self.0[i / 64] |= 1 << (i % 64);
    }
    fn has(&self, i: usize) -> bool {
        self.0.get(i / 64).is_some_and(|w| w >> (i % 64) & 1 == 1)
    }
    fn add(&mut self, o: &Self) {
        if self.0.len() < o.0.len() {
            self.0.resize(o.0.len(), 0);
        }
        self.0.iter_mut().zip(&o.0).for_each(|(a, b)| *a |= b);
    }
    fn less(&self, o: &Self) -> Self {
        let at = |i: usize| o.0.get(i).copied().unwrap_or(0);
        Self(self.0.iter().enumerate().map(|(i, w)| w & !at(i)).collect())
    }
    fn both(&self, o: &Self) -> Self {
        Self(self.0.iter().zip(&o.0).map(|(a, b)| a & b).collect())
    }
    fn none(&self) -> bool {
        self.0.iter().all(|w| *w == 0)
    }
    fn all(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.0.len() * 64).filter(|i| self.has(*i))
    }
}

/// A place lent, if it is a local or a part of one, and whether by `&mut`.
type Lent = (Option<(t::LocalId, Vec<String>)>, bool);

/// One `using` of the body.
struct Loan {
    /// Its first head's place, which names it in a marker.
    node: t::NodeId,
    /// The lent places, each by its root and the fields after it.
    places: Vec<Lent>,
    /// The last use found on the walk back.
    last: Option<t::NodeId>,
}

struct Pass<'d> {
    d: &'d t::TypedDecl,
    loans: Vec<Loan>,
    /// What each type, and each local, needs.
    of_ty: Vec<Option<Set>>,
    of_local: Vec<Set>,
    keys: Vec<(t::LocalId, usize)>,
    /// The locals whose drop does something, which needs what they hold,
    /// and that nothing moves.
    guards: Vec<bool>,
}

const NOW: &str = "$end";
const AFTER: &str = "$after";

/// The borrows that a marker ends, and whether after the block's value.
pub(super) fn marker(s: &t::Stmt) -> Option<(bool, Vec<t::NodeId>)> {
    let t::Stmt::Expr(t::Expr {
        kind: K::Builtin { name: l, .. },
        ..
    }) = s
    else {
        return None;
    };
    let mut words = l.split(' ');
    let after = match words.next()? {
        NOW => false,
        AFTER => true,
        _ => return None,
    };
    Some((
        after,
        words
            .filter_map(|w| Some(t::NodeId(w.parse().ok()?)))
            .collect(),
    ))
}

/// A use of a place that a borrow holds, with where the borrow began and
/// what needs it later.
pub(super) struct Conflict {
    pub at: t::NodeId,
    pub name: String,
    pub does: &'static str,
    pub lent: t::NodeId,
    pub later: Option<t::NodeId>,
}

pub(super) enum Found {
    /// The function lends nothing.
    Nothing,
    Ends(Box<t::Block>),
    Conflict(Conflict),
}

/// Whether some `using` is in the body. A flag that the type checker sets
/// would cost nothing.
fn lends(b: &t::Block) -> bool {
    let mut any = false;
    walk_block(b, &mut |e| {
        any |= matches!(e.kind, K::Using { .. });
        !any
    });
    any
}

pub(super) fn find(
    d: &t::TypedDecl,
    f: &t::FnDecl,
    b: &t::Block,
    guard: impl Fn(t::TyId) -> bool,
) -> Found {
    if !lends(b) {
        return Found::Nothing;
    }
    let mut p = Pass {
        d,
        loans: vec![],
        of_ty: vec![],
        of_local: vec![Set::default(); f.locals.len()],
        keys: vec![],
        guards: vec![false; f.locals.len()],
    };
    p.collect(b);
    p.of_ty = vec![None; d.tys.len()];
    for (i, l) in f.locals.iter().enumerate() {
        let s = p.ty(l.ty);
        p.of_local[i].add(&s);
    }
    p.aliases(b);
    let mut moved = vec![false; f.locals.len()];
    walk_block(b, &mut |e| {
        match &e.kind {
            K::Use {
                mode: t::UseMode::Move,
                place,
            } => {
                if let K::Local(x) = &place.kind {
                    moved[x.0 as usize] = true;
                }
            }
            K::Closure(c) => {
                for c in c.captures.iter().filter(|c| c.mode == t::Mode::Val) {
                    moved[c.local.0 as usize] = true;
                }
            }
            _ => {}
        }
        true
    });
    for (i, l) in f.locals.iter().enumerate() {
        p.guards[i] = !moved[i] && !p.of_local[i].none() && guard(l.ty);
    }
    let mut body = b.clone();
    let none = Set::default();
    p.block(&mut body, &none);
    let mut check = Check {
        p: &p,
        open: Set::default(),
        found: None,
    };
    check.block(&body);
    match check.found {
        Some(c) => Found::Conflict(c),
        None => Found::Ends(Box::new(body)),
    }
}

impl Pass<'_> {
    fn collect(&mut self, b: &t::Block) {
        let mut found = vec![];
        walk_block(b, &mut |e| {
            if let K::Using { periods, heads, .. } = &e.kind {
                let mut keys: Vec<t::LocalId> = periods.iter().map(|p| p.key).collect();
                heads.iter().for_each(|h| h.keys(&mut keys));
                keys.extend(periods.iter().map(|p| p.pin));
                keys.extend(heads.iter().map(|h| h.pin));
                let places = heads.iter().map(|h| lent(&h.place, h.exclusive)).collect();
                found.push((h_node(heads), keys, places));
            }
            true
        });
        for (node, keys, places) in found {
            let i = self.loans.len();
            self.keys.extend(keys.into_iter().map(|k| (k, i)));
            self.loans.push(Loan {
                node,
                places,
                last: None,
            });
        }
    }

    /// The borrows whose keys a type names.
    fn ty(&mut self, id: t::TyId) -> Set {
        let i = id.0 as usize;
        if let Some(Some(s)) = self.of_ty.get(i) {
            return s.clone();
        }
        // a type that names itself adds nothing
        self.of_ty[i] = Some(Set::default());
        let d = self.d;
        let mut s = Set::default();
        let (tys, terms): (Vec<t::TyId>, &[t::TermId]) = match d.ty(id) {
            t::Ty::Tuple(ts) => (ts.clone(), &[]),
            t::Ty::Dependent { parts, .. } => (parts.clone(), &[]),
            t::Ty::Array { elem: t, .. } | t::Ty::Slice(t) | t::Ty::Ptr(t) | t::Ty::Static(t) => {
                (vec![*t], &[])
            }
            t::Ty::Adt { args, indices, .. } | t::Ty::Assoc { args, indices, .. } => {
                (args.clone(), indices)
            }
            t::Ty::Any { body, .. } => (vec![*body], &[]),
            _ => (vec![], &[]),
        };
        for t in tys {
            s.add(&self.ty(t));
        }
        for t in terms {
            walk(d.term(*t), &mut |e| {
                if let K::Local(x) = &e.kind {
                    for (k, i) in &self.keys {
                        if k == x {
                            s.insert(*i);
                        }
                    }
                }
                true
            });
        }
        self.of_ty[i] = Some(s.clone());
        s
    }

    /// A name for a place that is reached through a borrow needs the borrow,
    /// and so does a closure that holds one, though neither's type says so.
    fn aliases(&mut self, b: &t::Block) {
        type Of<'a> = Vec<(Vec<t::LocalId>, &'a t::Expr)>;
        fn named<'a>(d: &t::TypedDecl, p: &t::Pat, e: &'a t::Expr, of: &mut Of<'a>) {
            let mut xs = vec![];
            bound(p, holds_closure(d, e.ty), &mut xs);
            if !xs.is_empty() {
                of.push((xs, e));
            }
        }
        fn links<'a>(d: &t::TypedDecl, ls: &'a [t::Link], of: &mut Of<'a>) {
            for l in ls {
                if let t::Link::Let { pat, value } = l {
                    named(d, pat, value, of);
                }
            }
        }
        fn block<'a>(d: &t::TypedDecl, b: &'a t::Block, of: &mut Of<'a>) {
            for s in &b.stmts {
                if let t::Stmt::Let {
                    pat, init: Some(e), ..
                } = s
                {
                    named(d, pat, e, of);
                }
            }
        }
        let d = self.d;
        let mut of: Of<'_> = vec![];
        block(d, b, &mut of);
        walk_block(b, &mut |e| {
            match &e.kind {
                K::Block(b)
                | K::TryBlock { body: b, .. }
                | K::Loop { body: b, .. }
                | K::If { then: b, .. }
                | K::While { body: b, .. }
                | K::Using { body: b, .. }
                | K::For { body: b, .. } => block(d, b, &mut of),
                K::IfLet {
                    links: ls, then: b, ..
                }
                | K::WhileLet {
                    links: ls, body: b, ..
                } => {
                    links(d, ls, &mut of);
                    block(d, b, &mut of);
                }
                K::Match { scrutinee, arms } => {
                    for a in arms {
                        named(d, &a.pat, scrutinee, &mut of);
                    }
                }
                _ => {}
            }
            true
        });
        // in the order of the source, so that a name of a name follows
        for (xs, e) in of {
            let s = self.uses(e);
            for x in xs {
                self.of_local[x.0 as usize].add(&s);
            }
        }
    }

    /// Everything that `e` needs.
    fn uses(&mut self, e: &t::Expr) -> Set {
        let mut s = Set::default();
        walk(e, &mut |e| {
            self.shallow(e, &mut s);
            true
        });
        s
    }

    fn shallow(&mut self, e: &t::Expr, s: &mut Set) {
        // a proof may read a place through a borrow, so what it mentions
        // counts as used there
        s.add(&self.ty(e.ty));
        let local = |x: &t::LocalId, s: &mut Set, this: &Self| {
            if let Some(l) = this.of_local.get(x.0 as usize) {
                s.add(l);
            }
            for (k, i) in &this.keys {
                if k == x {
                    s.insert(*i);
                }
            }
        };
        match &e.kind {
            K::Local(x) => local(x, s, self),
            K::Closure(c) => c.captures.iter().for_each(|c| local(&c.local, s, self)),
            K::Call { callee, needs, .. } => {
                for ty in &callee.types {
                    s.add(&self.ty(*ty));
                }
                for l in &callee.logical {
                    if let K::Local(x) = &l.kind {
                        local(x, s, self);
                    }
                }
                for n in needs {
                    if let t::Entry::Perm { ty, .. } = n {
                        s.add(&self.ty(*ty));
                    }
                }
            }
            _ => {}
        }
    }

    fn used(&mut self, s: &Set, at: t::NodeId) {
        for i in s.all().collect::<Vec<_>>() {
            // the walk is backward, so the first found is the last
            self.loans[i].last.get_or_insert(at);
        }
    }

    /// Mark in `b` where each borrow of `end` that it mentions ends. Returns
    /// those it mentions, and of them those that its value does.
    fn block(&mut self, b: &mut t::Block, end: &Set) -> (Set, Set) {
        let node = b.node;
        let ty = b.ty;
        let mut needs = Set::default();
        // what the drops at the end of the block need ends after it
        let mut late = Set::default();
        for s in &b.stmts {
            if let t::Stmt::Let { pat, .. } = s {
                late.add(&self.guarded(pat));
            }
        }
        needs.add(&late);
        self.used(&late, node);
        let late = late.both(end);
        let mut left = end.less(&late);
        let mut after = Set::default();
        if let Some(tail) = &mut b.tail {
            let (n, a) = self.value(tail, &left);
            needs.add(&n);
            after = a;
            left = left.less(&needs);
        }
        for i in (0..b.stmts.len()).rev() {
            let (n, now) = match &mut b.stmts[i] {
                t::Stmt::Expr(e) => self.value(e, &left),
                t::Stmt::Let { pat, init, els, .. } => {
                    let mut n = self.ty(pat.ty);
                    let mut now = Set::default();
                    if let Some(e) = init {
                        // a borrow that goes on into the pattern stays open
                        let through = left.less(&n);
                        let (m, a) = self.value(e, &through);
                        n.add(&m);
                        now.add(&a);
                        now.add(&n.both(&left).less(&through));
                    }
                    if let Some(b) = els {
                        let m = self.block(b, &Set::default()).0;
                        now.add(&m.both(&left).less(&n));
                        n.add(&m);
                    }
                    (n, now)
                }
            };
            left = left.less(&n);
            needs.add(&n);
            if !now.none() {
                let at = stmt_node(&b.stmts[i]);
                b.stmts.insert(i + 1, self.end(NOW, &now, at, ty));
            }
        }
        if !after.none() {
            b.stmts.push(self.end(AFTER, &after, node, ty));
        }
        (needs, late)
    }

    /// What the drops of a pattern's locals at the end of their block need.
    fn guarded(&self, pat: &t::Pat) -> Set {
        let mut s = Set::default();
        let mut xs = vec![];
        bound(pat, true, &mut xs);
        for x in xs.into_iter().filter(|x| self.guards[x.0 as usize]) {
            s.add(&self.of_local[x.0 as usize]);
        }
        s
    }

    fn end(&mut self, when: &str, s: &Set, at: t::NodeId, ty: t::TyId) -> t::Stmt {
        let mut l = when.to_owned();
        for i in s.all() {
            l.push_str(&format!(" {}", self.loans[i].node.0));
        }
        t::Stmt::Expr(t::Expr {
            node: at,
            ty,
            role: t::Role::Runtime,
            kind: K::Builtin {
                name: l,
                args: vec![],
            },
        })
    }

    /// Mark in `e` where the borrows of `end` end, as far as its branches
    /// can. Returns what it mentions, and what is to end right after it.
    fn value(&mut self, e: &mut t::Expr, end: &Set) -> (Set, Set) {
        let own = self.ty(e.ty);
        let node = e.node;
        let unit = e.ty;
        let inner = end.less(&own);
        let (needs, after) = match &mut e.kind {
            K::Block(b) => {
                let (n, a) = self.block(b, &inner);
                (n, a)
            }
            K::Using {
                heads, pat, body, ..
            } => {
                let i = (self.loans.iter())
                    .position(|l| l.node == h_node(heads))
                    .expect("collected");
                let mut within = inner.clone();
                within.insert(i);
                let own = pat.as_ref().map_or(Set::default(), |p| self.guarded(p));
                let within = within.less(&own);
                let (mut n, held) = self.block(body, &within);
                n.add(&own);
                if !n.has(i) {
                    let m = self.end(NOW, &Set::one(i), body.node, body.ty);
                    body.stmts.insert(0, m);
                }
                if let Some(p) = pat {
                    n.add(&self.ty(p.ty).less(&Set::one(i)));
                }
                // While this borrow lasts, so does what its place is
                // reached through: it ends no sooner than the body.
                let mut through = Set::default();
                for h in heads.iter() {
                    through.add(&self.uses(&h.place));
                }
                let n = n.less(&Set::one(i));
                through.add(&own);
                let mut late = through.both(&inner);
                self.unmark(body, &late);
                late.add(&held.less(&Set::one(i)));
                let mut all = n;
                all.add(&through);
                (all, late)
            }
            K::If {
                cond, then, els, ..
            } => {
                let c = self.uses(cond);
                if els.is_none() && !inner.none() {
                    *els = Some(Box::new(empty(unit, node)));
                }
                let (t, mut late) = self.block(then, &inner);
                let f = match els {
                    Some(e) => self.branch(e, &inner, &mut late),
                    None => Set::default(),
                };
                self.unmark(then, &late);
                if let Some(e) = els {
                    self.unmark_expr(e, &late);
                }
                let inner = inner.less(&late);
                let mut n = c.clone();
                n.add(&t);
                n.add(&f);
                let ends = n.both(&inner);
                self.start(then, &ends.less(&t));
                if let Some(e) = els {
                    self.start_expr(e, &ends.less(&f));
                }
                self.used(&c, cond.node);
                (n, late)
            }
            K::IfLet {
                links, then, els, ..
            } => {
                // a pattern may name places inside what the links hold
                let (used, held) = self.links(links);
                let inner = inner.less(&held);
                if els.is_none() && !inner.none() {
                    *els = Some(Box::new(empty(unit, node)));
                }
                let (t, mut late) = self.block(then, &inner);
                let f = match els {
                    Some(e) => self.branch(e, &inner, &mut late),
                    None => Set::default(),
                };
                self.unmark(then, &late);
                if let Some(e) = els {
                    self.unmark_expr(e, &late);
                }
                let inner = inner.less(&late);
                let mut n = used.clone();
                n.add(&t);
                n.add(&f);
                let ends = n.both(&inner);
                self.start(then, &ends.less(&t));
                if let Some(e) = els {
                    self.start_expr(e, &ends.less(&f));
                }
                self.used(&used, node);
                late.add(&held.both(end));
                (n, late)
            }
            K::Match { scrutinee, arms } => {
                let s = self.uses(scrutinee);
                // by value, nothing of the scrutinee is held in the arms
                let held = match &scrutinee.kind {
                    K::Borrow { .. } | K::PlaceTuple { .. } => s.clone(),
                    _ if arms.iter().any(|a| binds_place(&a.pat)) => s.clone(),
                    _ => Set::default(),
                };
                let mut held = held;
                for a in arms.iter() {
                    held.add(&self.guarded(&a.pat));
                }
                let inner = inner.less(&held);
                let mut n = s.clone();
                let mut each = vec![];
                let mut late = Set::default();
                for a in arms.iter_mut() {
                    let mut m = self.branch(&mut a.body, &inner, &mut late);
                    if let Some(g) = &a.guard {
                        m.add(&self.uses(g));
                    }
                    n.add(&m);
                    each.push(m);
                }
                for a in arms.iter_mut() {
                    self.unmark_expr(&mut a.body, &late);
                }
                let ends = n.both(&inner.less(&late));
                for (a, m) in arms.iter_mut().zip(each) {
                    self.start_expr(&mut a.body, &ends.less(&m));
                }
                self.used(&s, scrutinee.node);
                late.add(&held.both(end));
                (n, late)
            }
            // What a loop mentions of the borrows around it lasts until
            // after it. Those begun inside end inside.
            K::Loop { body, .. } | K::TryBlock { body, .. } => {
                let n = self.block(body, &Set::default()).0;
                (n.clone(), n.both(&inner))
            }
            K::While {
                cond, body, els, ..
            } => {
                let mut n = self.uses(cond);
                n.add(&self.block(body, &Set::default()).0);
                if let Some(b) = els {
                    n.add(&self.block(b, &Set::default()).0);
                }
                (n.clone(), n.both(&inner))
            }
            K::WhileLet {
                links, body, els, ..
            } => {
                let mut n = self.links(links).0;
                n.add(&self.block(body, &Set::default()).0);
                if let Some(b) = els {
                    n.add(&self.block(b, &Set::default()).0);
                }
                (n.clone(), n.both(&inner))
            }
            K::For {
                head,
                next,
                step,
                body,
                els,
                ..
            } => {
                let mut n = self.uses(head);
                n.add(&self.uses(next));
                n.add(&self.links(std::slice::from_ref(&**step)).0);
                n.add(&self.block(body, &Set::default()).0);
                if let Some(b) = els {
                    n.add(&self.block(b, &Set::default()).0);
                }
                (n.clone(), n.both(&inner))
            }
            // what follows the value is only its store
            K::Assign { place, value } if matches!(place.kind, K::Local(_)) => {
                let p = self.uses(place);
                let (mut n, mut a) = self.value(value, &inner.less(&p));
                n.add(&p);
                a.add(&p.both(&inner));
                (n, a)
            }
            _ => {
                let n = self.uses(e);
                (n.clone(), n.both(&inner))
            }
        };
        let mut n = needs;
        n.add(&own);
        self.used(&n, node);
        let mut a = after;
        a.add(&own.both(end));
        (n, a.both(end))
    }

    /// What the links of a condition need, and of that what they hold until
    /// the whole `if` ends: what a pattern names a part of, or a drop needs.
    fn links(&mut self, links: &[t::Link]) -> (Set, Set) {
        let mut n = Set::default();
        let mut held = Set::default();
        for l in links {
            match l {
                t::Link::Test(e) | t::Link::Named { test: e, .. } => n.add(&self.uses(e)),
                t::Link::Let { pat, value } => {
                    let s = self.uses(value);
                    if matches!(value.kind, K::Borrow { .. } | K::PlaceTuple { .. })
                        || binds_place(pat)
                    {
                        held.add(&s);
                    }
                    held.add(&self.guarded(pat));
                    n.add(&s);
                    n.add(&self.ty(pat.ty));
                }
            }
        }
        n.add(&held);
        (n, held)
    }

    /// A branch, which ends what it mentions of `end` itself.
    /// What only the end of the branch can end is added to `late`.
    fn branch(&mut self, e: &mut t::Expr, end: &Set, late: &mut Set) -> Set {
        if let K::Block(b) = &mut e.kind {
            let (n, l) = self.block(b, end);
            late.add(&l);
            return n;
        }
        let (n, after) = self.value(e, end);
        if !after.none() {
            let m = self.end(AFTER, &after, e.node, e.ty);
            wrap(e).stmts.push(m);
        }
        n
    }

    fn start(&mut self, b: &mut t::Block, s: &Set) {
        // a path that leaves ends every borrow on its way out
        if !s.none() && !self.leaves(b) {
            let m = self.end(NOW, s, b.node, b.ty);
            b.stmts.insert(0, m);
        }
    }

    fn start_expr(&mut self, e: &mut t::Expr, s: &Set) {
        if s.none() || matches!(self.d.ty(e.ty), t::Ty::Never) {
            return;
        }
        let b = match e.kind {
            K::Block(_) => match &mut e.kind {
                K::Block(b) => b,
                _ => unreachable!(),
            },
            _ => wrap(e),
        };
        self.start(b, s);
    }

    fn leaves(&self, b: &t::Block) -> bool {
        matches!(self.d.ty(b.ty), t::Ty::Never)
    }

    /// Take the marks for `s` out of `b`.
    fn unmark(&mut self, b: &mut t::Block, s: &Set) {
        if s.none() {
            return;
        }
        let nodes: Vec<t::NodeId> = s.all().map(|i| self.loans[i].node).collect();
        strip(b, &nodes);
    }

    fn unmark_expr(&mut self, e: &mut t::Expr, s: &Set) {
        if !s.none() {
            let nodes: Vec<t::NodeId> = s.all().map(|i| self.loans[i].node).collect();
            strip_expr(e, &nodes);
        }
    }
}

fn strip(b: &mut t::Block, nodes: &[t::NodeId]) {
    b.stmts.retain_mut(|s| {
        if let Some((after, ns)) = marker(s) {
            let kept: Vec<_> = ns.into_iter().filter(|n| !nodes.contains(n)).collect();
            if let t::Stmt::Expr(e) = s {
                let when = if after { AFTER } else { NOW };
                let words = kept.iter().map(|n| format!(" {}", n.0));
                e.kind = K::Builtin {
                    name: when.to_owned() + &words.collect::<String>(),
                    args: vec![],
                };
            }
            return !kept.is_empty();
        }
        match s {
            t::Stmt::Expr(e) => strip_expr(e, nodes),
            t::Stmt::Let { init: Some(e), .. } => strip_expr(e, nodes),
            t::Stmt::Let { .. } => {}
        }
        true
    });
    if let Some(e) = &mut b.tail {
        strip_expr(e, nodes);
    }
}

fn strip_expr(e: &mut t::Expr, nodes: &[t::NodeId]) {
    match &mut e.kind {
        K::Block(b) | K::Using { body: b, .. } => strip(b, nodes),
        K::If { then, els, .. } | K::IfLet { then, els, .. } => {
            strip(then, nodes);
            if let Some(e) = els {
                strip_expr(e, nodes);
            }
        }
        K::Match { arms, .. } => arms.iter_mut().for_each(|a| strip_expr(&mut a.body, nodes)),
        K::Assign { value, .. } => strip_expr(value, nodes),
        _ => {}
    }
}

/// An `else` that does nothing.
fn empty(ty: t::TyId, node: t::NodeId) -> t::Expr {
    t::Expr {
        node,
        ty,
        role: t::Role::Runtime,
        kind: K::Block(t::Block {
            node,
            ty,
            stmts: vec![],
            tail: None,
        }),
    }
}

/// `e` as a block of its own.
fn wrap(e: &mut t::Expr) -> &mut t::Block {
    let (node, ty) = (e.node, e.ty);
    let old = std::mem::replace(&mut e.kind, K::Abort);
    e.kind = K::Block(t::Block {
        node,
        ty,
        stmts: vec![],
        tail: Some(Box::new(t::Expr {
            node,
            ty,
            role: e.role,
            kind: old,
        })),
    });
    match &mut e.kind {
        K::Block(b) => b,
        _ => unreachable!(),
    }
}

fn h_node(heads: &[t::UsingHead]) -> t::NodeId {
    heads[0].place.node
}

fn stmt_node(s: &t::Stmt) -> t::NodeId {
    match s {
        t::Stmt::Let { pat, .. } => pat.node,
        t::Stmt::Expr(e) => e.node,
    }
}

fn holds_closure(d: &t::TypedDecl, ty: t::TyId) -> bool {
    match d.ty(ty) {
        t::Ty::Closure(_) => true,
        t::Ty::Tuple(ts) | t::Ty::Adt { args: ts, .. } => ts.iter().any(|t| holds_closure(d, *t)),
        _ => false,
    }
}

/// Whether a pattern names a place inside what it matches.
fn binds_place(p: &t::Pat) -> bool {
    let mut xs = vec![];
    bound(p, false, &mut xs);
    !xs.is_empty()
}

/// The locals of a pattern that name places, or all with `every`.
fn bound(p: &t::Pat, every: bool, out: &mut Vec<t::LocalId>) {
    match &p.kind {
        t::PatKind::Bind { local, mode, sub } => {
            if every || *mode != t::BindMode::ByValue {
                out.push(*local);
            }
            sub.iter().for_each(|p| bound(p, every, out));
        }
        t::PatKind::Tuple(ps) | t::PatKind::Variant { fields: ps, .. } | t::PatKind::Or(ps) => {
            ps.iter().for_each(|p| bound(p, every, out));
        }
        t::PatKind::Struct { fields, .. } => fields.iter().for_each(|(_, p)| bound(p, every, out)),
        t::PatKind::Slice {
            prefix,
            rest,
            suffix,
        } => {
            let all = prefix.iter().chain(rest.as_deref()).chain(suffix);
            all.for_each(|p| bound(p, every, out));
        }
        t::PatKind::Deref(p) | t::PatKind::Any { sub: p, .. } => bound(p, every, out),
        _ => {}
    }
}

/// The local a place is a part of, with the fields to it. None for a place
/// reached any other way.
fn root(e: &t::Expr) -> Option<(t::LocalId, Vec<String>)> {
    match &e.kind {
        K::Local(x) => Some((*x, vec![])),
        K::Field { base, field } => {
            let (x, mut path) = root(base)?;
            path.push(field.clone());
            Some((x, path))
        }
        // two elements may be apart: the core decides those
        _ => None,
    }
}

/// What a head such as `x.lend()` borrows: the place that its call, or the
/// first of a chain of calls, is given.
fn lent(e: &t::Expr, exclusive: bool) -> Lent {
    match &e.kind {
        K::Call { args, .. } if !args.is_empty() => lent(&args[0], exclusive),
        K::Borrow { mode, place } => lent(place, exclusive || *mode == t::Mode::Mut),
        K::Deref(e) => lent(e, exclusive),
        _ => (root(e), exclusive),
    }
}

/// The walk forward that finds a use of a place a borrow still holds.
struct Check<'p, 'd> {
    p: &'p Pass<'d>,
    open: Set,
    found: Option<Conflict>,
}

impl Check<'_, '_> {
    fn touch(&mut self, place: &t::Expr, at: t::NodeId, exclusive: bool, does: &'static str) {
        if self.open.none() {
            return;
        }
        if let Some(place) = root(place) {
            self.touch_at(&place, at, exclusive, does);
        }
    }

    fn touch_at(
        &mut self,
        (x, path): &(t::LocalId, Vec<String>),
        at: t::NodeId,
        exclusive: bool,
        does: &'static str,
    ) {
        if self.found.is_some() {
            return;
        }
        for i in self.open.all() {
            let loan = &self.p.loans[i];
            for (lent, alone) in &loan.places {
                let Some((y, held)) = lent else { continue };
                let meet = path.iter().zip(held).all(|(a, b)| a == b);
                if y == x && meet && (exclusive || *alone) {
                    let t::DeclKind::Fn(f) = &self.p.d.kind else {
                        return;
                    };
                    self.found = Some(Conflict {
                        at,
                        name: f.locals[x.0 as usize].name.clone(),
                        does,
                        lent: loan.node,
                        later: loan.last.filter(|n| *n != loan.node),
                    });
                    return;
                }
            }
        }
    }

    fn block(&mut self, b: &t::Block) {
        let mut later = vec![];
        for s in &b.stmts {
            if let Some((after, nodes)) = marker(s) {
                if after {
                    later = nodes;
                } else {
                    self.close(&nodes);
                }
                continue;
            }
            match s {
                t::Stmt::Expr(e) => self.expr(e),
                t::Stmt::Let { init, els, .. } => {
                    init.iter().for_each(|e| self.expr(e));
                    if let Some(b) = els {
                        let open = self.open.clone();
                        self.block(b);
                        self.open = open;
                    }
                }
            }
        }
        if let Some(e) = &b.tail {
            self.expr(e);
        }
        self.close(&later);
    }

    fn close(&mut self, nodes: &[t::NodeId]) {
        for (i, l) in self.p.loans.iter().enumerate() {
            if nodes.contains(&l.node) {
                self.open = self.open.less(&Set::one(i));
            }
        }
    }

    /// Each branch from the same start. They end the same borrows.
    fn branches<'a>(&mut self, bs: impl IntoIterator<Item = &'a t::Expr>) {
        let start = self.open.clone();
        let mut end: Option<Set> = None;
        for b in bs {
            self.open = start.clone();
            self.expr(b);
            if !matches!(self.p.d.ty(b.ty), t::Ty::Never) {
                end = Some(self.open.clone());
            }
        }
        self.open = end.unwrap_or(start);
    }

    fn expr(&mut self, e: &t::Expr) {
        if self.found.is_some() || matches!(e.role, t::Role::Term | t::Role::Prop) {
            return;
        }
        match &e.kind {
            K::Using { heads, body, .. } => {
                let i = (self.p.loans.iter()).position(|l| l.node == h_node(heads));
                let i = i.expect("collected");
                let p = self.p;
                for (h, (place, exclusive)) in heads.iter().zip(&p.loans[i].places) {
                    if let Some(place) = place {
                        self.touch_at(place, h.place.node, *exclusive, "borrowed");
                    }
                }
                self.open.insert(i);
                self.block(body);
                self.open = self.open.less(&Set::one(i));
            }
            K::Block(b) | K::Loop { body: b, .. } | K::TryBlock { body: b, .. } => self.block(b),
            K::If {
                cond, then, els, ..
            } => {
                self.expr(cond);
                self.two(then, els.as_deref());
            }
            K::IfLet {
                links, then, els, ..
            } => {
                self.links(links);
                self.two(then, els.as_deref());
            }
            K::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                self.branches(arms.iter().map(|a| &a.body));
            }
            K::Assign { place, value } => {
                self.expr(value);
                self.touch(place, e.node, true, "written");
            }
            K::CompoundAssign { place, rhs, .. } => {
                self.expr(rhs);
                self.touch(place, e.node, true, "written");
            }
            K::Use { mode, place } => {
                let moved = *mode == t::UseMode::Move;
                let does = if moved { "moved" } else { "read" };
                self.touch(place, e.node, moved, does);
            }
            K::Borrow { mode, place } => {
                self.touch(place, e.node, *mode == t::Mode::Mut, "borrowed");
            }
            _ => {
                for c in children(e) {
                    match c {
                        Child::Expr(e) => self.expr(e),
                        Child::Block(b) => self.block(b),
                    }
                }
            }
        }
    }

    fn two(&mut self, then: &t::Block, els: Option<&t::Expr>) {
        let start = self.open.clone();
        self.block(then);
        let a = std::mem::replace(&mut self.open, start);
        if let Some(e) = els {
            self.expr(e);
        }
        let left = els.is_some_and(|e| matches!(self.p.d.ty(e.ty), t::Ty::Never));
        if left || !self.p.leaves(then) && els.is_some() {
            self.open = a;
        }
    }

    fn links(&mut self, links: &[t::Link]) {
        for l in links {
            match l {
                t::Link::Test(e) | t::Link::Named { test: e, .. } => self.expr(e),
                t::Link::Let { value, .. } => self.expr(value),
            }
        }
    }
}

enum Child<'a> {
    Expr(&'a t::Expr),
    Block(&'a t::Block),
}

/// The parts of `e`, those of a proof included.
fn children(e: &t::Expr) -> Vec<Child<'_>> {
    use Child::{Block as B, Expr as E};
    fn all(es: &[t::Expr]) -> Vec<Child<'_>> {
        es.iter().map(E).collect()
    }
    fn links(ls: &[t::Link]) -> Vec<Child<'_>> {
        let one = |l| match l {
            &t::Link::Test(ref e) | &t::Link::Named { test: ref e, .. } => E(e),
            t::Link::Let { value, .. } => E(value),
        };
        ls.iter().map(one).collect()
    }
    match &e.kind {
        K::Handle(e)
        | K::Constant(e)
        | K::Field { base: e, .. }
        | K::Len { base: e }
        | K::Deref(e)
        | K::Use { place: e, .. }
        | K::Borrow { place: e, .. }
        | K::FreshField { value: e, .. }
        | K::Repeat { value: e, .. }
        | K::AnyMk { value: e, .. }
        | K::Transport { value: e, .. }
        | K::Cast { value: e, .. }
        | K::Take(e)
        | K::Quant { body: e, .. }
        | K::Prove(e)
        | K::Lambda { body: e, .. }
        | K::Unfold { call: e }
        | K::Assume(e)
        | K::Decide(e)
        | K::Classical(e)
        | K::Model(e)
        | K::ToInt(e)
        | K::Snap(e)
        | K::ByProof(e)
        | K::Named { cond: e, .. } => vec![E(e)],
        K::Index { base, index, .. } => vec![E(base), E(index)],
        K::IndexRange {
            base, start, end, ..
        } => [Some(base), start.as_ref(), end.as_ref()]
            .into_iter()
            .flatten()
            .map(|e| E(e))
            .collect(),
        K::SequenceWrite { base, value, .. } => vec![E(base), E(value)],
        K::PlaceTuple { parts, .. } => all(parts),
        K::Tuple(es) | K::Array(es) | K::LogicOp { args: es, .. } | K::PropApp { args: es, .. } => {
            all(es)
        }
        K::Apply { fun: f, args } | K::ApplyProof { proof: f, args } => {
            std::iter::once(E(f)).chain(args.iter().map(E)).collect()
        }
        K::PropBuild {
            witnesses, proofs, ..
        } => witnesses.iter().chain(proofs).map(E).collect(),
        K::Struct { fields, base } => (fields.iter().map(|(_, e)| E(e)))
            .chain(base.as_deref().map(E))
            .collect(),
        K::Variant { fields, .. } => all(fields),
        K::Closure(c) => vec![E(&c.body)],
        K::Prim { args, .. } | K::Builtin { args, .. } => all(args),
        K::Call { args, needs, .. } => args.iter().map(E).chain(passed(needs)).collect(),
        K::CallPtr { f, args, needs, .. } => (std::iter::once(E(f)))
            .chain(args.iter().map(E))
            .chain(passed(needs))
            .collect(),
        K::CompoundAssign { place, rhs, .. } => vec![E(place), E(rhs)],
        K::Assign { place, value } => vec![E(place), E(value)],
        K::Block(b) | K::Loop { body: b, .. } | K::TryBlock { body: b, .. } => vec![B(b)],
        K::If {
            cond, then, els, ..
        } => [E(cond), B(then)]
            .into_iter()
            .chain(els.as_deref().map(E))
            .collect(),
        K::IfLet {
            links: ls,
            then,
            els,
            ..
        } => {
            let mut v = links(ls);
            v.push(B(then));
            v.extend(els.as_deref().map(E));
            v
        }
        K::Match { scrutinee, arms } => {
            let mut v = vec![E(scrutinee)];
            for a in arms {
                v.extend(a.guard.as_ref().map(E));
                v.push(E(&a.body));
            }
            v
        }
        K::Matches {
            scrutinee, guard, ..
        } => (std::iter::once(E(scrutinee)))
            .chain(guard.as_deref().map(E))
            .collect(),
        K::While {
            cond, body, els, ..
        } => [E(cond), B(body)]
            .into_iter()
            .chain(els.as_ref().map(B))
            .collect(),
        K::WhileLet {
            links: ls,
            body,
            els,
            ..
        } => {
            let mut v = links(ls);
            v.push(B(body));
            v.extend(els.as_ref().map(B));
            v
        }
        K::For {
            head,
            next,
            body,
            els,
            ..
        } => [E(head), E(next), B(body)]
            .into_iter()
            .chain(els.as_ref().map(B))
            .collect(),
        K::Using { heads, body, .. } => (heads.iter().map(|h| E(&h.place)))
            .chain([B(body)])
            .collect(),
        K::Break { value, .. } => value.iter().map(|e| E(e)).collect(),
        K::Return(v) => v.iter().map(|e| E(e)).collect(),
        K::Giving { value, entries } => std::iter::once(E(value)).chain(passed(entries)).collect(),
        _ => vec![],
    }
}

fn passed(entries: &[t::Entry]) -> impl Iterator<Item = Child<'_>> {
    entries.iter().filter_map(|e| match e {
        t::Entry::Passed(e) | t::Entry::Given(e) => Some(Child::Expr(e)),
        _ => None,
    })
}

/// Every running expression in `e`, itself first, until `f` says to stop.
fn walk<'a>(e: &'a t::Expr, f: &mut impl FnMut(&'a t::Expr) -> bool) -> bool {
    f(e) && children(e).into_iter().all(|c| match c {
        Child::Expr(e) => walk(e, f),
        Child::Block(b) => walk_block(b, f),
    })
}

fn walk_block<'a>(b: &'a t::Block, f: &mut impl FnMut(&'a t::Expr) -> bool) -> bool {
    b.stmts.iter().all(|s| match s {
        t::Stmt::Expr(e) => walk(e, f),
        t::Stmt::Let { init, els, .. } => {
            init.iter().all(|e| walk(e, f)) && els.iter().all(|b| walk_block(b, f))
        }
    }) && b.tail.iter().all(|e| walk(e, f))
}
