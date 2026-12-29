//! The contexts of chapter 13 (`core.ctx`): a port of the model's
//! `CoreSpec.Context`. Names and shapes follow the model's, so a reader can
//! hold the two side by side.

use super::kernel::{Inst, lookup};
use super::{LogicalTy, Mode, Target, Tm, Ty};
use std::ops::{Deref, DerefMut};
use std::rc::Rc;

/// A list that several states share until one of them changes it. A state
/// is a value, as in the model: each branch, join point and jump keeps its
/// own. Sharing makes keeping one free, and only a change to a list some
/// other state still has copies it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Shared<T>(Rc<Vec<T>>);

impl<T> Default for Shared<T> {
    fn default() -> Self {
        Shared(Rc::default())
    }
}

impl<T> From<Vec<T>> for Shared<T> {
    fn from(list: Vec<T>) -> Self {
        Shared(Rc::new(list))
    }
}

impl<T> FromIterator<T> for Shared<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        Vec::from_iter(items).into()
    }
}

impl<T> Deref for Shared<T> {
    type Target = Vec<T>;
    fn deref(&self) -> &Vec<T> {
        &self.0
    }
}

impl<T: Clone> DerefMut for Shared<T> {
    fn deref_mut(&mut self) -> &mut Vec<T> {
        Rc::make_mut(&mut self.0)
    }
}

impl<'a, T> IntoIterator for &'a Shared<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

/// One step of a place's path, with each index evaluated: a path is fixed
/// where it is used (`core.check.hold`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RProj {
    Field(String),
    Elem(Tm),
    Range(Tm, Tm),
    Payload(String),
    /// `p@any` (`core.any.open`).
    Any,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Root {
    Loc(String),
    Stat(String),
}

/// A place with its indices evaluated.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RPlace {
    pub root: Root,
    pub path: Vec<RProj>,
}

impl RPlace {
    /// Two bounds-checked ranges on exactly the same parent. Equality of
    /// evaluated endpoints proves one disjunct of ranges_apart by reflexivity.
    /// This is for yields only: calls and holds still consume their apart proofs.
    pub(super) fn adjacent_ranges(&self, other: &Self) -> bool {
        match (self.path.split_last(), other.path.split_last()) {
            (Some((RProj::Range(l, h), p)), Some((RProj::Range(a, b), q))) => {
                self.root == other.root && p == q && (h == a || b == l)
            }
            _ => false,
        }
    }

    pub fn root(root: Root) -> RPlace {
        RPlace { root, path: vec![] }
    }

    pub fn push(&self, j: RProj) -> RPlace {
        let mut path = self.path.clone();
        path.push(j);
        RPlace {
            root: self.root.clone(),
            path,
        }
    }

    /// `self` is `b` or a place that `b` is a part of.
    pub fn prefix_of(&self, b: &RPlace) -> bool {
        self.root == b.root && b.path.starts_with(&self.path)
    }

    /// `self` may be `b` or a place that `b` is a part of, at whichever
    /// positions their indices name: equal steps until both take an index
    /// step, after which they may meet (two indices are one at run time
    /// unless proved apart).
    pub fn may_lead(&self, b: &RPlace) -> bool {
        fn indexed(j: &RProj) -> bool {
            matches!(j, RProj::Elem(_) | RProj::Range(..))
        }
        if self.root != b.root {
            return false;
        }
        let mut ys = b.path.iter();
        for x in &self.path {
            let Some(y) = ys.next() else {
                return false;
            };
            if indexed(x) && indexed(y) {
                return true;
            }
            if x != y {
                return false;
            }
        }
        true
    }

    /// `core.check.clear`: a local or a field of one.
    pub fn clearable(&self) -> bool {
        matches!(self.root, Root::Loc(_)) && self.path.iter().all(|j| matches!(j, RProj::Field(_)))
    }
}

/// `core.ctx.content`. An open place records each field's type and whether
/// its enclosing obligation is outstanding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Content {
    Whole(Tm),
    Opened(Vec<(String, Ty, Content)>, bool),
    Moved,
    /// An open trait value place (`core.any.open`): the access recorded at
    /// the `open`, the content it had there, and its one component, the
    /// payload `p@any`, with its type and content.
    AnyOpen(Mode, Tm, Ty, Box<Content>),
}

impl Content {
    /// The path goes into the payload of a trait value place opened with
    /// read access, which `p@any` keeps (`core.any.open`): nothing there is
    /// changed.
    pub fn shared_open_on(&self, path: &[RProj]) -> bool {
        match (self, path) {
            (Content::Opened(fs, _), [RProj::Field(f), rest @ ..]) => fs
                .iter()
                .find(|e| e.0 == *f)
                .is_some_and(|e| e.2.shared_open_on(rest)),
            (Content::AnyOpen(m, _, _, c), [RProj::Any, rest @ ..]) => {
                *m == Mode::Shr || c.shared_open_on(rest)
            }
            _ => false,
        }
    }

    /// An open trait value place is somewhere in the content
    /// (`core.any.exit`). With owned access, an open trait value whose
    /// payload is moved out is moved-out.
    pub fn has_any_open(&self) -> bool {
        match self {
            Content::Opened(fs, _) => fs.iter().any(|e| e.2.has_any_open()),
            Content::AnyOpen(Mode::Val, _, _, c) if **c == Content::Moved => false,
            Content::AnyOpen(..) => true,
            _ => false,
        }
    }

    /// Two contents have one shape: the same fields opened, with the same
    /// obligation, moved-out in the same places and whole in the same
    /// places, whatever the whole contents are (`core.check.join`).
    pub fn same_shape(&self, other: &Content) -> bool {
        match (self, other) {
            (Content::Moved, Content::Moved) | (Content::Whole(_), Content::Whole(_)) => true,
            (Content::Opened(fs, ob), Content::Opened(gs, ob2)) => {
                ob == ob2
                    && fs.len() == gs.len()
                    && fs
                        .iter()
                        .zip(gs)
                        .all(|(f, g)| f.0 == g.0 && f.2.same_shape(&g.2))
            }
            _ => false,
        }
    }

    /// A partly moved content: opened, with every component moved-out,
    /// whole or again partly moved, and at least one moved-out
    /// (`core.check.join`).
    pub fn partly_moved(&self) -> bool {
        match self {
            Content::Opened(fs, _) => {
                fs.iter().all(|e| match &e.2 {
                    Content::Moved | Content::Whole(_) => true,
                    c @ Content::Opened(..) => c.partly_moved(),
                    Content::AnyOpen(..) => false,
                }) && fs
                    .iter()
                    .any(|e| matches!(e.2, Content::Moved | Content::Opened(..)))
            }
            _ => false,
        }
    }

    /// The whole components of a content, each with its path of field
    /// names from the place and its type, the content of a place of type
    /// `ty` (`core.check.join`).
    pub fn whole_paths(&self, ty: &Ty, path: &mut Vec<String>, out: &mut Vec<(Vec<String>, Ty)>) {
        match self {
            Content::Whole(_) => out.push((path.clone(), ty.clone())),
            Content::Opened(fs, _) => {
                for (f, t, c) in fs {
                    path.push(f.clone());
                    c.whole_paths(t, path, out);
                    path.pop();
                }
            }
            _ => {}
        }
    }

    /// The content with each whole component replaced by `name(p)`, where
    /// `p` is the component's path of field names from the place
    /// (`core.check.join`).
    pub fn rename_leaves(
        &self,
        name: &mut dyn FnMut(&[String]) -> Tm,
        path: &mut Vec<String>,
    ) -> Content {
        match self {
            Content::Whole(_) => Content::Whole(name(path)),
            Content::Opened(fs, ob) => Content::Opened(
                fs.iter()
                    .map(|(f, t, c)| {
                        path.push(f.clone());
                        let c2 = c.rename_leaves(name, path);
                        path.pop();
                        (f.clone(), t.clone(), c2)
                    })
                    .collect(),
                *ob,
            ),
            c => c.clone(),
        }
    }
}

/// How a name of `G` is held.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Access {
    Owned,
    Lent(bool),
    Yielded(Vec<bool>),
}

/// An entry of `G`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Local {
    pub ty: Ty,
    pub access: Access,
    pub content: Content,
}

/// What a hold needs at its release (`core.check.release`,
/// `core.check.accessor`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HoldKind {
    Path,
    Accessor {
        inst: Inst,
        finals: Vec<(String, LogicalTy)>,
        writes: Vec<(RPlace, Tm)>,
        result: String,
    },
}

/// A hold in force (`core.check.hold`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hold {
    pub name: String,
    pub held: Vec<(RPlace, Mode)>,
    pub initial: Vec<Tm>,
    pub kind: HoldKind,
    pub entered: bool,
    /// The hold's own place while a scope is entered through it by `&mut`:
    /// held by `&mut` until `exit`, so nothing reads or writes it past what
    /// the scope lent (`core.check.enter.exclusive`).
    pub own: Option<RPlace>,
    /// The implementation's `exit` at the key `enter` returned: the only
    /// function that ends this entry (`core.check.enter.pinned`).
    pub exit_fn: Option<Target>,
    pub exited: bool,
}

impl Hold {
    pub fn new(name: String, held: Vec<(RPlace, Mode)>) -> Hold {
        Hold {
            name,
            held,
            kind: HoldKind::Path,
            initial: vec![],
            entered: false,
            own: None,
            exit_fn: None,
            exited: false,
        }
    }
}

/// `G` with its holds, and `L`. `known` lists the places whose variant a
/// `case` arm or a `select` has fixed. The newest fact is first. `payloads`
/// holds, for a place a `case` on it has not changed, the arm's value of it
/// `V(y..)` over the payload's names: the place keeps its content, and
/// `p@V` reads as `y..` (`G[p@V -> payload]`). The first write through the
/// payload sets the place to that value.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct State {
    pub locals: Shared<(String, Local)>,
    pub holds: Shared<Hold>,
    /// Checked extent transitions, in creation order (RFC 0176).
    pub extents: Shared<(Tm, Tm)>,
    pub logic: Shared<(String, LogicalTy)>,
    pub known: Shared<(RPlace, String)>,
    pub payloads: Shared<(RPlace, String, Tm)>,
    /// The names bound by the enclosing `open`s, type and logical, each
    /// with the trait value type of the place it was opened from
    /// (`core.any.open`).
    pub opened: Shared<(String, Ty)>,
    /// The function's type and const parameters not bounded `Closed`, and
    /// the logical variables declared `Closed` (`core.any.witness`).
    pub open_params: Shared<String>,
    pub closed_vars: Shared<String>,
}

impl Local {
    /// A whole slice or one component of an accessor's returned places.
    fn slice(&self, field: Option<&str>) -> Option<(&Ty, Tm)> {
        match (&self.ty, &self.content, field) {
            (ty @ Ty::Slice { .. }, Content::Whole(t), None) => Some((ty, *t)),
            (_, Content::Opened(fs, _), Some(f)) => {
                fs.iter()
                    .find_map(|(name, ty, c)| match (name == f, ty, c) {
                        (true, Ty::Slice { .. }, Content::Whole(t)) => Some((ty, *t)),
                        _ => None,
                    })
            }
            _ => None,
        }
    }

    pub fn parent_slice(&self, path: &[RProj]) -> Option<Tm> {
        let (field, rest) = match path {
            [RProj::Field(f), rest @ ..] => (Some(f.as_str()), rest),
            _ => (None, path),
        };
        match rest.first()? {
            RProj::Elem(_) | RProj::Range(..) => Some(self.slice(field)?.1),
            _ => None,
        }
    }
}

impl State {
    pub fn listed_slice(&self, x: &super::Listed) -> Option<(&Ty, Tm)> {
        let f = match x.fields.as_slice() {
            [] => None,
            [f] => Some(f.as_str()),
            _ => return None,
        };
        self.lookup(&x.place)?.slice(f)
    }

    /// Walk backwards to the specific snapshot at loan creation. Only a
    /// call, checked join, constrained return or length-preserving subplace
    /// update can produce an edge. An unrelated slice cannot supply it.
    pub fn preserves(&self, old: Tm, mut new: Tm) -> bool {
        for &(to, from) in self.extents.iter().rev() {
            if old == new {
                break;
            }
            if new == to {
                new = from;
            }
        }
        new == old
    }

    pub fn held_extents(&self, l: &Local, initial: &[Tm], ts: &[Tm]) -> bool {
        if initial.len() != ts.len() {
            return false;
        }
        let ok = |ty: &Ty, i: usize| {
            !matches!(ty, Ty::Slice { .. }) || self.preserves(initial[i], ts[i])
        };
        match &l.content {
            Content::Opened(fs, _) => {
                fs.len() == ts.len() && fs.iter().enumerate().all(|(i, e)| ok(&e.1, i))
            }
            _ => ts.len() == 1 && ok(&l.ty, 0),
        }
    }

    pub fn lookup(&self, x: &str) -> Option<&Local> {
        lookup(&self.locals, x)
    }

    /// The entry `lookup` finds, to change.
    pub fn local_mut(&mut self, x: &str) -> Option<&mut Local> {
        let i = self.locals.iter().position(|e| e.0 == x)?;
        Some(&mut self.locals[i].1)
    }

    pub fn set_content(mut self, x: &str, c: Content) -> State {
        if let Some(l) = self.local_mut(x) {
            l.content = c;
        }
        self
    }

    /// The name is bound in `G`, among the holds, or in `L`.
    pub fn has_name(&self, x: &str) -> bool {
        self.locals.iter().any(|e| e.0 == x)
            || self.holds.iter().any(|h| h.name == x)
            || self.logic.iter().any(|e| e.0 == x)
    }

    pub fn add_logic(mut self, xs: impl IntoIterator<Item = (String, LogicalTy)>) -> State {
        self.logic.extend(xs);
        self
    }

    /// The open names (`core.any.witness`): a type or const parameter not
    /// bounded `Closed`, a name bound by an enclosing `open`, or a logical
    /// variable not declared `Closed`.
    pub fn open_names(&self) -> impl Iterator<Item = &String> {
        self.open_params
            .iter()
            .chain(self.opened.iter().map(|e| &e.0))
            .chain(
                self.logic
                    .iter()
                    .map(|e| &e.0)
                    .filter(|x| !self.closed_vars.contains(x)),
            )
    }

    /// The logical variables `xs` are closed from here on: bound as
    /// `Closed` results of a call (`core.any.witness`).
    pub fn close(mut self, xs: impl IntoIterator<Item = String>) -> State {
        let mut xs = xs.into_iter().peekable();
        if xs.peek().is_some() {
            self.closed_vars.extend(xs);
        }
        self
    }

    pub fn add_local(mut self, x: String, l: Local) -> State {
        self.locals.push((x, l));
        self
    }

    pub fn remove_local(mut self, x: &str) -> State {
        self.locals.retain(|e| e.0 != x);
        self
    }

    pub fn drop_hold(mut self, x: &str) -> State {
        self.locals.retain(|e| e.0 != x);
        self.holds.retain(|h| h.name != x);
        self
    }

    /// Some hold in force keeps the local `x` or a part of it held.
    pub fn holds_on(&self, x: &str) -> bool {
        self.any_held(|p, _| matches!(&p.root, Root::Loc(y) if y == x))
    }

    /// `test` holds of some entry of `held`: every use of a place asks this.
    pub fn any_held(&self, mut test: impl FnMut(&RPlace, Mode) -> bool) -> bool {
        self.holds.iter().any(|h| {
            h.held.iter().any(|e| test(&e.0, e.1))
                || h.own.as_ref().is_some_and(|p| test(p, Mode::Mut))
        })
    }

    /// Every place a hold in force keeps held, with its mode; an
    /// exclusive scope's own place is held by `&mut`.
    pub fn held(&self) -> impl Iterator<Item = (&RPlace, Mode)> {
        self.holds.iter().flat_map(|h| {
            h.held
                .iter()
                .map(|e| (&e.0, e.1))
                .chain(h.own.iter().map(|p| (p, Mode::Mut)))
        })
    }

    /// The variant facts that survive a change of the place `p`.
    pub fn forget(mut self, p: &RPlace) -> State {
        if self.known.iter().any(|e| p.may_lead(&e.0)) {
            self.known.retain(|e| !p.may_lead(&e.0));
        }
        if self.payloads.iter().any(|e| p.may_lead(&e.0)) {
            self.payloads.retain(|e| !p.may_lead(&e.0));
        }
        self
    }

    /// The arm's value of `p` that fixes `p@v`, while a `case` on `p` has
    /// not changed it.
    pub fn payload_value(&self, p: &RPlace, v: &str) -> Option<&Tm> {
        self.payloads
            .iter()
            .find(|e| e.0 == *p && e.1 == v)
            .map(|e| &e.2)
    }

    /// The payload entry a write of `p` goes through, if any.
    pub fn payload_under(&self, p: &RPlace) -> Option<(RPlace, Tm)> {
        self.payloads
            .iter()
            .find(|e| e.0.push(RProj::Payload(e.1.clone())).prefix_of(p))
            .map(|e| (e.0.clone(), e.2))
    }
}

/// A join point's or loop's signature, with the state at its statement.
#[derive(Debug, Clone)]
pub struct JoinSig {
    pub listed: Vec<super::Listed>,
    pub params: Vec<(String, LogicalTy)>,
    pub base: State,
}

/// `J`, innermost first. A loop contributes its head under its name and its
/// exit under the name with `.exit` appended.
#[derive(Clone, Copy)]
pub enum Joins<'a> {
    Nil,
    Cons(&'a str, &'a JoinSig, &'a Joins<'a>),
}

impl<'a> Joins<'a> {
    pub fn lookup(&self, j: &str) -> Option<&'a JoinSig> {
        let mut at = *self;
        loop {
            match at {
                Joins::Nil => return None,
                Joins::Cons(name, sig, rest) => {
                    if name == j {
                        return Some(sig);
                    }
                    at = *rest;
                }
            }
        }
    }
}

/// How two places stand (`core.check.apart`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Sep {
    Disjoint,
    Overlap,
    Given(LogicalTy),
}
