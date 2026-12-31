//! No constant is defined by itself (`core.check.const.order`).
//!
//! A length may be a constant at its arguments, `[u8; C::BLOCK]`, and a
//! constant may ask for a size. So a constant, a static or a type could need
//! itself. As `CoreSpec.ConstOrder` does in the model, this follows what a
//! program names, at the arguments that it gives and in its proofs too, and
//! refuses a circle.
//!
//! A program in which no constant is a const argument has no such circle, and
//! nothing is followed for it. Nor is a declaration that leads to no constant,
//! whatever its arguments are.
use super::declared::{Declaration, asks};
use super::*;
use crate::chapter13::{Callee, Intrinsic, RVal, Stmt, erase};
use crate::layered::LayeredVec;

/// What is followed, at arguments that are known or not.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Type(Id),
    Const(Sym, List),
    /// A function that is called or named.
    Function(FnId, List),
    /// One that runs to compute a constant, which has no value before that.
    Run(FnId, List),
}

/// A node with what is known of the unknown types in it.
type At = (Node, Scope);

/// What a node leads to: all that it names, and of that what it needs.
#[derive(Default)]
struct Out {
    names: Vec<At>,
    needs: Vec<At>,
}

/// A declaration, whatever its arguments are.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Name {
    /// Any constant.
    Constant,
    Type(Sym),
    Trait(Sym),
    Implementation(u32),
    Function(FnId),
}

/// The types of a function: those of its parameters and results, and those
/// that its body writes, over its type parameters and what the body opens.
struct Written {
    signature: Vec<Id>,
    body: Vec<Id>,
}

struct Circles<'p> {
    follow: Follow<'p>,
    fields: FxMap<Sym, Arc<[Id]>>,
    written: FxMap<FnId, Arc<Written>>,
    /// Whether each declaration leads to a constant.
    leads: FxMap<Name, bool>,
    /// The implementations of each trait.
    implementations: FxMap<Sym, Vec<u32>>,
    /// The functions that never return.
    aborts: FxSet<&'p str>,
}

/// What each node needs.
type Found = FxMap<At, Vec<At>>;

pub(super) fn check(p: &Program, library: Library) -> Option<Rejected> {
    if p.constants.is_empty() {
        return None;
    }
    if p.erased_fns.is_empty() {
        return check_all(p, library);
    }
    // those that a program lists apart are followed like the others
    let mut all = p.clone();
    for (name, (sig, body)) in p.erased_fns.iter() {
        all.fns.push((name.clone(), sig.clone()));
        if let Some(body) = body {
            all.bodies.push((name.clone(), body.clone()));
        }
    }
    check_all(&all, library)
}

fn check_all(p: &Program, library: Library) -> Option<Rejected> {
    // without the table, a constant is named also where its value is known
    let mut follow = Follow::empty(p, library, NESTING, INSTANCES);
    follow.logical = true;
    let mut implementations: FxMap<Sym, Vec<u32>> = FxMap::default();
    for (i, imp) in p.impls.iter().enumerate() {
        let r#trait = follow.kept.types.sym(&imp.r#trait);
        implementations.entry(r#trait).or_default().push(i as u32);
    }
    let mut circles = Circles {
        follow,
        fields: FxMap::default(),
        written: FxMap::default(),
        leads: FxMap::default(),
        implementations,
        aborts: (p.fns.iter())
            .filter(|(_, sig)| sig.intrinsic == Some(Intrinsic::Abort))
            .map(|(name, _)| &**name)
            .collect(),
    };
    let limit = |detail: String| Rejected {
        function: String::new(),
        limit: Limit::Circle,
        detail,
        steps: vec![],
    };
    let mut todo = circles.roots();
    let mut found: Found = FxMap::default();
    let mut order = vec![];
    while let Some(at) = todo.pop() {
        let (n, scope) = circles.known(at);
        if found.contains_key(&(n, scope)) || !circles.leads(n) {
            continue;
        }
        if circles.too_deep(n) {
            return Some(limit(format!(
                "the program names a type that nests more than {NESTING} deep"
            )));
        }
        if order.len() >= INSTANCES as usize {
            return Some(limit(format!(
                "the program names more than {INSTANCES} types, constants and functions"
            )));
        }
        if let Node::Run(g, _) = n
            && !circles.ends(g)
        {
            return Some(limit(
                "a function that computes a constant may run without end".to_string(),
            ));
        }
        let out = circles.out(n, scope);
        let needs = out.needs.iter().map(|&n| circles.known(n)).collect();
        found.insert((n, scope), needs);
        order.push((n, scope));
        todo.extend(out.needs.into_iter().chain(out.names));
    }
    let circle = circle(&order, &found)?;
    let shown: Vec<_> = circle.iter().map(|n| circles.show(n.0)).collect();
    let next = shown.iter().cycle().skip(1);
    let steps = (shown.iter().zip(next))
        .map(|((name, types), (next, next_types))| Step {
            function: written(name, types),
            path: vec![],
            needs: Needs::Function {
                name: next.clone(),
                types: next_types.clone(),
            },
        })
        .collect();
    Some(Rejected {
        steps,
        ..limit("a constant, a static or a type needs itself".to_string())
    })
}

fn written(name: &str, types: &[String]) -> String {
    match types.is_empty() {
        true => name.to_string(),
        false => format!("{name}<{}>", types.join(", ")),
    }
}

/// The nodes of a circle, each of which needs the next, and the last the
/// first.
fn circle(order: &[At], found: &Found) -> Option<Vec<At>> {
    let mut done: FxSet<At> = FxSet::default();
    let mut on_way: FxSet<At> = FxSet::default();
    // each with how many of its needs were looked at
    let mut way: Vec<(At, usize)> = vec![];
    for &root in order {
        if done.contains(&root) {
            continue;
        }
        on_way.insert(root);
        way.push((root, 0));
        while let Some((n, at)) = way.last_mut() {
            // what leads to no constant was not followed
            let Some(&next) = found.get(n).and_then(|needs| needs.get(*at)) else {
                on_way.remove(n);
                done.insert(*n);
                way.pop();
                continue;
            };
            *at += 1;
            if on_way.contains(&next) {
                let from = way.iter().position(|w| w.0 == next);
                return Some(way[from.unwrap_or(0)..].iter().map(|w| w.0).collect());
            }
            if !done.contains(&next) {
                on_way.insert(next);
                way.push((next, 0));
            }
        }
    }
    None
}

/// The rows of a table that are not the library's, if that was checked when
/// it was made.
fn rows<T: Clone>(rows: &LayeredVec<T>, library: Library) -> impl Iterator<Item = &T> {
    let skip = match library {
        Library::Follow => 0,
        Library::Checked => rows.layers().0.len(),
    };
    rows.iter().skip(skip)
}

impl<'p> Circles<'p> {
    /// The node with only what the scope says of the unknown types in it, so
    /// that it is told from the same types where something else is known.
    fn known(&mut self, (n, scope): At) -> At {
        let types = match n {
            Node::Type(t) => self.follow.kept.types.list(&[t]),
            Node::Const(_, ts) | Node::Function(_, ts) | Node::Run(_, ts) => ts,
        };
        (n, self.follow.narrow(types, scope))
    }

    /// Whether every run of `g` ends, if those of the functions that it calls
    /// do: its body has no loop, calls through no pointer, opens no trait
    /// value and does not abort, and it has a body. A function that calls
    /// itself needs itself.
    fn ends(&self, g: FnId) -> bool {
        let p = self.follow.p;
        let Some((sig, body)) = self.follow.kept.functions[g as usize].at else {
            // the language provides it
            return true;
        };
        if p.fns[sig as usize].1.erased {
            return true;
        }
        let Some(body) = body else {
            return false;
        };
        let mut ends = true;
        erase::statements(&p.bodies.read(body as usize), |s, _| {
            ends &= !matches!(
                s,
                Stmt::Loop { .. }
                    | Stmt::OpenAny { .. }
                    | Stmt::Assign {
                        r: RVal::CallPtr { .. },
                        ..
                    }
            );
            // after a call that never returns, the function would promise anything
            if let Stmt::Assign {
                r: RVal::Call { f, .. },
                ..
            } = s
                && let Callee::Fn { g } = &f.callee
            {
                ends &= !self.aborts.contains(&**g);
            }
        });
        ends
    }

    /// Whether a node can lead to a constant, judged by names alone. Every
    /// circle passes through one: types and logical definitions that need
    /// themselves without a constant are refused with their declarations.
    fn leads(&mut self, n: Node) -> bool {
        let mut names = vec![];
        match n {
            Node::Type(t) => self.follow.names_in(&[t], &mut names),
            // what computes a constant has to end, whatever it names
            Node::Const(..) | Node::Run(..) => return true,
            Node::Function(g, ts) => {
                names.push(Name::Function(g));
                let ts = self.follow.kept.types.parts(ts).clone();
                self.follow.names_in(&ts, &mut names);
            }
        }
        names.into_iter().any(|n| self.name_leads(n))
    }

    fn name_leads(&mut self, start: Name) -> bool {
        // each with the one that named it
        let mut by: FxMap<Name, Name> = FxMap::default();
        by.insert(start, start);
        let mut todo = vec![start];
        let mut names = vec![];
        while let Some(n) = todo.pop() {
            let known = match n {
                Name::Constant => Some(true),
                n => self.leads.get(&n).copied(),
            };
            match known {
                Some(true) => {
                    let mut n = n;
                    while by[&n] != n {
                        n = by[&n];
                        self.leads.insert(n, true);
                    }
                    return true;
                }
                Some(false) => continue,
                None => {}
            }
            self.named_by(n, &mut names);
            for next in names.drain(..) {
                if let std::collections::hash_map::Entry::Vacant(e) = by.entry(next) {
                    e.insert(n);
                    todo.push(next);
                }
            }
        }
        // all that it leads to was seen
        self.leads.extend(by.into_keys().map(|n| (n, false)));
        false
    }

    /// What a declaration names.
    fn named_by(&mut self, n: Name, out: &mut Vec<Name>) {
        match n {
            Name::Constant => {}
            Name::Type(name) => {
                let fields = self.fields(name);
                let f = &mut self.follow;
                f.names_in(&fields, out);
                let (params, drop) = match f.declaration(name) {
                    Some(Declaration::Struct(d)) => (&*d.type_params, &d.drop),
                    Some(Declaration::Enum(d)) => (&*d.type_params, &d.drop),
                    None => return,
                };
                let params = f.declared_params(params);
                f.names_in_params(&params, out);
                if let Some(Callable::Function(g)) = drop.as_ref().and_then(|g| f.callable(g)) {
                    out.push(Name::Function(g));
                }
            }
            Name::Trait(name) => {
                let of = self.implementations.get(&name).into_iter().flatten();
                out.extend(of.map(|&i| Name::Implementation(i)));
                let f = &mut self.follow;
                let (Some(d), Some(t)) = (f.declared_trait(name), f.trait_named(name)) else {
                    return;
                };
                f.names_in_bounds(d.brings.iter(), out);
                f.names_in_bounds(d.assoc_bounds.iter().map(|b| &b.1), out);
                out.extend(d.defaults.iter().filter_map(|m| m.1).map(Name::Function));
                for m in &d.members {
                    f.names_in_params(&m.params, out);
                }
                for (_, sig) in &t.members {
                    let own = sig.type_params.iter().map(|p| p.name.as_str());
                    let names: Vec<&str> = std::iter::once("Self")
                        .chain(t.params.iter().map(|x| &**x))
                        .chain(own)
                        .collect();
                    for t in sig.signature_types() {
                        let t = f.over_names(t, &names);
                        f.names_in(&[t], out);
                    }
                }
            }
            Name::Implementation(i) => {
                let f = &mut self.follow;
                let imp = f.implementation_at(i);
                f.names_in_params(&imp.params, out);
                let head = f.kept.types.parts(imp.head).clone();
                f.names_in(&head, out);
                for (_, t) in &imp.assocs {
                    f.names_in(&[*t], out);
                }
                out.extend(imp.members.iter().filter_map(|m| m.1).map(Name::Function));
                let Some(row) = f.p.impls.get(f.kept.places[i as usize] as usize) else {
                    return;
                };
                let name = f.kept.types.sym(&row.r#trait);
                let Some(d) = f.declared_trait(name) else {
                    return;
                };
                out.extend(d.defaults.iter().filter_map(|m| m.1).map(Name::Function));
                // what it has to meet beyond the trait
                out.extend(d.brings[1..].iter().map(|b| Name::Trait(b.r#trait)));
                out.extend(d.assoc_bounds.iter().map(|b| Name::Trait(b.1.r#trait)));
            }
            Name::Function(g) => {
                let written = self.written(g);
                let f = &mut self.follow;
                f.names_in(&written.signature, out);
                f.names_in(&written.body, out);
                let params = f.params_of(g);
                f.names_in_params(&params, out);
                let body = f.body_of(g);
                for o in &body.opened {
                    f.names_in(&[o.ty], out);
                }
                for need in &body.needs {
                    let (ts, more) = types_of(need);
                    for ts in [ts, more] {
                        let ts = f.kept.types.parts(ts).clone();
                        f.names_in(&ts, out);
                    }
                    match *need {
                        Need::Function(g, _) => out.push(Name::Function(g)),
                        Need::Member { r#trait, .. } => out.push(Name::Trait(r#trait)),
                        Need::TraitValue { ty, .. } => f.names_in(&[ty], out),
                        Need::Bytes(..) | Need::End(_) => {}
                    }
                }
            }
        }
    }

    fn too_deep(&self, n: Node) -> bool {
        match n {
            Node::Type(t) => self.follow.nests_too_deep(t),
            Node::Const(_, ts) | Node::Function(_, ts) | Node::Run(_, ts) => {
                self.follow.too_deep(ts)
            }
        }
    }

    /// The name of a node, and its arguments, as a message shows them.
    fn show(&self, n: Node) -> (String, Vec<String>) {
        let types = &self.follow.kept.types;
        let all = |ts: List| types.parts(ts).iter().map(|&t| types.show(t, 4)).collect();
        match n {
            Node::Type(t) => (types.show(t, 4), vec![]),
            Node::Const(k, ts) => (types.name(k).to_string(), all(ts)),
            Node::Function(f, ts) | Node::Run(f, ts) => (self.follow.name(f).to_string(), all(ts)),
        }
    }

    /// Where the check starts: each declaration at unknown types.
    fn roots(&mut self) -> Vec<(Node, Scope)> {
        let f = &mut self.follow;
        let (p, library) = (f.p, f.kept.library);
        let mut out = vec![];
        let unknown = |f: &mut Follow<'p>, name: &str, params: &'p [c::TyParam]| {
            let params = f.declared_params(params);
            let types = f.unknown_named(name, &params);
            let scope = f.unknown(&params, &types, &types, EMPTY);
            (types, scope)
        };
        let structs = rows(&p.structs, library).map(|d| (&*d.name, &*d.type_params));
        let enums = rows(&p.enums, library).map(|d| (&*d.name, &*d.type_params));
        for (name, params) in structs.chain(enums) {
            let (types, scope) = unknown(f, name, params);
            let head = Head::Named(f.kept.types.sym(name));
            out.push((Node::Type(f.kept.types.of(head, &types)), scope));
        }
        for i in rows(&p.impls, library) {
            let (types, scope) = unknown(f, &i.name, &i.type_params);
            let assocs = i.assoc_tys.iter().map(|a| &a.1);
            for t in std::iter::once(&i.ty).chain(&i.args).chain(assocs) {
                let t = f.over(t, &i.type_params);
                let t = f.close(t, &types, scope);
                out.push((f.node(t), scope));
            }
        }
        for d in rows(&p.constants, library) {
            let (types, scope) = unknown(f, &d.name, &d.type_params);
            let name = f.kept.types.sym(&d.name);
            out.push((Node::Const(name, f.kept.types.list(&types)), scope));
        }
        for v in rows(&p.const_values, library) {
            let t = f.known_constant(&v.r#const);
            out.push((f.node(t), EMPTY));
        }
        for d in rows(&p.statics, library) {
            let t = f.over(&d.ty, &[]);
            let t = f.close(t, &[], EMPTY);
            out.push((f.node(t), EMPTY));
        }
        f.roots();
        let functions = std::mem::take(&mut f.todo);
        out.extend(
            functions
                .iter()
                .map(|i| (Node::Function(i.function, i.types), i.scope)),
        );
        out
    }

    fn out(&mut self, n: Node, scope: Scope) -> Out {
        match n {
            Node::Type(t) => self.of_type(t, scope),
            Node::Const(k, types) => {
                let f = &mut self.follow;
                let name = f.kept.types.name(k);
                let computes = f.p.constants.iter().find(|d| d.name == name);
                let run = computes.and_then(|d| f.callable(&d.r#fn));
                let Some(Callable::Function(g)) = run else {
                    return Out::default();
                };
                let types = f.settle_list(types);
                let at = f.kept.types.parts(types).iter();
                Out {
                    names: at.map(|&t| (f.node(t), scope)).collect(),
                    needs: vec![(Node::Run(g, types), scope)],
                }
            }
            Node::Function(g, types) => {
                let (mut out, uses) = self.of_function(g, types, scope);
                out.names.extend(uses);
                out
            }
            Node::Run(g, types) => {
                let (mut out, uses) = self.of_function(g, types, scope);
                let uses = uses.into_iter().map(|(n, scope)| match n {
                    Node::Function(g, types) => (Node::Run(g, types), scope),
                    n => (n, scope),
                });
                out.needs.extend(uses);
                out
            }
        }
    }

    /// What a type leads to. What it holds inline it needs; what a pointer
    /// leads to is only named.
    fn of_type(&mut self, t: Id, scope: Scope) -> Out {
        let mut out = Out::default();
        let n = self.follow.kept.types.node(t);
        let parts = self.follow.kept.types.parts(n.parts).clone();
        let node = |c: &Self, t: Id| (c.follow.node(t), scope);
        match n.head {
            Head::Ptr | Head::Static | Head::Slice | Head::Fn(_) | Head::Logical => {
                out.names.extend(parts.iter().map(|&t| node(self, t)));
            }
            Head::Tuple | Head::Array => {
                out.needs.extend(parts.iter().map(|&t| node(self, t)));
            }
            Head::Any(form) => {
                let (&body, bounds) = parts.split_last().expect("a trait value type has a body");
                out.names.extend(bounds.iter().map(|&t| node(self, t)));
                // read with what the binders say of the hidden types
                let f = &mut self.follow;
                let count = f.kept.forms[&form].0.len();
                let hidden: Vec<Id> = (0..count)
                    .map(|i| {
                        let s = f.kept.types.sym(&format!("any {t}'{i}"));
                        f.kept.types.leaf(Head::Unknown(s, true))
                    })
                    .collect();
                let scope = f.open(t, &hidden, scope);
                let body = f.kept.types.unbind(body, 0, &hidden);
                let body = f.close(body, &[], scope);
                out.needs.push((f.node(body), scope));
            }
            Head::Named(_) | Head::Assoc(..) => {
                for &t in parts.iter() {
                    match node(self, t) {
                        n @ (Node::Const(..), _) => out.needs.push(n),
                        n => out.names.push(n),
                    }
                }
                if let Head::Named(name) = n.head {
                    for &t in self.fields(name).iter() {
                        let t = self.follow.close(t, &parts, scope);
                        out.needs.push(node(self, t));
                    }
                }
            }
            Head::Const(_)
            | Head::Constant(_)
            | Head::Leaf(_)
            | Head::Param(_)
            | Head::Binder(..)
            | Head::Unknown(..)
            | Head::Undefined(_) => {}
        }
        out
    }

    /// All that the size of the declared type depends on, over its type
    /// parameters.
    fn fields(&mut self, name: Sym) -> Arc<[Id]> {
        if let Some(fields) = self.fields.get(&name) {
            return fields.clone();
        }
        let fields: Arc<[Id]> = match self.follow.declaration(name) {
            Some(d) => self.follow.inline(d).into(),
            None => Arc::new([]),
        };
        self.fields.insert(name, fields.clone());
        fields
    }

    fn written(&mut self, g: FnId) -> Arc<Written> {
        if let Some(written) = self.written.get(&g) {
            return written.clone();
        }
        let written = Arc::new(self.follow.written(g));
        self.written.insert(g, written.clone());
        written
    }

    /// What a function at its types leads to: what it needs, its signature,
    /// and what it uses. One that runs to compute a constant needs that too.
    /// Its type arguments, what it knows of them by its bounds, and what its
    /// evidence brings are only named.
    fn of_function(&mut self, g: FnId, types: List, scope: Scope) -> (Out, Vec<At>) {
        let written = self.written(g);
        let f = &mut self.follow;
        let at = f.kept.types.parts(types).clone();
        let mut out = Out::default();
        for &t in &written.signature {
            let t = f.close(t, &at, scope);
            out.needs.push((f.node(t), scope));
        }
        out.names.extend(at.iter().map(|&t| (f.node(t), scope)));
        let params = f.params_of(g);
        let brought = self.met(&params, &at, scope, &mut out.names);
        self.behind(brought, false, scope, &mut out.names);
        let f = &mut self.follow;
        let body = f.body_of(g);
        let (env, scope) = f.environment(&body, types, scope);
        let mut uses = vec![];
        for &t in &written.body {
            let t = f.close(t, &env, scope);
            uses.push((f.node(t), scope));
        }
        for need in &body.needs {
            let (ts, more) = types_of(need);
            for ts in [ts, more] {
                let ts = f.close_list(ts, &env, scope);
                let ts = f.kept.types.parts(ts).iter();
                out.names.extend(ts.map(|&t| (f.node(t), scope)));
            }
        }
        // what another function has passed already counts for this one too
        f.kept.ended = FxSet::default();
        f.kept.tables = FxSet::default();
        f.ask_all(&body, &env, scope);
        f.passed = None;
        uses.extend(self.asked());
        let hidden = self.hidden(&body, &env, scope);
        self.behind(hidden, true, scope, &mut out.names);
        (out, uses)
    }

    /// The functions that were asked for.
    fn asked(&mut self) -> Vec<At> {
        let asked = std::mem::take(&mut self.follow.asked).into_iter();
        let node = |(g, types, scope, _)| (Node::Function(g, types), scope);
        asked.map(node).collect()
    }

    /// The bounds behind the trait values that a body makes, or of a method
    /// that it calls through a trait, each with the type that meets it.
    fn hidden(&mut self, body: &Body, env: &[Id], scope: Scope) -> Vec<(Id, Bound)> {
        let f = &mut self.follow;
        let mut out: Vec<(Id, Bound)> = vec![];
        for need in &body.needs {
            match *need {
                Need::TraitValue { ty, types } => {
                    let ty = f.close(ty, env, scope);
                    let types = f.close_list(types, env, scope);
                    let types = f.kept.types.parts(types).clone();
                    let bounds = f.bounds_of(ty, &types);
                    for (&t, (bounds, _)) in types.iter().zip(bounds) {
                        out.extend(bounds.into_iter().map(|b| (t, b)));
                    }
                }
                Need::Member {
                    r#trait,
                    args,
                    name,
                    types,
                } => {
                    let args = f.close_list(args, env, scope);
                    let types = f.close_list(types, env, scope);
                    let args = f.kept.types.parts(args).clone();
                    let types = f.kept.types.parts(types).clone();
                    let Some((&recv, rest)) = args.split_first() else {
                        continue;
                    };
                    let bound = Bound {
                        r#trait,
                        args: f.kept.types.list(rest),
                        fixed: Arc::new([]),
                    };
                    out.push((recv, bound));
                    let Some(d) = f.declared_trait(r#trait) else {
                        continue;
                    };
                    let Some(m) = d.members.iter().find(|m| m.name == name) else {
                        continue;
                    };
                    let all: Vec<Id> = args.iter().chain(types.iter()).copied().collect();
                    for (p, &t) in m.params.iter().zip(types.iter()) {
                        for b in p.bounds.iter() {
                            out.push((t, f.close_bound(b, &all, scope)));
                        }
                    }
                }
                Need::Function(..) | Need::Bytes(..) | Need::End(_) => {}
            }
        }
        out
    }

    /// The bounds of type parameters at the types `at`, each with the type
    /// that meets it. The types in them are named.
    fn met(
        &mut self,
        params: &Params,
        at: &[Id],
        scope: Scope,
        out: &mut Vec<At>,
    ) -> Vec<(Id, Bound)> {
        let f = &mut self.follow;
        let mut met = vec![];
        for (p, &t) in params.iter().zip(at) {
            for b in p.bounds.iter() {
                let b = f.close_bound(b, at, scope);
                let args = f.kept.types.parts(b.args).iter();
                let types = args.chain(b.fixed.iter().map(|x| &x.1));
                out.extend(types.map(|&t| (f.node(t), scope)));
                met.push((t, b));
            }
        }
        met
    }

    /// What stands behind the bounds `todo`, also through what the
    /// supertraits and the associated types have to meet. The laws of an
    /// implementation can be used wherever it is known, so they are named,
    /// and so are the types that it is at. Behind a trait value (`all`) the
    /// associated types are named as well: it hides the type, and code that
    /// opens it may ask for the size of any of these. An implementation that
    /// leads to no constant is not followed.
    fn behind(&mut self, mut todo: Vec<(Id, Bound)>, all: bool, scope: Scope, out: &mut Vec<At>) {
        let mut seen: FxSet<(u32, List)> = FxSet::default();
        while let Some((t, b)) = todo.pop() {
            let f = &mut self.follow;
            let args: Vec<Id> = std::iter::once(t)
                .chain(f.kept.types.parts(b.args).iter().copied())
                .collect();
            let list = f.kept.types.list(&args);
            let Some((i, types)) = f.implementation(b.r#trait, list, scope) else {
                continue;
            };
            if !seen.insert((i, types)) {
                continue;
            }
            let at = f.kept.types.parts(types).clone();
            let mut names = vec![Name::Implementation(i)];
            f.names_in(&at, &mut names);
            if !names.into_iter().any(|n| self.name_leads(n)) {
                continue;
            }
            let f = &mut self.follow;
            let imp = f.implementation_at(i);
            out.extend(at.iter().map(|&t| (f.node(t), scope)));
            let met = self.met(&imp.params, &at, scope, out);
            let f = &mut self.follow;
            // the search refuses such a type
            if f.too_deep(types) {
                continue;
            }
            todo.extend(met);
            let Some(d) = f.declared_trait(b.r#trait) else {
                continue;
            };
            for s in &d.brings[1..] {
                todo.push((t, f.close_bound(s, &args, scope)));
            }
            for &(name, assoc) in &imp.assocs {
                let assoc = f.close(assoc, &at, scope);
                if all {
                    out.push((f.node(assoc), scope));
                }
                for (_, b) in d.assoc_bounds.iter().filter(|b| b.0 == name) {
                    todo.push((assoc, f.close_bound(b, &args, scope)));
                }
            }
            for m in d.members.iter().filter(|m| !m.runs) {
                f.member_at_unknown(b.r#trait, &args, m, scope);
            }
            let laws = self.asked();
            out.extend(laws);
        }
    }
}

/// The types that a need is at, receiver first.
fn types_of(need: &Need) -> (List, List) {
    match *need {
        Need::Function(_, types) | Need::Bytes(_, types) | Need::End(types) => (types, NONE),
        Need::Member { args, types, .. } => (args, types),
        Need::TraitValue { types, .. } => (types, NONE),
    }
}

impl<'p> Follow<'p> {
    /// A closed type as what is followed for it.
    fn node(&self, t: Id) -> Node {
        let n = self.kept.types.node(t);
        match n.head {
            Head::Constant(k) => Node::Const(k, n.parts),
            _ => Node::Type(t),
        }
    }

    /// The declarations that types name.
    fn names_in(&self, ts: &[Id], out: &mut Vec<Name>) {
        let mut seen: FxSet<Id> = FxSet::default();
        let mut todo = ts.to_vec();
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            let n = self.kept.types.node(t);
            match n.head {
                Head::Constant(_) => out.push(Name::Constant),
                Head::Named(s) => out.push(Name::Type(s)),
                Head::Assoc(i, _) => out.push(Name::Trait(i)),
                Head::Any(form) => {
                    let binders = self.kept.forms[&form].0.iter();
                    out.extend(binders.flat_map(|b| &b.0).map(|b| Name::Trait(b.0)));
                }
                _ => {}
            }
            todo.extend(self.kept.types.parts(n.parts).iter());
        }
    }

    fn names_in_bounds<'b>(&self, bounds: impl Iterator<Item = &'b Bound>, out: &mut Vec<Name>) {
        for b in bounds {
            out.push(Name::Trait(b.r#trait));
            self.names_in(&self.kept.types.parts(b.args).clone(), out);
            for x in b.fixed.iter() {
                self.names_in(&[x.1], out);
            }
        }
    }

    fn names_in_params(&self, params: &Params, out: &mut Vec<Name>) {
        self.names_in_bounds(params.iter().flat_map(|p| p.bounds.iter()), out);
    }

    fn declaration(&self, name: Sym) -> Option<Declaration<'p>> {
        let p = self.p;
        Some(match *self.kept.declared_ids.get(&name)? {
            (false, i) => Declaration::Struct(&p.structs[i as usize]),
            (true, i) => Declaration::Enum(&p.enums[i as usize]),
        })
    }

    /// What of its types the function `g` says and its body writes.
    fn written(&mut self, g: FnId) -> Written {
        let p = self.p;
        let Some((sig, body)) = self.kept.functions[g as usize].at else {
            return Written {
                signature: vec![],
                body: vec![],
            };
        };
        let sig = &p.fns[sig as usize].1;
        let mut names: Vec<&str> = sig.type_params.iter().map(|p| p.name.as_str()).collect();
        let signature = (sig.signature_types())
            .map(|t| self.over_names(t, &names))
            .collect();
        let mut types = vec![];
        if let Some(body) = body {
            let body = p.bodies.read(body as usize);
            asks(&body, |ask, _| {
                if let Ask::Opens { types, .. } = ask {
                    names.extend(types.iter().map(String::as_str));
                }
            });
            let mut seen = FxSet::default();
            body.written_types(&mut |t| {
                let t = self.over_names(t, &names);
                if seen.insert(t) {
                    types.push(t);
                }
            });
        }
        Written {
            signature,
            body: types,
        }
    }
}
