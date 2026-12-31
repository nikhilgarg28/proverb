//! No constant is defined by itself (`core.check.const.order`).
//!
//! A length may be a constant at its arguments, `[u8; C::BLOCK]`, and a
//! constant may ask for a size. So a constant, a static or a type could need
//! itself. As `CoreSpec.ConstOrder` does in the model, this follows what a
//! program names, at the arguments that it gives, and refuses a circle.
//!
//! A program in which no constant is a const argument has no such circle, and
//! nothing is followed for it.
use super::declared::{Declaration, asks};
use super::*;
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

/// What a node leads to: all that it names, and of that what it needs.
#[derive(Default)]
struct Out {
    names: Vec<(Node, Scope)>,
    needs: Vec<(Node, Scope)>,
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
}

/// How a node was left: its place among all, and those that it needs.
type Found = FxMap<Node, Vec<Node>>;

pub(super) fn check(p: &Program, library: Library) -> Option<Rejected> {
    if p.constants.is_empty() {
        return None;
    }
    // without the table, a constant is named also where its value is known
    let mut follow = Follow::empty(p, library, NESTING, INSTANCES);
    follow.logical = true;
    let mut circles = Circles {
        follow,
        fields: FxMap::default(),
        written: FxMap::default(),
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
    while let Some((n, scope)) = todo.pop() {
        if found.contains_key(&n) {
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
        let out = circles.out(n, scope);
        found.insert(n, out.needs.iter().map(|n| n.0).collect());
        order.push(n);
        todo.extend(out.needs.into_iter().chain(out.names));
    }
    let circle = circle(&order, &found)?;
    let shown: Vec<_> = circle.iter().map(|&n| circles.show(n)).collect();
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
fn circle(order: &[Node], found: &Found) -> Option<Vec<Node>> {
    let mut done: FxSet<Node> = FxSet::default();
    let mut on_way: FxSet<Node> = FxSet::default();
    // each with how many of its needs were looked at
    let mut way: Vec<(Node, usize)> = vec![];
    for &root in order {
        if done.contains(&root) {
            continue;
        }
        on_way.insert(root);
        way.push((root, 0));
        while let Some((n, at)) = way.last_mut() {
            let Some(&next) = found[n].get(*at) else {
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
                let scope = f.narrow(types, scope);
                Out {
                    needs: vec![(Node::Run(g, types), scope)],
                    ..Out::default()
                }
            }
            Node::Function(g, types) => self.of_function(g, types, scope),
            Node::Run(g, types) => {
                let mut out = self.of_function(g, types, scope);
                let named = std::mem::take(&mut out.names);
                out.needs
                    .extend(named.into_iter().map(|(n, scope)| match n {
                        Node::Function(g, types) => (Node::Run(g, types), scope),
                        n => (n, scope),
                    }));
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
            Head::Any(_) => {
                let (body, bounds) = parts.split_last().expect("a trait value type has a body");
                out.names.extend(bounds.iter().map(|&t| node(self, t)));
                out.needs.push(node(self, *body));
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

    /// What a function at its types leads to. It needs its signature.
    fn of_function(&mut self, g: FnId, types: List, scope: Scope) -> Out {
        let written = self.written(g);
        let f = &mut self.follow;
        let at = f.kept.types.parts(types).clone();
        let mut out = Out::default();
        for &t in &written.signature {
            let t = f.close(t, &at, scope);
            out.needs.push((f.node(t), scope));
        }
        let body = f.body_of(g);
        let (env, scope) = f.environment(&body, types, scope);
        for &t in &written.body {
            let t = f.close(t, &env, scope);
            out.names.push((f.node(t), scope));
        }
        // what another function has passed already counts for this one too
        f.kept.ended = FxSet::default();
        f.kept.tables = FxSet::default();
        f.ask_all(&body, &env, scope);
        f.passed = None;
        let asked = std::mem::take(&mut f.asked);
        out.names.extend(
            asked
                .into_iter()
                .map(|(g, types, scope, _)| (Node::Function(g, types), scope)),
        );
        self.hidden(&body, &env, scope, &mut out.names);
        out
    }

    /// The associated types that a body hides in a trait value, or gives to a
    /// method that it calls through a trait, also through what each of them
    /// and the supertraits have to meet: code that opens the value may ask
    /// for the size of any of these.
    fn hidden(&mut self, body: &Body, env: &[Id], scope: Scope, out: &mut Vec<(Node, Scope)>) {
        let f = &mut self.follow;
        let mut todo: Vec<(Id, Bound)> = vec![];
        for need in &body.needs {
            match *need {
                Need::TraitValue { ty, types } => {
                    let ty = f.close(ty, env, scope);
                    let types = f.close_list(types, env, scope);
                    let types = f.kept.types.parts(types).clone();
                    let bounds = f.bounds_of(ty, &types);
                    for (&t, (bounds, _)) in types.iter().zip(bounds) {
                        todo.extend(bounds.into_iter().map(|b| (t, b)));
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
                    todo.push((recv, bound));
                    let Some(d) = f.declared_trait(r#trait) else {
                        continue;
                    };
                    let Some(m) = d.members.iter().find(|m| m.name == name) else {
                        continue;
                    };
                    let all: Vec<Id> = args.iter().chain(types.iter()).copied().collect();
                    for (p, &t) in m.params.iter().zip(types.iter()) {
                        for b in p.bounds.iter() {
                            todo.push((t, f.close_bound(b, &all, scope)));
                        }
                    }
                }
                Need::Function(..) | Need::Bytes(..) | Need::End(_) => {}
            }
        }
        let mut seen: FxSet<(u32, List)> = FxSet::default();
        while let Some((t, b)) = todo.pop() {
            let args: Vec<Id> = std::iter::once(t)
                .chain(f.kept.types.parts(b.args).iter().copied())
                .collect();
            let list = f.kept.types.list(&args);
            // an implementation that needs itself at ever larger types is
            // refused with its declaration
            if f.too_deep(list) {
                continue;
            }
            let Some((imp, at)) = f.implementation(b.r#trait, list, scope) else {
                continue;
            };
            if !seen.insert((imp, at)) {
                continue;
            }
            let imp = f.implementation_at(imp);
            let at = f.kept.types.parts(at).clone();
            for (p, &t) in imp.params.iter().zip(at.iter()) {
                for b in p.bounds.iter() {
                    todo.push((t, f.close_bound(b, &at, scope)));
                }
            }
            let Some(d) = f.declared_trait(b.r#trait) else {
                continue;
            };
            for s in &d.brings[1..] {
                todo.push((t, f.close_bound(s, &args, scope)));
            }
            for &(name, assoc) in &imp.assocs {
                let assoc = f.close(assoc, &at, scope);
                out.push((f.node(assoc), scope));
                for (_, b) in d.assoc_bounds.iter().filter(|b| b.0 == name) {
                    todo.push((assoc, f.close_bound(b, &args, scope)));
                }
            }
        }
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
