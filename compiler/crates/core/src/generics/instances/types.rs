//! Types with shared parts. Equal types have equal ids, so a type that
//! doubles its size with each step takes no more room than one that does not,
//! and how deep a type nests is known without reading it again.
use crate::intern::{FxMap, FxSet};
use std::sync::Arc;

pub(super) type Id = u32;
pub(super) type Sym = u32;
/// Types in order, as the arguments of a type or a function.
pub(super) type List = u32;

pub(super) const NONE: List = 0;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Head {
    Named(Sym),
    Tuple,
    /// The parts are the type of the elements, then the length.
    Array,
    /// A const argument that is a number.
    Const(u64),
    Slice,
    Ptr,
    Static,
    /// The parts are the parameters, then the result.
    Fn(Sym),
    /// The parts are the arguments of the binders' bounds, then the body.
    Any(Sym),
    /// A type of the logic, with the types that it names as parts.
    Logical,
    /// Any other type without parts.
    Leaf(Sym),
    /// A type parameter of the declaration that the type is written in.
    Param(u32),
    /// The binder `.1` of the trait value type `.0` levels out.
    Binder(u32, u32),
    /// An unknown type, and whether a trait value hides it.
    Unknown(Sym, bool),
    /// An associated type, of the first part.
    Assoc(Sym, Sym),
    /// A constant at its arguments, as a const argument, where no value is
    /// known for it.
    Constant(Sym),
    /// Every associated type that has no definition, outside the instance
    /// that found it, and whether it is one of a type that a trait value
    /// hides.
    Undefined(bool),
}

/// What a type mentions.
pub(super) mod has {
    pub const PARAM: u8 = 1;
    /// An associated type or a constant, which may have a definition.
    pub const ASSOC: u8 = 2;
    pub const BINDER: u8 = 4;
    pub const UNKNOWN: u8 = 8;
}

#[derive(Debug, Clone, Copy)]
pub(super) struct Node {
    pub head: Head,
    pub parts: List,
    pub depth: u32,
    pub has: u8,
}

pub(super) struct Types {
    names: Vec<Arc<str>>,
    syms: FxMap<Arc<str>, Sym>,
    lists: Vec<Arc<[Id]>>,
    list_ids: FxMap<Arc<[Id]>, List>,
    nodes: Vec<Node>,
    ids: FxMap<(Head, List), Id>,
}

impl Default for Types {
    fn default() -> Self {
        let none: Arc<[Id]> = Arc::new([]);
        Types {
            names: vec![],
            syms: FxMap::default(),
            lists: vec![none.clone()],
            list_ids: [(none, NONE)].into_iter().collect(),
            nodes: vec![],
            ids: FxMap::default(),
        }
    }
}

impl Types {
    pub fn sym(&mut self, name: &str) -> Sym {
        if let Some(&s) = self.syms.get(name) {
            return s;
        }
        let s = self.names.len() as Sym;
        let name: Arc<str> = name.into();
        self.names.push(name.clone());
        self.syms.insert(name, s);
        s
    }
    pub fn name(&self, s: Sym) -> &str {
        &self.names[s as usize]
    }

    /// Whether anything has been called by this name.
    pub fn known(&self, name: &str) -> bool {
        self.syms.contains_key(name)
    }

    /// The names called from now on get numbers from this one on.
    pub fn sym_count(&self) -> usize {
        self.names.len()
    }

    /// Every type, its parts before it.
    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    pub fn list(&mut self, ts: &[Id]) -> List {
        if let Some(&l) = self.list_ids.get(ts) {
            return l;
        }
        let l = self.lists.len() as List;
        let ts: Arc<[Id]> = ts.into();
        self.lists.push(ts.clone());
        self.list_ids.insert(ts, l);
        l
    }

    pub fn parts(&self, l: List) -> &Arc<[Id]> {
        &self.lists[l as usize]
    }

    pub fn node(&self, t: Id) -> Node {
        self.nodes[t as usize]
    }

    pub fn has(&self, t: Id, what: u8) -> bool {
        self.nodes[t as usize].has & what != 0
    }

    pub fn list_has(&self, l: List, what: u8) -> bool {
        self.lists[l as usize].iter().any(|&t| self.has(t, what))
    }

    pub fn leaf(&mut self, head: Head) -> Id {
        self.make(head, NONE)
    }

    pub fn of(&mut self, head: Head, parts: &[Id]) -> Id {
        let parts = self.list(parts);
        self.make(head, parts)
    }

    pub fn make(&mut self, head: Head, parts: List) -> Id {
        if let Some(&t) = self.ids.get(&(head, parts)) {
            return t;
        }
        let (mut depth, mut has) = match head {
            Head::Param(_) => (0, has::PARAM),
            Head::Binder(..) => (0, has::BINDER),
            Head::Unknown(..) => (0, has::UNKNOWN),
            Head::Assoc(..) | Head::Constant(_) => (0, has::ASSOC),
            _ => (0, 0),
        };
        for &part in self.lists[parts as usize].iter() {
            let part = &self.nodes[part as usize];
            // an associated type without a definition has no parts, and a
            // type of the logic is not at run time
            if !matches!(head, Head::Assoc(..) | Head::Logical) {
                depth = depth.max(part.depth);
            }
            has |= part.has;
        }
        let t = self.nodes.len() as Id;
        self.nodes.push(Node {
            head,
            parts,
            depth: depth.saturating_add(1),
            has,
        });
        self.ids.insert((head, parts), t);
        t
    }

    /// Whether the type `t` is one of the types `formal` stands for, with what
    /// its type parameters are then. An associated type
    /// matches anything.
    pub fn matches(&self, formal: Id, t: Id, env: &mut [Option<Id>]) -> bool {
        let f = self.node(formal);
        match f.head {
            Head::Param(i) => match env.get_mut(i as usize) {
                Some(Some(known)) => return *known == t,
                Some(slot) => {
                    *slot = Some(t);
                    return true;
                }
                None => return false,
            },
            Head::Assoc(..) => return true,
            _ => {}
        }
        if formal == t {
            return true;
        }
        let n = self.node(t);
        let (fs, ts) = (self.parts(f.parts), self.parts(n.parts));
        f.head == n.head
            && fs.len() == ts.len()
            && fs
                .iter()
                .zip(ts.iter())
                .all(|(&f, &t)| self.matches(f, t, env))
    }

    /// Whether the type is one that a trait value hides, or an associated
    /// type of one.
    pub fn hidden(&self, t: Id) -> bool {
        let n = self.node(t);
        match n.head {
            Head::Unknown(_, hidden) | Head::Undefined(hidden) => hidden,
            Head::Binder(..) => true,
            Head::Assoc(..) => self.parts(n.parts).first().is_some_and(|&t| self.hidden(t)),
            _ => false,
        }
    }

    /// The type with `by` in place of the binders of the trait value type
    /// `level` levels out.
    pub fn unbind(&mut self, t: Id, level: u32, by: &[Id]) -> Id {
        let n = self.node(t);
        if n.has & has::BINDER == 0 {
            return t;
        }
        if let Head::Binder(out, i) = n.head {
            return match by.get(i as usize) {
                Some(&t) if out == level => t,
                _ => t,
            };
        }
        let level = level + u32::from(matches!(n.head, Head::Any(_)));
        let parts = self.parts(n.parts).clone();
        let parts: Vec<Id> = parts.iter().map(|&t| self.unbind(t, level, by)).collect();
        self.of(n.head, &parts)
    }

    /// Adds the unknown types that the types mention.
    pub fn mentions(&self, ts: List, out: &mut Vec<Id>) {
        let mut seen: FxSet<Id> = FxSet::default();
        let mut todo = vec![ts];
        while let Some(ts) = todo.pop() {
            for &t in self.parts(ts).iter() {
                let n = self.node(t);
                if n.has & has::UNKNOWN != 0 && seen.insert(t) {
                    match n.head {
                        Head::Unknown(..) => out.push(t),
                        _ => todo.push(n.parts),
                    }
                }
            }
        }
    }

    /// A type for a message: names without their modules, and `..` for what
    /// is more than `levels` deep.
    pub fn show(&self, t: Id, levels: u32) -> String {
        let mut out = String::new();
        self.write(t, levels, &mut out);
        out
    }

    fn write(&self, t: Id, levels: u32, out: &mut String) {
        let n = self.node(t);
        let parts = self.parts(n.parts);
        let last = |s: Sym| {
            let name = self.name(s);
            name.rsplit("::").next().unwrap_or(name).to_string()
        };
        if levels == 0 && !parts.is_empty() {
            return out.push_str("..");
        }
        let list = |ts: &[Id], out: &mut String| {
            for (i, &t) in ts.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                self.write(t, levels - 1, out);
            }
        };
        match n.head {
            Head::Named(s) | Head::Constant(s) => {
                out.push_str(&last(s));
                if !parts.is_empty() {
                    out.push('<');
                    list(parts, out);
                    out.push('>');
                }
            }
            Head::Tuple => {
                out.push('(');
                list(parts, out);
                out.push_str(if parts.len() == 1 { ",)" } else { ")" });
            }
            Head::Array => {
                out.push('[');
                self.write(parts[0], levels - 1, out);
                out.push_str("; ");
                self.write(parts[1], levels - 1, out);
                out.push(']');
            }
            Head::Const(n) => out.push_str(&n.to_string()),
            Head::Slice => {
                out.push('[');
                list(parts, out);
                out.push(']');
            }
            Head::Ptr => {
                out.push_str("Ptr<");
                list(parts, out);
                out.push('>');
            }
            Head::Static => {
                out.push_str("Static<");
                list(parts, out);
                out.push('>');
            }
            Head::Fn(_) => {
                let (ret, params) = parts.split_last().expect("a function type has a result");
                out.push_str("fn(");
                list(params, out);
                out.push_str(") -> ");
                self.write(*ret, levels - 1, out);
            }
            Head::Any(_) => {
                out.push_str("Any<");
                self.write(*parts.last().expect("a body"), levels - 1, out);
                out.push('>');
            }
            Head::Logical => out.push_str("logical"),
            Head::Leaf(s) => out.push_str(&last(s)),
            // `f'T` stands for the parameter `T` of `f`
            Head::Unknown(s, _) => {
                let name = self.name(s);
                out.push_str(name.rsplit('\'').next().unwrap_or(name));
            }
            Head::Param(_) | Head::Binder(..) | Head::Undefined(_) => out.push('_'),
            Head::Assoc(_, s) => out.push_str(&last(s)),
        }
    }
}
