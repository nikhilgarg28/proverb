//! Local type syntax shared by product derivation and aggregate calls.
//! All generated declarations still pass ordinary resolution and checking.
use crate::partial_aggregate::local_records;
use proverb_syntax::{Kind as K, Node};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

// Resolve local aliases only to choose an expansion. The types stage
// independently checks the actual identities and arguments of both sides.
struct Alias<'a> {
    params: Vec<&'a str>,
    body: Node<'a>,
}

pub(super) struct Names<'a> {
    pub(super) records: BTreeSet<&'a str>,
    aliases: BTreeMap<&'a str, Alias<'a>>,
}

// Substitute lazily. A nested alias binds its own parameters, while each
// argument still refers to the environment at the use, even with shadowing.
// A repeated parameter shares its argument rather than copying a type tree.
#[derive(Clone)]
pub(super) struct Written<'a> {
    pub(super) node: Node<'a>,
    bindings: Option<Rc<BTreeMap<&'a str, Self>>>,
}

impl<'a> Written<'a> {
    pub(super) fn new(node: Node<'a>) -> Self {
        Self {
            node,
            bindings: None,
        }
    }

    pub(super) fn child(&self, node: Node<'a>) -> Self {
        Self {
            node,
            bindings: self.bindings.clone(),
        }
    }

    // Reproduce a named type in the generated declaration, substituting
    // only whole type parameters. Preserve path segments, whitespace and
    // the arguments' original scopes. Bound the work even when repeated
    // parameters in a chain of aliases would expand exponentially.
    pub(super) fn spelling(&self, text: &str, budget: &mut usize) -> Option<String> {
        let mut out = String::new();
        self.write(text, budget, 0, &mut out)?;
        Some(out)
    }

    fn write(&self, text: &str, budget: &mut usize, depth: u32, out: &mut String) -> Option<()> {
        *budget = budget.checked_sub(1)?;
        if depth > 64 {
            return None;
        }
        let node = self.node;
        if let Some(bindings) = &self.bindings {
            if node.kind() == K::PathType
                && let Some(value) = bindings.get(node.text(text))
            {
                return value.write(text, budget, depth + 1, out);
            }
            let mut start = node.span().start as usize;
            for child in node.children().filter(|n| !n.is_token()) {
                out.push_str(&text[start..child.span().start as usize]);
                self.child(child).write(text, budget, depth + 1, out)?;
                start = child.span().end as usize;
            }
            out.push_str(&text[start..node.span().end as usize]);
        } else {
            out.push_str(node.text(text));
        }
        (out.len() <= 65536).then_some(())
    }

    pub(super) fn same_spelling(&self, other: &Self, text: &str) -> bool {
        if self.node.text(text) != other.node.text(text) {
            return false;
        }
        // The two occurrences of [T; 2] in Raw<Slot<U>> and Raw<U>
        // have the same syntax but distinct bindings. Compare their
        // elements after substitution instead.
        (self.bindings.is_none() && other.bindings.is_none())
            || (self.node.kind() == K::PathType
                && self
                    .node
                    .children()
                    .all(|s| s.child(K::GenericArgs).is_none()))
    }
}

impl<'a> Names<'a> {
    pub(super) fn read(root: Node<'a>, text: &'a str) -> Self {
        let aliases = root
            .children()
            .filter(|n| n.kind() == K::TypeItem)
            .filter_map(|n| {
                let name = n.child(K::Ident)?.text(text);
                let body = n
                    .children()
                    .find(|c| matches!(c.kind(), K::ArrayType | K::TupleType | K::PathType))?;
                let mut params = vec![];
                if let Some(g) = n.child(K::Generics) {
                    for param in g.children().filter(|n| !n.is_token()) {
                        if param.kind() != K::GenericParam {
                            return None;
                        }
                        params.push(param.child(K::Ident)?.text(text));
                    }
                }
                Some((name, Alias { params, body }))
            })
            .collect();
        Self {
            records: local_records(root, text),
            aliases,
        }
    }

    pub(super) fn expand(
        &self,
        mut t: Written<'a>,
        text: &'a str,
        budget: &mut usize,
        generics: Option<Node<'a>>,
    ) -> Option<Written<'a>> {
        for _ in 0..=32 {
            let node = t.node;
            if node.kind() != K::PathType {
                return Some(t);
            }
            if let Some(arg) = t.bindings.as_ref().and_then(|b| b.get(node.text(text))) {
                t = arg.clone();
                continue;
            }
            let seg = node.child(K::PathSeg)?;
            if seg.span() != node.span() {
                return Some(t);
            }
            let name = seg.child(K::Ident)?.text(text);
            if t.bindings.is_none() && shadows(generics, name, text) {
                return Some(t);
            }
            let Some(alias) = self.aliases.get(name) else {
                return Some(t);
            };
            *budget = budget.checked_sub(1 + alias.params.len())?;
            let mut args = seg
                .child(K::GenericArgs)
                .into_iter()
                .flat_map(|args| args.children())
                .filter(|arg| !arg.is_token());
            let mut bindings = BTreeMap::new();
            for &param in &alias.params {
                bindings.insert(param, t.child(args.next()?));
            }
            if args.next().is_some() {
                return None;
            }
            t = Written {
                node: alias.body,
                bindings: (!bindings.is_empty()).then(|| Rc::new(bindings)),
            };
        }
        None
    }
}

pub(super) fn shadows(generics: Option<Node<'_>>, name: &str, text: &str) -> bool {
    generics.is_some_and(|g| {
        g.children()
            .any(|p| p.child(K::Ident).is_some_and(|id| id.text(text) == name))
    })
}
