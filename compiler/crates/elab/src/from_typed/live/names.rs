//! What a session's declarations say of each other by name, to find what an
//! edit of one of them reaches. Everything that one declaration knows of
//! another it finds under a name in its own tree, or under a name that the
//! declaration of such a name leads to.
use super::*;
use std::collections::HashSet;

type Key = [u8; 32];

/// Which declarations have and which mention each name. An entry can be out
/// of date, so that a reader looks into the tree; none is missing.
pub(super) struct Names {
    declared: FxMap<String, Vec<Key>>,
    mentions: FxMap<String, Vec<Key>>,
    /// how many declarations open the body of each logic fn
    opened: FxMap<String, u32>,
    /// how many mentions this was built with, and how many came since
    built: usize,
    added: usize,
}

/// The declarations of a revision by key: those that it changed, then those
/// that it kept.
pub(super) struct Trees<'a> {
    items: &'a FxMap<Key, Box<Entry>>,
    changed: &'a FxMap<Key, &'a proverb_types::Replacement>,
    gone: &'a HashSet<Key>,
}

impl<'a> Trees<'a> {
    pub fn new(
        items: &'a FxMap<Key, Box<Entry>>,
        changed: &'a FxMap<Key, &'a proverb_types::Replacement>,
        gone: &'a HashSet<Key>,
    ) -> Self {
        Trees {
            items,
            changed,
            gone,
        }
    }

    pub fn get(&self, key: &Key) -> Option<Tree<'a>> {
        if let Some(change) = self.changed.get(key) {
            return Some(Tree::new(&change.tree, change.end));
        }
        if self.gone.contains(key) {
            return None;
        }
        self.before(key)
    }

    /// The declaration in the revision before.
    pub fn before(&self, key: &Key) -> Option<Tree<'a>> {
        let entry = self.items.get(key)?;
        Some(Tree::new(&entry.input, entry.header.end))
    }

    /// Whether the declaration read this when it was elaborated last.
    fn read(&self, key: &Key, what: &Read) -> bool {
        (self.items.get(key)).is_none_or(|entry| entry.dependencies.contains(what))
    }
}

/// A declaration, and what of it is its header.
#[derive(Clone, Copy)]
pub(super) struct Tree<'a> {
    pub decl: &'a Arc<t::TypedDecl>,
    /// How many of its paths its header names. What follows is named by a
    /// body that no other declaration can look into.
    head: usize,
}

impl<'a> Tree<'a> {
    fn new(decl: &'a Arc<t::TypedDecl>, end: Option<SignatureEnd>) -> Self {
        let head = match (&decl.kind, end) {
            (t::DeclKind::Fn(f), Some(end)) if f.body.is_some() && !f.attrs.erased => end.paths,
            _ => decl.paths.len(),
        };
        Tree { decl, head }
    }

    pub fn path(&self) -> &'a str {
        self.decl.path_of(self.decl.path)
    }

    /// Its position in the source.
    pub fn site(&self) -> (u32, u32) {
        (self.decl.file, self.decl.node.0)
    }

    /// Where the tree names it: in its header or only in a body.
    fn mentions(&self, name: &str) -> Option<Part> {
        let at = self.decl.paths.iter().position(|path| path == name)?;
        Some(if at < self.head {
            Part::Header
        } else {
            Part::Body
        })
    }

    /// The names under which others find what this declaration says: its own
    /// and those of what it declares itself to be about. What meets a bound
    /// of a type that a snapshot's type names is found by the receiver
    /// ([`Env::field_witnesses`]). The contracts of an implementation can
    /// open the logic members of those that meet its supertraits.
    fn says(&self, env: &Env) -> impl Iterator<Item = &'a str> {
        let d = &**self.decl;
        let path = |&id: &t::PathId| d.path_of(id);
        let (members, other) = match &d.kind {
            t::DeclKind::Trait(tr) => (&tr.members[..], None),
            t::DeclKind::Impl(i) => {
                let about = (i.r#trait.as_ref()).is_some_and(|tr| {
                    let tr = path(&tr.r#trait);
                    tr == MODEL || i.type_params.is_empty() && env.interfaces.contains_key(tr)
                });
                let target = match d.ty(i.self_ty) {
                    t::Ty::Adt { path, .. } if about => Some(path),
                    _ => None,
                };
                (&i.members[..], target)
            }
            t::DeclKind::Struct(s) => (&[][..], s.drop.as_ref()),
            t::DeclKind::Enum(e) => (&[][..], e.drop.as_ref()),
            _ => (&[][..], None),
        };
        let supers = match &d.kind {
            t::DeclKind::Impl(i) => &i.super_impls[..],
            _ => &[],
        };
        let supers = supers.iter().filter_map(move |(_, met)| match met {
            t::ImplRef::Impl { path, .. } => Some(d.path_of(*path)),
            _ => None,
        });
        std::iter::once(self.path())
            .chain(supers)
            .chain(members.iter().map(move |(_, member)| path(member)))
            .chain(other.map(path))
    }

    /// Whether the bodies that name it know of it only what a view says under its name.
    fn callable(&self) -> bool {
        matches!(
            self.decl.kind,
            t::DeclKind::Fn(_) | t::DeclKind::Static { .. }
        )
    }
}

enum Part {
    Header,
    Body,
}

/// What an edit reaches through headers.
#[derive(Default)]
pub(super) struct Reach {
    /// the names that can say something else now
    pub names: Vec<String>,
    /// The declarations that say it, which are to be read again. None of
    /// the others can tell a view anything new.
    pub again: Vec<Key>,
    /// the logic fns whose bodies are open to all now
    opened: HashSet<String>,
}

impl Reach {
    pub fn opens(&self, name: &str) -> bool {
        self.opened.contains(name)
    }
}

impl Names {
    pub fn of(items: &FxMap<Key, Box<Entry>>) -> Self {
        let mut names = Names {
            declared: FxMap::default(),
            mentions: FxMap::default(),
            opened: FxMap::default(),
            built: 0,
            added: 0,
        };
        for (&key, entry) in items {
            let d = &*entry.input;
            names.declare(key, d);
            names.open(d, 1);
        }
        for (&key, entry) in items {
            names.mention(key, &entry.input, None);
        }
        names.built = std::mem::take(&mut names.added);
        names
    }

    /// Whether more entries came than there were, most of them for those
    /// that went.
    pub fn outgrown(&self) -> bool {
        self.added > self.built.max(1024)
    }

    /// Learn the declarations that a revision changes, before it is known
    /// whether it stands.
    pub fn learn<'a>(
        &mut self,
        items: &FxMap<Key, Box<Entry>>,
        changed: impl Iterator<Item = &'a proverb_types::Replacement> + Clone,
    ) {
        for change in changed.clone() {
            self.declare(change.key, &change.tree);
        }
        for change in changed {
            let old = items.get(&change.key).map(|entry| &*entry.input);
            self.mention(change.key, &change.tree, old);
        }
    }

    /// Count which bodies the declarations of a revision that stands open.
    pub fn commit(&mut self, old: Option<&t::TypedDecl>, new: Option<&t::TypedDecl>) {
        old.into_iter().for_each(|d| self.open(d, -1));
        new.into_iter().for_each(|d| self.open(d, 1));
    }

    fn open(&mut self, d: &t::TypedDecl, by: i64) {
        for &body in &d.opened_bodies {
            let count = self.opened.entry(d.path_of(body).to_owned()).or_default();
            *count = u32::try_from(i64::from(*count) + by).expect("openings counted before");
        }
    }

    fn declare(&mut self, key: Key, d: &t::TypedDecl) {
        let path = d.path_of(d.path);
        match self.declared.get_mut(path) {
            Some(keys) if keys.contains(&key) => {}
            Some(keys) => keys.push(key),
            None => {
                self.declared.insert(path.to_owned(), vec![key]);
            }
        }
    }

    fn mention(&mut self, key: Key, d: &t::TypedDecl, known: Option<&t::TypedDecl>) {
        for path in &d.paths {
            // Only what the program declares can be another one.
            if !self.declared.contains_key(path) || known.is_some_and(|k| k.paths.contains(path)) {
                continue;
            }
            self.added += 1;
            match self.mentions.get_mut(path) {
                Some(keys) => keys.push(key),
                None => {
                    self.mentions.insert(path.clone(), vec![key]);
                }
            }
        }
    }

    /// What reads again when the declarations `before` are gone or other
    /// ones, `now`.
    pub fn reach<'a>(
        &self,
        env: &Env,
        trees: &Trees<'a>,
        before: &[Tree<'_>],
        now: &[(Key, Tree<'a>)],
    ) -> Reach {
        let mut reach = Reach::default();
        let mut seen: HashSet<String> = HashSet::new();
        let mut again: HashSet<Key> = HashSet::new();
        let mut say = |names: &mut Vec<String>, name: &str| {
            // A library's declaration says what it said.
            if self.declared.contains_key(name) && seen.insert(name.to_owned()) {
                names.push(name.to_owned());
            }
        };
        for tree in before {
            tree.says(env).for_each(|name| say(&mut reach.names, name));
        }
        for (key, tree) in now {
            again.insert(*key);
            reach.again.push(*key);
            tree.says(env).for_each(|name| say(&mut reach.names, name));
        }
        // A logic fn that some declaration opens, or none any more, says
        // more or less.
        let mut openings: FxMap<&str, i64> = FxMap::default();
        for (decl, by) in (before.iter().map(|tree| (tree.decl, -1)))
            .chain(now.iter().map(|(_, tree)| (tree.decl, 1)))
        {
            for &body in &decl.opened_bodies {
                *openings.entry(decl.path_of(body)).or_default() += by;
            }
        }
        let count = |name: &str| i64::from(self.opened.get(name).copied().unwrap_or_default());
        for (&name, by) in &openings {
            if (count(name) > 0) != (count(name) + by > 0) {
                say(&mut reach.names, name);
            }
        }

        let mut next = 0;
        while let Some(name) = reach.names.get(next).cloned() {
            next += 1;
            let keys = [&self.declared, &self.mentions].map(|by| by.get(&name).into_iter());
            for key in keys.into_iter().flatten().flatten() {
                if again.contains(key) {
                    continue;
                }
                let Some(tree) = trees.get(key) else {
                    continue;
                };
                if tree.path() == name || matches!(tree.mentions(&name), Some(Part::Header)) {
                    again.insert(*key);
                    reach.again.push(*key);
                    tree.says(env).for_each(|name| say(&mut reach.names, name));
                }
            }
        }
        let opened = reach.names.iter().filter(|name| {
            let by = openings.get(name.as_str()).copied().unwrap_or_default();
            count(name) + by > 0
        });
        reach.opened = opened.cloned().collect();
        reach
    }

    /// The declarations whose bodies alone name what says something else
    /// now. `same` tells of a function whether the view still says the same
    /// of it, which is all that its callers know.
    pub fn bodies<'a>(
        &self,
        trees: &Trees<'a>,
        reach: &Reach,
        same: impl Fn(usize) -> bool,
    ) -> Vec<Key> {
        let again: HashSet<&Key> = reach.again.iter().collect();
        let mut found = HashSet::new();
        for (i, name) in reach.names.iter().enumerate() {
            let keys = self.declared.get(name).into_iter().flatten();
            let tellers: Vec<_> = keys
                .flat_map(|key| [trees.get(key), trees.before(key)])
                .flatten()
                .filter(|tree| tree.path() == name)
                .collect();
            if tellers.iter().all(Tree::callable) && same(i) {
                continue;
            }
            // Most bodies that name a static only load or store it, and say
            // nothing of its value.
            let is_static = |tree: &Tree<'_>| matches!(tree.decl.kind, t::DeclKind::Static { .. });
            let value = (tellers.iter().all(is_static)).then(|| Read::Static(name.clone()));
            let reads = |key: &Key| value.as_ref().is_none_or(|value| trees.read(key, value));
            for key in self.mentions.get(name).into_iter().flatten() {
                if !again.contains(key)
                    && reads(key)
                    && trees
                        .get(key)
                        .is_some_and(|tree| tree.mentions(name).is_some())
                {
                    found.insert(*key);
                }
            }
        }
        found.into_iter().collect()
    }
}
