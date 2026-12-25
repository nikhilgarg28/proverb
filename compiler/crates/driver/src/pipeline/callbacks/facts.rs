//! The facts in a closure's list (`fn.capture.fact`).
use super::{Input, K, Node, Tokens, capture_name, quote};
use proverb_resolve::{Def, FileId, LocalKind, Resolved, captures};
use proverb_syntax::Tree;
use proverb_types::{Body, Kind, View};

/// A fact that a closure lists.
pub(super) struct Fact<'a> {
    tree: &'a Tree,
    /// the entry's name or type
    pub token: u32,
    /// the local that proves it, for an entry by name
    proof: Option<Node<'a>>,
    /// its written type, `@(P)`
    proposition: Node<'a>,
    /// the locals that `P` mentions, each with where
    pub mentions: Vec<(u32, u32)>,
}

impl Fact<'_> {
    pub fn mentions(&self, declaration: u32) -> bool {
        self.mentions.iter().any(|&(_, local)| local == declaration)
    }

    /// The name that the fact has in the generated items called `prefix`.
    pub fn name(&self, closure: Node<'_>, src: &Input<'_>, prefix: &str) -> Tokens {
        match self.proof {
            Some(name) => capture_name(name, src, prefix),
            None => {
                let name = format!("_{prefix}Held{}", self.token - closure.index());
                Tokens::invented(name, self.proposition, src)
            }
        }
    }

    /// The proof where the closure is written: what the entry names, or a
    /// hole.
    pub fn value(&self, src: &Input<'_>) -> Tokens {
        match self.proof {
            Some(name) => Tokens::capture(name, src),
            None => quote!("_"),
        }
    }

    /// Its type, with each local that it mentions as `spell` has it.
    pub fn ty(&self, src: &Input<'_>, spell: impl Fn(Node<'_>, u32) -> Option<Tokens>) -> Tokens {
        Tokens::capture_with(self.proposition, src, |at| {
            let &(_, local) = self.mentions.iter().find(|(use_, _)| *use_ == at)?;
            spell(self.tree.node(at), local)
        })
    }
}

/// The entry `entry` as a fact, where it is one. `Err` where its
/// proposition is not written: `h` in `let h = lemma();`.
pub(super) fn of<'a>(
    resolved: &'a Resolved,
    file: FileId,
    types: View<'_>,
    body: &Body,
    entry: captures::Capture,
) -> Option<Result<Fact<'a>, u32>> {
    let tree = &resolved.world.file(file).parsed.tree;
    let ty = match entry.declaration {
        Some(local) => body.locals.get(&local)?.ty,
        None => *body.exprs.get(&entry.token)?,
    };
    if types.kind(ty) != Kind::Proof {
        return None;
    }
    let token = entry.token;
    let written = match entry.declaration {
        None => Some(tree.node(token).unparenthesized_type()),
        Some(local) => std::iter::successors(tree.node(local).parent(), |n| n.parent())
            .take_while(|n| n.kind() != K::Block)
            .find_map(Node::proof_annotation),
    };
    let Some(proposition) = written.filter(|n| n.kind() == K::ProofType) else {
        return Some(Err(token));
    };
    let inside = proposition.index()..proposition.end_index();
    let uses = &resolved.files[file.0 as usize].uses;
    let mentions = (uses.within(inside.clone()).iter())
        .filter_map(|u| match u.def {
            Def::Local(l) if l.kind != LocalKind::Generic && !inside.contains(&l.decl) => {
                Some((u.at, l.decl))
            }
            _ => None,
        })
        .collect();
    Some(Ok(Fact {
        tree,
        token,
        proof: entry.declaration.map(|_| tree.node(token)),
        proposition,
        mentions,
    }))
}

/// The facts among `entries`.
pub(super) fn all<'a>(
    resolved: &'a Resolved,
    file: FileId,
    types: View<'_>,
    body: &Body,
    entries: &[captures::Capture],
) -> Result<Vec<Fact<'a>>, u32> {
    let facts = entries.iter();
    let facts = facts.filter_map(|&entry| of(resolved, file, types, body, entry));
    facts.collect()
}

/// Whether some of `facts` is about a place that the closure borrows. The
/// facts then travel with the places that they are about, not in the
/// closure's record (`values.place.tuple.proofs`).
pub(super) fn about_loans(facts: &[Fact<'_>], entries: &[captures::Capture]) -> bool {
    let loans = entries.iter();
    let mut loans = loans.filter(|e| e.mode == captures::Mode::Shared);
    loans.any(|e| (e.declaration).is_some_and(|local| facts.iter().any(|f| f.mentions(local))))
}
