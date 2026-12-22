//! One layer of visibility for signature openings (logic.unfold.privacy).
//! An opening can precede the definition it opens. Workers record only
//! the edges we need, without keeping the expression types alive.
use crate::{FileTypes, FnId, Sigs, codes, ty::FastMap};
use proverb_resolve::{ItemId, Resolved};
use proverb_syntax::Diagnostic;

#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum Use {
    Opening(u32, FnId),
    Field(ItemId, usize),
    Helper(FnId),
}

impl Use {
    pub(crate) fn relocate(
        &self,
        item: impl Fn(ItemId) -> Option<ItemId>,
        function: impl Fn(FnId) -> Option<FnId>,
        node: impl Fn(u32) -> Option<u32>,
    ) -> Option<Self> {
        Some(match *self {
            Self::Opening(n, f) => Self::Opening(node(n)?, function(f)?),
            Self::Field(a, i) => Self::Field(item(a)?, i),
            Self::Helper(f) => Self::Helper(function(f)?),
        })
    }
}

#[derive(Default)]
pub(crate) struct Index {
    openings: Vec<(FnId, u32, FnId)>,
    definitions: FastMap<FnId, Vec<Use>>,
}

impl Index {
    pub fn record(&mut self, id: FnId, mut uses: Vec<Use>) {
        uses.retain(|u| {
            if let Use::Opening(n, target) = *u {
                self.openings.push((id, n, target));
                false
            } else {
                true
            }
        });
        if !uses.is_empty() {
            self.definitions.insert(id, uses);
        }
    }

    pub fn check(self, resolved: &Resolved, sigs: &Sigs, files: &mut [FileTypes]) {
        let world = &resolved.world;
        for (caller, node, target) in self.openings {
            let Some(uses) = self.definitions.get(&target) else {
                continue;
            };
            let signature = &sigs.fns[caller.0 as usize];
            // A public trait's implementation on a private type can be
            // named only where the type itself can be named.
            let receiver = signature.owner.and_then(|owner| {
                let imp = &sigs.impls[owner.0 as usize];
                match sigs.interner.global_kind(imp.self_ty) {
                    crate::Kind::Adt(id, _) => Some(world.item(id)),
                    _ => None,
                }
            });
            for u in uses {
                let (kind, name, vis, file) = match *u {
                    Use::Field(id, i) => {
                        let adt = &sigs.adts[&id];
                        let field = &adt.fields[i];
                        ("field", &field.name, field.vis, adt.file)
                    }
                    Use::Helper(id) => {
                        let helper = &sigs.fns[id.0 as usize];
                        ("helper", &helper.name, helper.vis, helper.visibility_file)
                    }
                    Use::Opening(..) => unreachable!(),
                };
                let covers = |scope, declared| {
                    world.visibility_scope_covers(vis, world.file(file).module, scope, declared)
                };
                if covers(signature.vis, signature.visibility_file)
                    || receiver.is_some_and(|item| covers(item.vis, item.file))
                {
                    continue;
                }
                let span = world.file(signature.file).parsed.tree.node(node).span();
                let opened = &sigs.fns[target.0 as usize].name;
                let message = format!(
                    "opening `{opened}` in this signature exposes the private {kind} `{name}`"
                );
                let label = format!("some callers of `{}` cannot name `{name}`", signature.name);
                let diagnostic = Diagnostic::new(codes::UNFOLD_ACCESS, message, span, label).help(
                    "state the fact using visible names and open the definition inside the proof",
                );
                files[signature.file.0 as usize].diags.push(diagnostic);
                break;
            }
        }
    }
}
