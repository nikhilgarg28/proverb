//! One layer of visibility for signature openings (logic.unfold.privacy).
//! An opening can precede the definition it opens. Workers record only
//! the edges we need, without keeping the expression types alive.
//!
//! The body of an `open logic fn` is part of what its callers rely on, so
//! it is checked the same way against the fn's own visibility
//! (logic.fn.open.privacy).
use crate::items::FnSig;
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

/// What each function has to do with the rule. A session keeps this from one
/// revision to the next.
#[derive(Clone, Default)]
pub(crate) struct Index {
    uses: FastMap<FnId, Vec<Use>>,
    /// The functions whose signatures open each definition.
    openers: FastMap<FnId, Vec<FnId>>,
}

fn opened(uses: &[Use]) -> impl Iterator<Item = (u32, FnId)> {
    uses.iter().filter_map(|u| match *u {
        Use::Opening(node, target) => Some((node, target)),
        _ => None,
    })
}

impl Index {
    pub fn is(&self, id: FnId, uses: &[Use]) -> bool {
        self.uses.get(&id).map_or(&[][..], |known| known) == uses
    }

    /// Put these in place of what was known of a function.
    pub fn record(&mut self, id: FnId, uses: Vec<Use>) {
        for (_, target) in opened(&uses) {
            self.openers.entry(target).or_default().push(id);
        }
        let old = if uses.is_empty() {
            self.uses.remove(&id)
        } else {
            self.uses.insert(id, uses)
        };
        for (_, target) in opened(&old.unwrap_or_default()) {
            let openers = self.openers.get_mut(&target).expect("one that is opened");
            let i = openers.iter().position(|opener| *opener == id);
            openers.swap_remove(i.expect("one of its openers"));
        }
    }

    /// Report each signature and each `open` body that breaks the rule.
    /// Returns their functions.
    pub fn check(&self, resolved: &Resolved, sigs: &Sigs, files: &mut [FileTypes]) -> Vec<FnId> {
        let mut exposing = Vec::new();
        for (&caller, uses) in &self.uses {
            let signature = &sigs.fns[caller.0 as usize];
            let name = &signature.name;
            let tree = &resolved.world.file(signature.file).parsed.tree;
            let reports = opened(uses).filter_map(|(node, target)| {
                let (kind, private) = self.exposed(resolved, sigs, caller, target)?;
                let opened = &sigs.fns[target.0 as usize].name;
                let message = format!(
                    "opening `{opened}` in this signature exposes the private {kind} `{private}`"
                );
                let label = format!("some callers of `{name}` cannot name `{private}`");
                let span = tree.node(node).span();
                let diagnostic = Diagnostic::new(codes::UNFOLD_ACCESS, message, span, label);
                Some(diagnostic.help(
                    "state the fact using visible names and open the definition inside the proof",
                ))
            });
            let reports: Vec<_> = reports.collect();
            let diags = &mut files[signature.file.0 as usize].diags;
            let before = diags.len();
            diags.extend(reports);
            diags.extend(self.open_body(resolved, sigs, caller));
            exposing.extend((diags.len() > before).then_some(caller));
        }
        exposing
    }

    /// Whether an `open` fn is held to what its callers can name. A constant
    /// isn't: its value is known wherever the constant is, as that of one
    /// outside an implementation (`const.use`).
    fn held(sigs: &Sigs, id: FnId) -> bool {
        sigs.fns[id.0 as usize].open && sigs.constant_of(id).is_none()
    }

    /// The report of an `open` fn whose body names what some of its callers
    /// cannot.
    fn open_body(&self, resolved: &Resolved, sigs: &Sigs, id: FnId) -> Option<Diagnostic> {
        let f = &sigs.fns[id.0 as usize];
        let (kind, private) =
            Self::held(sigs, id).then(|| self.exposed(resolved, sigs, id, id))??;
        let name = &f.name;
        let message = format!("the open body of `{name}` names the private {kind} `{private}`");
        let label = format!("some callers of `{name}` cannot name `{private}`");
        Some(
            Diagnostic::new(codes::OPEN_NAMES_HIDDEN, message, f.name_span, label)
                .note("proofs that call an `open` fn rely on its body".to_string())
                .help(format!(
                    "make `{private}` as visible as `{name}`, or remove `open`"
                )),
        )
    }

    /// Whether the rule holds wherever one of these functions has a part,
    /// if it held before they changed.
    pub fn allows(&self, resolved: &Resolved, sigs: &Sigs, changed: &[FnId]) -> bool {
        let allowed = |caller: FnId, target| self.exposed(resolved, sigs, caller, target).is_none();
        changed.iter().all(|&id| {
            let uses = self.uses.get(&id).map_or(&[][..], |uses| uses);
            let openers = self.openers.get(&id).map_or(&[][..], |openers| openers);
            opened(uses).all(|(_, target)| allowed(id, target))
                && (!Self::held(sigs, id) || allowed(id, id))
                && openers.iter().all(|&opener| allowed(opener, id))
        })
    }

    /// The part of a definition that its opening in the signature of
    /// `caller` shows, and that some callers of that cannot name.
    fn exposed<'s>(
        &self,
        resolved: &Resolved,
        sigs: &'s Sigs,
        caller: FnId,
        definition: FnId,
    ) -> Option<(&'static str, &'s str)> {
        let world = &resolved.world;
        let uses = self.uses.get(&definition)?;
        let signature = &sigs.fns[caller.0 as usize];
        // A public trait's implementation on a private type can be named
        // only where the type itself can be named.
        let receiver = implementor(sigs, signature).map(|id| world.item(id));
        uses.iter().find_map(|u| {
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
                Use::Opening(..) => return None,
            };
            let covers = |scope, declared| {
                world.visibility_scope_covers(vis, world.file(file).module, scope, declared)
            };
            let named = covers(signature.vis, signature.visibility_file)
                || receiver.is_some_and(|item| covers(item.vis, item.file));
            (!named).then_some((kind, &**name))
        })
    }
}

/// The type whose implementation holds a function.
pub(crate) fn implementor(sigs: &Sigs, signature: &FnSig) -> Option<ItemId> {
    let implementation = &sigs.impls[signature.owner?.0 as usize];
    match sigs.interner.global_kind(implementation.self_ty) {
        crate::Kind::Adt(id, _) => Some(id),
        _ => None,
    }
}
