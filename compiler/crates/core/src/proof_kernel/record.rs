//! A record of the judgements an environment accepts, for a second kernel
//! to check (`cargo xtask diff-library`). Builds keep none.
//!
//! A judgement `G |- t : T` is kept closed, as `fun G => t : Pi G, T`, and
//! an equality `G |- a = b : T` as the proof `Eq.refl a : a = b` of it. The
//! terms are kept in the record's own store: a worker's comes and goes.
use super::*;
use proverb_store::terms::{Copying, grown};
use std::sync::Mutex;

/// A term and the type the kernel accepted it at, both closed, by id in
/// [`Judgements::store`].
#[derive(Clone, Debug)]
pub struct Judgement {
    /// The declaration that was checked when this was first asked.
    pub at: String,
    pub term: Id,
    pub r#type: Id,
}

/// Each judgement once, in the order first accepted.
#[derive(Default)]
pub struct Judgements {
    pub store: Store,
    pub list: Vec<Judgement>,
    at: String,
    seen: HashSet<(Id, Id)>,
    /// What was copied so far from the store with this lineage.
    copying: Option<(Vec<Layer>, Copying)>,
}

/// Shared by an environment and those forked from it.
#[derive(Clone, Default)]
pub(super) struct Record(Option<Arc<Mutex<Judgements>>>);

impl Record {
    fn with(&self, f: impl FnOnce(&mut Judgements)) {
        if let Some(record) = &self.0 {
            f(&mut record.lock().expect("no check panicked while recording"));
        }
    }

    /// `context |- term : ty` was accepted.
    pub(super) fn typed(&self, k: &Kernel, context: &Context, term: Id, ty: Id) {
        self.with(|r| r.typed(&k.store, context, term, ty));
    }

    /// `context |- left = right` was accepted.
    pub(super) fn equal(
        &self,
        k: &mut Kernel,
        context: &mut Context,
        left: Id,
        right: Id,
    ) -> Result<()> {
        if self.0.is_none() {
            return Ok(());
        }
        let ty = k.infer(context, left)?;
        let levels = [k.sort_of(context, ty)?];
        let refl = k.mk_constant("Eq.refl", &levels);
        let proof = k.apps(refl, &[ty, left]);
        let eq = k.mk_constant("Eq", &levels);
        let equation = k.apps(eq, &[ty, left, right]);
        self.typed(k, context, proof, equation);
        Ok(())
    }
}

impl Judgements {
    fn typed(&mut self, from: &Store, context: &Context, term: Id, ty: Id) {
        let lineage = from.lineage();
        if !matches!(&self.copying, Some((of, _)) if grown(of, &lineage)) {
            self.copying = Some((lineage, Copying::new(from, &self.store)));
        }
        let (_, copying) = self.copying.as_mut().expect("just made");
        let mut copy = |to: &mut Store, id| to.copy(from, id, copying);
        let st = &mut self.store;
        let (mut term, mut ty) = (copy(st, term), copy(st, ty));
        for &(domain, value, _) in context.entries.iter().rev() {
            let domain = copy(st, domain);
            (term, ty) = match value {
                None => (st.lam(domain, term), st.pi(domain, ty)),
                Some(value) => {
                    let value = copy(st, value);
                    (st.let_e(domain, value, term), st.let_e(domain, value, ty))
                }
            };
        }
        if self.seen.insert((term, ty)) {
            self.list.push(Judgement {
                at: self.at.clone(),
                term,
                r#type: ty,
            });
        }
    }
}

impl CheckedLogicEnv {
    /// Keeps the judgements accepted from now on, here and in every
    /// environment forked from this one.
    pub fn record(&mut self) {
        self.record = Record(Some(Arc::default()));
    }

    /// The declaration that is checked next.
    pub(crate) fn recording(&self, at: &str) {
        self.record.with(|r| at.clone_into(&mut r.at));
    }

    /// The judgements kept since [`Self::record`].
    pub fn recorded(&self) -> Judgements {
        let mut out = Judgements::default();
        self.record.with(|r| out = std::mem::take(r));
        out
    }
}
