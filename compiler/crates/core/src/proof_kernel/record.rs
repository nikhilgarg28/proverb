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
    pub level_params: u32,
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
    seen: HashSet<(u32, Id, Id)>,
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
    pub(super) fn typed(&self, k: &mut Kernel, context: &Context, term: Id, ty: Id) -> Result<()> {
        if self.0.is_none() {
            return Ok(());
        }
        // Keep the shortest prefix containing every local used by either
        // side. Each local's type and value can depend only on earlier
        // entries (Kernel::local). Closing before adding unused binders
        // lets the same judgement at later statements share its proof.
        let end = k.level(term).max(k.level(ty)) as usize;
        let variables = context
            .variables
            .get(..end)
            .ok_or("a judgement outside its context")?;
        let (term, ty) = (k.close(term, variables, 0)?, k.close(ty, variables, 0)?);
        let mut entries = vec![];
        for (i, &variable) in variables.iter().enumerate() {
            let Node::Local(_, domain, value) = k.node(variable) else {
                unreachable!("a telescope holds variables")
            };
            let mut close = |e| k.close(e, &variables[..i], 0);
            entries.push((close(domain)?, value.map(close).transpose()?));
        }
        self.with(|r| r.typed(context.level_params, &k.store, &entries, term, ty));
        Ok(())
    }

    /// `context |- left = right` was accepted.
    pub(super) fn equal(
        &self,
        k: &mut Kernel,
        context: &Context,
        left: Id,
        right: Id,
    ) -> Result<()> {
        if self.0.is_none() {
            return Ok(());
        }
        let ty = k.infer(left)?;
        let levels = [k.sort_of(ty)?];
        let refl = k.mk_constant("Eq.refl", &levels);
        let proof = k.apps(refl, &[ty, left]);
        let eq = k.mk_constant("Eq", &levels);
        let equation = k.apps(eq, &[ty, left, right]);
        self.typed(k, context, proof, equation)
    }
}

impl Judgements {
    /// A judgement whose bound variables are those of `entries`, the types
    /// and values of its context, each under the ones before it.
    fn typed(
        &mut self,
        level_params: u32,
        from: &Store,
        entries: &[(Id, Option<Id>)],
        term: Id,
        ty: Id,
    ) {
        let lineage = from.lineage();
        if let Some((of, _)) = &mut self.copying
            && grown(of, &lineage)
        {
            // This copy can add ids from the newest layer. A later
            // sibling of that layer can reuse its numbers, even when
            // both extend the store we first copied from.
            *of = lineage;
        } else {
            self.copying = Some((lineage, Copying::new(from, &self.store)));
        }
        let (_, copying) = self.copying.as_mut().expect("just made");
        let mut copy = |to: &mut Store, id| to.copy(from, id, copying);
        let st = &mut self.store;
        let (mut term, mut ty) = (copy(st, term), copy(st, ty));
        for &(domain, value) in entries.iter().rev() {
            let domain = copy(st, domain);
            (term, ty) = match value {
                None => (st.lam(domain, term), st.pi(domain, ty)),
                Some(value) => {
                    let value = copy(st, value);
                    (st.let_e(domain, value, term), st.let_e(domain, value, ty))
                }
            };
        }
        if self.seen.insert((level_params, term, ty)) {
            self.list.push(Judgement {
                level_params,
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

#[test]
fn a_judgement_keeps_its_dependencies_but_shares_across_unused_binders() {
    let record = Record(Some(Arc::default()));
    let mut k = Kernel::default();
    let mut context = Context::default();
    let nat = k.constant("Nat");
    k.bind(&mut context, nat, None).unwrap();
    let x = context.variables[0];
    record.typed(&mut k, &context, x, nat).unwrap();
    k.bind(&mut context, nat, Some(x)).unwrap();
    let y = context.variables[1];
    record.typed(&mut k, &context, x, nat).unwrap();
    record.typed(&mut k, &context, y, nat).unwrap();
    k.bind(&mut context, nat, None).unwrap();
    record.typed(&mut k, &context, y, nat).unwrap();
    record.with(|r| assert_eq!(r.list.len(), 2));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recording_from_sibling_stores_distinguishes_reused_term_numbers() {
        let mut record = Judgements::default();
        let mut root = Store::new();
        let nat = root.constant("Nat", &[]);
        let succ = root.constant("Nat.succ", &[]);
        let zero = root.nat("0");
        let one = root.nat("1");
        record.typed(0, &root, &[], zero, nat);
        let parent = root.seal();
        let mut first = Store::over_sealed(parent.clone());
        let mut second = Store::over_sealed(parent);
        let a = first.call(succ, &[zero]);
        let b = second.call(succ, &[one]);
        assert_eq!(a, b);
        record.typed(0, &first, &[], a, nat);
        record.typed(0, &second, &[], b, nat);
        assert_eq!(record.list.len(), 3);
        assert_ne!(record.list[1].term, record.list[2].term);
    }
}
