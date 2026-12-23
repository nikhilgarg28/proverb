//! Transfer exclusive ownership of an idle template across revisions.
//! ORC bindings are immutable. A changed body can only run through a gate
//! which has never been linked in the parent.
use super::{Image, ImageFactory, Limits, Pool, Template};
use crate::{Key, Snapshot, Zeroed};
use anyhow::{Context, Result};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
use tokio::net::UnixStream;

pub(super) enum Policy {
    All,
    Only(BTreeSet<String>),
}

struct Data {
    size: usize,
    align: usize,
    functions: Vec<(u32, String)>,
    bytes: Option<Key>,
}

#[derive(Default)]
pub(super) struct Bindings {
    objects: BTreeMap<String, Key>,
    imports: BTreeSet<String>,
}

impl Bindings {
    fn stable(&self, program: &Snapshot) -> BTreeSet<String> {
        self.objects
            .iter()
            .filter(|(name, key)| {
                program
                    .retained(name)
                    .is_some_and(|f| f.ir_slot("base").key() == **key)
            })
            .map(|(name, _)| name.clone())
            .collect()
    }
    async fn validate(&self, program: &Snapshot) -> Result<()> {
        let names = self.imports.iter().map(String::as_str).collect::<Vec<_>>();
        program.check_functions(&names).await?;
        program.check_initializers().await?;
        Ok(())
    }
}

/// No compiler, program, service or in-flight guests. Single-use.
pub struct Base {
    template: Template,
    control: Arc<UnixStream>,
    build: Key,
    bindings: Bindings,
    storage: Vec<Zeroed>,
    data: BTreeMap<String, Data>,
}

#[derive(Default)]
pub struct BaseWork {
    /// This acquisition consumed a matching speculative worker.
    pub prestarted: bool,
    /// Coordinator time inside factory acquisition, including any remaining wait.
    pub acquire: std::time::Duration,
    /// Worker-local ORC initialization, possibly concurrent with compilation.
    /// Only reported on the first acquisition of a new worker.
    pub orc: Option<std::time::Duration>,
    pub checked: usize,
    pub inherited: usize,
}

impl Image {
    /// Only images made by prepare_revision are transferable. Empty
    /// prelink roots guarantee every linked body passed through promotion.
    pub async fn detach(mut self) -> Result<Option<Base>> {
        if !self.is_live() || self.inherited.is_none() {
            self.retire().await?;
            return Ok(None);
        }
        let mut bindings = self.inherited.take().unwrap();
        if let Some(mut promoter) = self.promoter.take() {
            for (name, imports) in promoter.seal().await? {
                let key = self.program.get(&name).await?.ir_slot("base").key();
                bindings.objects.insert(name, key);
                bindings.imports.extend(imports);
            }
        }
        if bindings.objects.is_empty() {
            return Ok(None);
        }
        let mut data = BTreeMap::new();
        for (name, item) in self.program.initialized() {
            data.insert(
                name.clone(),
                Data {
                    size: item.size,
                    align: item.align,
                    functions: item.functions.clone(),
                    bytes: if item.is_materialized() {
                        Some(blake3::hash(item.bytes()?).into())
                    } else {
                        None
                    },
                },
            );
        }
        Ok(Some(Base {
            template: self.template,
            control: self.control,
            build: self.pool.client.build,
            bindings,
            storage: self.program.zeroed().to_vec(),
            data,
        }))
    }
}

impl Base {
    fn compatible_data(&self, program: &Snapshot) -> bool {
        self.storage == program.zeroed()
            && self.data.len() == program.initialized().len()
            && self.data.iter().all(|(name, old)| {
                let Some(item) = program.initialized().get(name) else {
                    return false;
                };
                old.align == item.align
                    && old.size == item.size
                    && old.functions == item.functions
                    && old.bytes.is_none_or(|key| {
                        item.bytes()
                            .is_ok_and(|bytes| blake3::hash(bytes).as_bytes() == &key)
                    })
            })
    }
}

impl ImageFactory {
    /// Recheck every installed binding against the new build. On a miss
    /// train a fresh template on the intersection only. Subsequent children
    /// inherit a fixed base and link volatile bodies in private memory.
    pub async fn prepare_revision(
        &self,
        pool: &Pool,
        program: impl Into<Snapshot>,
        limits: &Limits,
        previous: Option<Base>,
    ) -> Result<(Arc<Image>, bool, BaseWork)> {
        let start = std::time::Instant::now();
        let (factory, hit) = self.acquire(pool, limits).await?;
        let acquire = start.elapsed();
        let program = program.into();
        let mut work = BaseWork {
            prestarted: !hit && factory.prestarted,
            acquire,
            orc: (!hit).then_some(factory.orc),
            ..Default::default()
        };
        let mut policy = Policy::All;
        if let Some(base) = previous
            && base.build == pool.client.build
            && matches!(&base.template, Template::Forked { owner, .. } if Arc::ptr_eq(owner, &factory))
            && base.template.live()
        {
            let stable = base.bindings.stable(&program);
            work.checked = base.bindings.objects.len();
            if stable.len() == work.checked && base.compatible_data(&program) {
                let valid = tokio::time::timeout(limits.prepare, base.bindings.validate(&program))
                    .await
                    .context("base validation timed out")?;
                if valid.is_ok() {
                    work.inherited = work.checked;
                    let image = Image {
                        template: base.template,
                        control: base.control,
                        program,
                        linked: stable.into_iter().collect(),
                        timings: vec![],
                        pool: pool.clone(),
                        timeout: limits.test,
                        promoter: None,
                        inherited: Some(base.bindings),
                        private: Default::default(),
                    };
                    return Ok((Arc::new(image), hit, work));
                }
            }
            if !stable.is_empty() {
                policy = Policy::Only(stable);
            }
        }
        let mut image = pool
            .prepare_with(program, &[], limits, Some(factory))
            .await?;
        let fresh = Arc::get_mut(&mut image).context("new template already shared")?;
        if let Some(p) = &mut fresh.promoter {
            p.policy = Some(policy);
            fresh.inherited = Some(Bindings::default());
        }
        Ok((image, hit, work))
    }
}

/// Volatile functions stay child-only. Repeated tests of one immutable
/// snapshot can still avoid another service lookup. Never transfer these
/// bytes when detaching the shared base.
#[derive(Default)]
pub(super) struct Private {
    objects: BTreeMap<String, crate::Bytes>,
    size: usize,
}
impl Private {
    pub(super) fn get(&self, name: &str) -> Option<crate::Bytes> {
        self.objects.get(name).cloned()
    }
    pub(super) fn remember(&mut self, name: &str, bytes: &crate::Bytes) {
        const LIMIT: usize = 8 << 20;
        let cost = name.len() + bytes.len();
        if cost <= LIMIT - self.size && !self.objects.contains_key(name) {
            self.size += cost;
            self.objects.insert(name.to_owned(), bytes.clone());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Program;
    fn program(body: u8, env: u8, callee: bool) -> Snapshot {
        let mut inputs = BTreeMap::from([("caller".into(), vec![body].into())]);
        if callee {
            inputs.insert("callee".into(), vec![9].into());
        }
        Program::new(inputs, [env; 32]).unwrap().into()
    }

    #[tokio::test]
    async fn unchanged_body_requires_environment_and_lazy_imports() {
        let prior = program(1, 2, true);
        let bindings = Bindings {
            objects: BTreeMap::from([(
                "caller".into(),
                prior.get("caller").await.unwrap().ir_slot("base").key(),
            )]),
            imports: BTreeSet::from(["callee".into()]),
        };
        assert_eq!(bindings.stable(&prior).len(), 1);
        bindings.validate(&prior).await.unwrap();
        assert!(bindings.stable(&program(2, 2, true)).is_empty());
        assert!(bindings.stable(&program(1, 3, true)).is_empty());
        let removed = program(1, 2, false);
        assert_eq!(bindings.stable(&removed).len(), 1);
        assert!(bindings.validate(&removed).await.is_err());
    }
}
