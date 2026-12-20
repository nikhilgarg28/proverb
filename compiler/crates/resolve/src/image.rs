//! Only the shipped prefix has a closed numbering of files, items and
//! syntax nodes. Session positions and revision identities do not persist.
use super::{File, FileNames, Resolved, StdPrefix, TraitImport, World};
use proverb_syntax::Parsed;
use proverb_target::Target;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

impl Serialize for File {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut parsed = self.parsed.clone();
        let ordinals = parsed.ordinals.take();
        let bytes = parsed
            .encode_clean()
            .ok_or_else(|| serde::ser::Error::custom("unclean library syntax"))?;
        (
            self.module,
            &self.path,
            self.text.as_str(),
            bytes,
            ordinals.as_deref(),
            &self.expansion,
            &self.expanded_derives,
        )
            .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for File {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let (module, path, text, bytes, ordinals, expansion, expanded_derives): (
            _,
            _,
            &str,
            &[u8],
            _,
            _,
            _,
        ) = Deserialize::deserialize(deserializer)?;
        let mut parsed = Parsed::decode_clean(text, bytes)
            .ok_or_else(|| serde::de::Error::custom("invalid library syntax"))?;
        let ordinals: Option<Vec<_>> = ordinals;
        parsed.ordinals = ordinals.map(Into::into);
        Ok(File {
            module,
            path,
            text: text.into(),
            parsed,
            expansion,
            expanded_derives,
        })
    }
}

impl Serialize for StdPrefix {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let r = &self.resolved;
        (self.target, &r.world, &r.files, &r.trait_imports).serialize(s)
    }
}
impl<'de> Deserialize<'de> for StdPrefix {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let (target, mut world, files, trait_imports): (
            Target,
            World,
            Vec<FileNames>,
            Vec<TraitImport>,
        ) = Deserialize::deserialize(d)?;
        if files.len() != world.files.len() {
            return Err(serde::de::Error::custom("library file count"));
        }
        world.prelude = world.find_prelude();
        Ok(Self::alone(
            Resolved {
                epoch: None,
                revision: None,
                world,
                files,
                trait_imports,
            },
            target,
        ))
    }
}
