//! Closed kernel syntax shared by the compiler and its prelude packer.
use serde::{Deserialize, Serialize};
use std::sync::Arc;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Term {
    Sort {
        level: u32,
    },
    Bound {
        index: u32,
    },
    Constant {
        name: String,
        levels: Vec<u32>,
    },
    App {
        r#fn: Box<Term>,
        arg: Box<Term>,
    },
    Lam {
        domain: Box<Term>,
        body: Box<Term>,
    },
    Pi {
        domain: Box<Term>,
        body: Box<Term>,
    },
    LetE {
        r#type: Box<Term>,
        value: Box<Term>,
        body: Box<Term>,
    },
    Nat {
        value: String,
    },
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Definition {
    pub name: String,
    pub r#type: Term,
    /// Shared: a program, its checker and its library hold one copy.
    pub value: Arc<Term>,
    #[serde(default, rename = "opaqueBody")]
    pub opaque_body: bool,
}

pub(super) fn encode_definitions<'a>(
    rows: impl IntoIterator<Item = &'a Definition>,
) -> Result<Vec<u8>, postcard::Error> {
    let mut out = vec![0; 32];
    for d in rows {
        let payload = postcard::to_allocvec(&(&d.r#type, &d.value, d.opaque_body))?;
        out.extend(postcard::to_allocvec(&(&d.name, payload))?);
    }
    let digest = blake3::hash(&out[32..]);
    out[..32].copy_from_slice(digest.as_bytes());
    Ok(out)
}
