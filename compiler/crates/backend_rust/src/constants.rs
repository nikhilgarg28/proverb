//! Integer constants are folded before the runtime tree is built. Only
//! print a local name when the declaration agrees with the folded value.
use crate::{Result, name};
use proverb_syntax::{Kind, Node, integer_parts};
use std::collections::BTreeMap;

#[derive(Default)]
pub(super) struct Constants(BTreeMap<String, (String, u128)>);

impl Constants {
    pub fn collect(list: Node<'_>, text: &str) -> Result<Self> {
        let mut constants = Self::default();
        for node in list.children().filter(|n| n.kind() == Kind::ConstItem) {
            let id = name(
                node.child(Kind::Ident)
                    .ok_or("unnamed constant")?
                    .text(text),
            )?;
            let unsupported =
                || format!("constant `{id}` needs an integer type and a literal initializer");
            let ty = node
                .children()
                .find(|n| !n.is_token() && n.kind() != Kind::Vis)
                .ok_or_else(unsupported)?
                .text(text);
            if !matches!(
                ty,
                "u8" | "u16"
                    | "u32"
                    | "u64"
                    | "u128"
                    | "usize"
                    | "i8"
                    | "i16"
                    | "i32"
                    | "i64"
                    | "i128"
                    | "isize"
            ) {
                return Err(unsupported());
            }
            let lit = node
                .child(Kind::Lit)
                .ok_or_else(unsupported)?
                .text(text)
                .replace('_', "");
            let (value, suffix) = integer_parts(&lit);
            if !suffix.is_empty() && suffix != ty {
                return Err(unsupported());
            }
            constants.0.insert(
                id.to_owned(),
                (ty.to_owned(), value.ok_or_else(unsupported)?),
            );
        }
        Ok(constants)
    }

    pub fn agrees(&self, id: &str, ty: &str, digits: &str) -> bool {
        self.0
            .get(id)
            .is_some_and(|(t, n)| t == ty && digits.parse::<u128>() == Ok(*n))
    }
}
