//! Input types shared by the module loader and the std build script.
use proverb_syntax::{Kind, Node};
use std::collections::HashMap;

/// Where a declaration can be used from (`mod.vis`), narrowest first.
#[derive(
    Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, serde::Serialize, serde::Deserialize,
)]
pub enum Vis {
    File,
    Module,
    Ancestor(usize),
    Package,
    Public,
}

impl Vis {
    /// How it is written.
    pub fn written(self) -> &'static str {
        match self {
            Vis::File => "no keyword",
            Vis::Module => "`pub(mod)`",
            Vis::Ancestor(_) => "`pub(in ...)`",
            Vis::Package => "`pub(pkg)`",
            Vis::Public => "`pub`",
        }
    }

    /// Where it reaches.
    pub fn reach(self) -> &'static str {
        match self {
            Vis::File => "its file",
            Vis::Module => "its module",
            Vis::Ancestor(_) => "its specified ancestor module",
            Vis::Package => "its package",
            Vis::Public => "every package",
        }
    }

    /// The visibility written on a declaration or a field.
    pub fn of(item: Node<'_>, text: &str) -> Vis {
        match item.child(Kind::Vis) {
            None => Vis::File,
            Some(v) => match v.child(Kind::Ident).map(|i| i.text(text)) {
                Some("mod") => Vis::Module,
                Some("pkg" | "crate") => Vis::Package,
                _ if v.child(Kind::SelfLower).is_some() => Vis::File,
                _ => Vis::Public,
            },
        }
    }

    /// Resolve a modifier in an explicit crate. The path excludes the crate name.
    pub(crate) fn in_module(modifier: Node<'_>, text: &str, path: &[String]) -> Option<Self> {
        if modifier.child(Kind::LParen).is_none() {
            return Some(Self::Public);
        }

        let mut names = modifier
            .children()
            .filter(|n| matches!(n.kind(), Kind::Ident | Kind::SelfLower))
            .map(|n| n.text(text))
            .peekable();
        let base = match names.next()? {
            "crate" => 0,
            "self" => path.len(),
            "super" => {
                let mut levels = 1;
                while names.next_if_eq(&"super").is_some() {
                    levels += 1;
                }
                path.len().checked_sub(levels)?
            }
            _ => return None,
        };
        let mut depth = base;
        for name in names {
            if path.get(depth).is_none_or(|segment| segment != name) {
                return None;
            }
            depth += 1;
        }

        Some(if depth == 0 {
            Self::Package
        } else if depth == path.len() {
            Self::File
        } else {
            Self::Ancestor(path.len() - depth)
        })
    }
}

#[derive(Clone, Default)]
pub enum Layout {
    #[default]
    Root,
    Fixture(HashMap<String, Vec<String>>),
    /// The library tree and its target for reparsing edits.
    Embedded(
        &'static crate::organization::OrganizedCrate,
        proverb_target::Target,
    ),
}

/// The source of one package: its name and its files, each with a path
/// from the package's root, `/` between directories.
#[derive(Clone)]
pub struct PackageSource {
    pub layout: Layout,
    pub name: String,
    /// whether this is the standard library, which only the compiler
    /// loads (`mod.std`)
    pub standard: bool,
    /// what to put before a file's path in a message, so that it is a
    /// path the reader can open; empty for none
    pub shown_under: String,
    pub files: Vec<(String, proverb_syntax::SourceText)>,
}
