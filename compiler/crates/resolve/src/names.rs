//! The names that mean something with no declaration in sight.
//!
//! `BUILTIN` is fixed by the specification: the primitive types
//! (`types.primitive`). `PRELUDE` is provisional. The specification says
//! a fixed set of standard names needs no import (`mod.prelude`) and does
//! not yet say which, and there is no standard library to declare them.
//! The names here are those the litmus programs use with no declaration
//! and the specification declares or uses as standard, and those the
//! table of `mod.prelude` lists that the standard library's source uses.
//! A name is added here only on those grounds, until the compiler reads
//! the prelude from `std`. See `design/standard-library.md`.

/// What kind of thing a name with no declaration is, as far as resolving
/// names needs to know.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Standing {
    Type,
    Interface,
    /// a permission or proposition family
    Family,
    Function,
    /// a constant or static
    Value,
    /// a variant with no payload, or a constant: a pattern that is just
    /// this name matches it and binds nothing
    Unit,
    /// a variant with a payload
    Variant,
}

pub const BUILTIN: &[(&str, Standing)] = &[
    ("i8", Standing::Type),
    ("i16", Standing::Type),
    ("i32", Standing::Type),
    ("i64", Standing::Type),
    ("isize", Standing::Type),
    ("u8", Standing::Type),
    ("u16", Standing::Type),
    ("u32", Standing::Type),
    ("u64", Standing::Type),
    ("usize", Standing::Type),
    ("bool", Standing::Type),
    ("f32", Standing::Type),
    ("f64", Standing::Type),
    ("char", Standing::Type),
    ("str", Standing::Type),
];

pub const PRELUDE: &[(&str, Standing)] = &[
    ("Option", Standing::Type),
    ("Result", Standing::Type),
    ("Vec", Standing::Type),
    ("VecIn", Standing::Type),
    ("Ptr", Standing::Type),
    ("Nat", Standing::Type),
    ("Int", Standing::Type),
    ("Prop", Standing::Type),
    ("Seq", Standing::Type),
    ("Snap", Standing::Type),
    ("Held", Standing::Type),
    ("Set", Standing::Type),
    ("Ref", Standing::Type),
    ("RefMut", Standing::Type),
    ("Lent", Standing::Type),
    ("Lifetime", Standing::Type),
    ("AllocId", Standing::Type),
    ("String", Standing::Type),
    ("Box", Standing::Type),
    ("Token", Standing::Type),
    ("Raw", Standing::Type),
    ("Discard", Standing::Interface),
    ("Copy", Standing::Interface),
    ("Drop", Standing::Interface),
    ("Logical", Standing::Interface),
    ("Allocator", Standing::Interface),
    ("Scope", Standing::Interface),
    ("Iterator", Standing::Interface),
    ("Iterate", Standing::Interface),
    ("IterateMut", Standing::Interface),
    ("Consume", Standing::Interface),
    ("Model", Standing::Interface),
    ("Lend", Standing::Interface),
    ("LendMut", Standing::Interface),
    ("Lending", Standing::Interface),
    ("Deref", Standing::Interface),
    ("Resource", Standing::Interface),
    ("PointsTo", Standing::Family),
    ("Uninit", Standing::Family),
    ("UninitRange", Standing::Family),
    ("Range", Standing::Family),
    ("Block", Standing::Family),
    ("Alive", Standing::Family),
    ("Dead", Standing::Family),
    ("False", Standing::Family),
    ("assert", Standing::Function),
    ("unreachable", Standing::Function),
    ("final", Standing::Function),
    ("snap", Standing::Function),
    ("model", Standing::Function),
    ("size_of", Standing::Function),
    ("align_of", Standing::Function),
    ("swap", Standing::Function),
    ("replace", Standing::Function),
    ("free", Standing::Function),
    ("init", Standing::Function),
    ("take", Standing::Function),
    ("cell_ref", Standing::Function),
    ("cell_mut", Standing::Function),
    ("as_bytes", Standing::Function),
    ("as_cells", Standing::Function),
    ("aligned_alloc", Standing::Function),
    ("leak", Standing::Function),
    ("sym", Standing::Function),
    ("trans", Standing::Function),
    ("congr", Standing::Function),
    ("subst", Standing::Function),
    ("SYS", Standing::Value),
    ("Some", Standing::Variant),
    ("Ok", Standing::Variant),
    ("Err", Standing::Variant),
    ("None", Standing::Unit),
];

/// The position of a name in a table.
pub fn find(table: &[(&str, Standing)], name: &str) -> Option<usize> {
    table.iter().position(|(n, _)| *n == name)
}
