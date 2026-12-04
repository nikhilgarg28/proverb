//! The names of the standard library that the compiler knows by name.
//!
//! `PRELUDE` is the table of `mod.prelude`: the names usable in every file
//! without an import, each with the module of `std` that declares it.
//! `cargo xtask check` compares it with the specification's table.
//!
//! `BUILTIN` is what `mod.std.builtin` declares by rule, with no source:
//! the primitive types in `std::prim`, and the names of `std::mem`,
//! `std::class` and `std::logical` that no source can declare.
//!
//! `PLANNED` is provisional: names that the design of the standard
//! library (`design/standard-library.md`) places in a module of `std`
//! whose source does not declare them yet. They are found where the
//! source would declare them, and type checking knows nothing more of
//! them. An entry is removed when `std` declares the name; a test fails
//! while both do. See `issues/compiler-reads-std.md`.
/// What kind of thing a name with no declaration is, as far as resolving
/// names needs to know.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Standing {
    Type,
    Trait,
    /// a permission or proposition family
    Family,
    Function,
    /// a constant or static
    Value,
}

/// `mod.prelude`: a name, and the module of `std` that declares it.
pub const PRELUDE: &[(&str, &str)] = &[
    ("Option", "option"),
    ("Some", "option"),
    ("None", "option"),
    ("Result", "result"),
    ("Ok", "result"),
    ("Err", "result"),
    ("Vec", "vec"),
    ("String", "text"),
    ("Box", "boxed"),
    ("Ptr", "mem"),
    ("size_of", "mem"),
    ("align_of", "mem"),
    ("Copy", "class"),
    ("Discard", "class"),
    ("Drop", "class"),
    ("Logical", "class"),
    ("PartialEq", "cmp"),
    ("Eq", "cmp"),
    ("PartialOrd", "cmp"),
    ("Ord", "cmp"),
    ("Clone", "clone"),
    ("Hash", "hash"),
    ("Debug", "fmt"),
    ("Iterator", "iter"),
    ("Iterate", "iter"),
    ("IterateMut", "iter"),
    ("Consume", "iter"),
    ("assert", "ops"),
    ("unreachable", "ops"),
    ("Nat", "logical"),
    ("Int", "logical"),
    ("Seq", "logical"),
    ("Set", "logical"),
    ("Prop", "logical"),
    ("Snap", "logical"),
    ("Held", "logical"),
    ("Model", "logical"),
    ("model", "logical"),
    ("snap", "logical"),
    ("final", "logical"),
    ("Lifetime", "lifetime"),
];

/// `mod.std.builtin`: a name, its module of `std`, and what it is.
pub const BUILTIN: &[(&str, &str, Standing)] = &[
    ("i8", "prim", Standing::Type),
    ("i16", "prim", Standing::Type),
    ("i32", "prim", Standing::Type),
    ("i64", "prim", Standing::Type),
    ("i128", "prim", Standing::Type),
    ("isize", "prim", Standing::Type),
    ("u8", "prim", Standing::Type),
    ("u16", "prim", Standing::Type),
    ("u32", "prim", Standing::Type),
    ("u64", "prim", Standing::Type),
    ("u128", "prim", Standing::Type),
    ("usize", "prim", Standing::Type),
    ("bool", "prim", Standing::Type),
    ("f32", "prim", Standing::Type),
    ("f64", "prim", Standing::Type),
    ("char", "prim", Standing::Type),
    ("str", "prim", Standing::Type),
    ("Ptr", "mem", Standing::Type),
    ("size_of", "mem", Standing::Function),
    ("align_of", "mem", Standing::Function),
    ("Copy", "class", Standing::Trait),
    ("Discard", "class", Standing::Trait),
    ("Logical", "class", Standing::Trait),
    ("Nat", "logical", Standing::Type),
    ("Int", "logical", Standing::Type),
    ("Seq", "logical", Standing::Type),
    ("Set", "logical", Standing::Type),
    ("Prop", "logical", Standing::Type),
    ("Snap", "logical", Standing::Type),
    ("Held", "logical", Standing::Type),
    ("model", "logical", Standing::Function),
    ("snap", "logical", Standing::Function),
    ("final", "logical", Standing::Function),
];

/// Provisional: a name the design places in a module of `std`, the module,
/// and what it is.
pub const PLANNED: &[(&str, &str, Standing)] = &[
    ("Vec", "vec", Standing::Type),
    ("VecIn", "vec", Standing::Type),
    ("String", "text", Standing::Type),
    ("StringIn", "text", Standing::Type),
    ("StaticStr", "text", Standing::Type),
    ("CStr", "text", Standing::Type),
    ("CString", "text", Standing::Type),
    ("Box", "boxed", Standing::Type),
    ("PointsTo", "mem", Standing::Family),
    ("Uninit", "mem", Standing::Family),
    ("UninitRange", "mem", Standing::Family),
    ("cell_ref", "mem", Standing::Function),
    ("cell_mut", "mem", Standing::Function),
    ("init", "mem", Standing::Function),
    ("take", "mem", Standing::Function),
    ("free", "mem", Standing::Function),
    ("leak", "mem", Standing::Function),
    ("swap", "mem", Standing::Function),
    ("replace", "mem", Standing::Function),
    ("as_bytes", "mem", Standing::Function),
    ("as_cells", "mem", Standing::Function),
    ("Range", "mem", Standing::Family),
    ("Cell", "mem", Standing::Family),
    ("range_at", "mem", Standing::Function),
    ("range_at_mut", "mem", Standing::Function),
    ("range_slice", "mem", Standing::Function),
    ("range_slice_mut", "mem", Standing::Function),
    ("move_range", "mem", Standing::Function),
    ("offset", "mem", Standing::Function),
    ("cast", "mem", Standing::Function),
    ("with_cell", "mem", Standing::Function),
    ("Allocator", "alloc", Standing::Trait),
    ("AllocId", "alloc", Standing::Type),
    ("System", "alloc", Standing::Type),
    ("SYS", "alloc", Standing::Value),
    ("Block", "alloc", Standing::Family),
    ("Raw", "alloc", Standing::Type),
    ("aligned_alloc", "alloc", Standing::Function),
    ("Lifetime", "lifetime", Standing::Type),
    ("Ref", "lifetime", Standing::Type),
    ("RefMut", "lifetime", Standing::Type),
    ("Lent", "lifetime", Standing::Type),
    ("Scope", "lifetime", Standing::Trait),
    ("Alive", "lifetime", Standing::Family),
    ("Dead", "lifetime", Standing::Family),
    ("Iterator", "iter", Standing::Trait),
    ("Iterate", "iter", Standing::Trait),
    ("IterateMut", "iter", Standing::Trait),
    ("Consume", "iter", Standing::Trait),
    ("unreachable", "ops", Standing::Function),
    ("Deref", "ops", Standing::Trait),
    ("DerefMut", "ops", Standing::Trait),
    ("Hash", "hash", Standing::Trait),
    ("Debug", "fmt", Standing::Trait),
    ("ModelOf", "logical", Standing::Trait),
    ("False", "logical", Standing::Family),
    ("sym", "logical", Standing::Function),
    ("trans", "logical", Standing::Function),
    ("congr", "logical", Standing::Function),
    ("subst", "logical", Standing::Function),
    ("Token", "perm", Standing::Type),
    ("Resource", "perm", Standing::Trait),
];

/// The entry of a table of `std`'s names with a name and a module.
pub fn find_in(table: &[(&str, &str, Standing)], module: &str, name: &str) -> Option<usize> {
    table
        .iter()
        .position(|(n, m, _)| *n == name && *m == module)
}

/// The entry of a table of `std`'s names with a name, in any module.
pub fn find(table: &[(&str, &str, Standing)], name: &str) -> Option<usize> {
    table.iter().position(|(n, _, _)| *n == name)
}
