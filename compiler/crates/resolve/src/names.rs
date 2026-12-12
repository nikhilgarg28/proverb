//! The names of the standard library that the compiler knows by name.
//!
//! `PRELUDE` is the table of `mod.prelude`: the names usable in every file
//! without an import, each with the module of `std` that declares it.
//! `cargo xtask check` compares it with the specification's table.
//!
//! `BUILTIN` is what `mod.std.builtin` declares by rule, with no source:
//! the primitive types in `std::prim`, and the names of `std::mem`,
//! `std::marker` and `std::logical` that no source can declare.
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
    /// a type whose name is also its constructor and pattern, as a tuple
    /// struct's is: `Any` (`gen.any.construct`)
    TypeAndConstructor,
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
    ("Copy", "marker"),
    ("Discard", "marker"),
    ("Drop", "marker"),
    ("Logical", "marker"),
    ("Closed", "marker"),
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
    ("Abort", "perm"),
    ("Heap", "perm"),
    ("Globals", "perm"),
    (ANY.0, ANY.1),
    (SOME.0, SOME.1),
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
    ("Copy", "marker", Standing::Trait),
    ("Discard", "marker", Standing::Trait),
    ("Logical", "marker", Standing::Trait),
    ("Nat", "logical", Standing::Type),
    ("Int", "logical", Standing::Type),
    ("Set", "logical", Standing::Type),
    ("Prop", "logical", Standing::Type),
    ("Snap", "logical", Standing::Type),
    ("Held", "logical", Standing::Type),
    ("model", "logical", Standing::Function),
    ("snap", "logical", Standing::Function),
    ("final", "logical", Standing::Function),
    ("Abort", "perm", Standing::Family),
    ("Heap", "perm", Standing::Family),
    ("Globals", "perm", Standing::Family),
    // the trait value type former (`gen.any.type`, `syntax.any.type`)
    (ANY.0, ANY.1, Standing::TypeAndConstructor),
    // the class of closed types and values (`gen.any.closed`)
    ("Closed", "marker", Standing::Trait),
    // the static trait value type former (`gen.some.type`): a type only;
    // `Option`'s variant `Some` is in the namespace of values
    (SOME.0, SOME.1, Standing::Type),
];

/// The trait value type former and the module of `std` that declares it.
pub const ANY: (&str, &str) = ("Any", "any");

/// The static trait value type former and the module of `std` that
/// declares it.
pub const SOME: (&str, &str) = ("Some", "any");

/// Provisional: a name the design places in a module of `std`, the module,
/// and what it is.
pub const PLANNED: &[(&str, &str, Standing)] = &[
    // `Seq` is ordinary library code (RFC 0020), not yet written.
    ("Seq", "logical", Standing::Type),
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
    ("System", "alloc", Standing::Type),
    ("SYS", "alloc", Standing::Value),
    ("Block", "alloc", Standing::Family),
    ("Raw", "alloc", Standing::Type),
    ("aligned_alloc", "alloc", Standing::Function),
    ("Lent", "lifetime", Standing::Type),
    ("Scope", "lifetime", Standing::Trait),
    ("Iterate", "iter", Standing::Trait),
    ("IterateMut", "iter", Standing::Trait),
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
