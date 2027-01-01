//! What the parts of Proverb's `std` are in Rust.
//!
//! `std` follows Rust's names, so most of this is a list of what may be
//! used. Everything here is trusted: that Rust's version does what the
//! contract of Proverb's version says.

use proverb_typed::PrimOp;

/// The Rust path of a type of `std`.
pub fn std_type(path: &str) -> Option<&'static str> {
    Some(match path {
        "std::option::Option" => "Option",
        "std::result::Result" => "Result",
        "std::cmp::Ordering" => "std::cmp::Ordering",
        "std::range::Range" => "std::ops::Range",
        "leveldb::table::filter_block::filter_policy" => "FilterPolicy",
        "leveldb::table::filter_block::cxx_string" => "CxxString",
        "leveldb::db::write_batch::batch_handler" => "BatchHandler",
        "leveldb::db::log_writer::log_sink" => "LogSink",
        "std::vec::Vec" => "Vec",
        "std::boxed::Box" => "Box",
        "std::test::TestFailure" => "proverb_support::TestFailure",
        "std::range::RangeInclusive" => "std::ops::RangeInclusive",
        _ => return None,
    })
}

/// A trait of `std`: its Rust path, and those of its members Rust has too.
pub enum StdTrait {
    /// It says something only to proofs, or to the compiler.
    Ghost,
    Rust(&'static str, &'static [&'static str]),
}

pub fn std_trait(path: &str) -> Option<StdTrait> {
    use StdTrait::*;
    if path.starts_with("std::logical::")
        || matches!(path, "std::ops::Assurance" | "std::alloc::Allocator")
        || path.starts_with("std::perm::")
    {
        return Some(Ghost);
    }
    Some(match path {
        "std::cmp::PartialEq" => Rust("PartialEq", &["eq", "ne"]),
        "std::cmp::Eq" => Rust("Eq", &[]),
        "std::cmp::PartialOrd" => Rust("PartialOrd", &["partial_cmp", "lt", "le", "gt", "ge"]),
        "std::cmp::Ord" => Rust("Ord", &["cmp"]),
        "std::clone::Clone" => Rust("Clone", &["clone"]),
        "std::marker::Drop" => Rust("Drop", &["drop"]),
        "std::iter::Iterator" => Rust("Iterator", &["next", "size_hint", "Item"]),
        "std::iter::IntoIterator" | "std::iter::Consume" => {
            Rust("IntoIterator", &["into_iter", "Item", "IntoIter"])
        }
        "std::ops::Add" => Rust("std::ops::Add", &["add", "Output"]),
        "std::ops::Sub" => Rust("std::ops::Sub", &["sub", "Output"]),
        "std::ops::Mul" => Rust("std::ops::Mul", &["mul", "Output"]),
        "std::ops::Div" => Rust("std::ops::Div", &["div", "Output"]),
        "std::ops::Rem" => Rust("std::ops::Rem", &["rem", "Output"]),
        "std::ops::Neg" => Rust("std::ops::Neg", &["neg", "Output"]),
        "std::ops::Not" => Rust("std::ops::Not", &["not", "Output"]),
        "std::ops::BitAnd" => Rust("std::ops::BitAnd", &["bitand", "Output"]),
        "std::ops::BitOr" => Rust("std::ops::BitOr", &["bitor", "Output"]),
        "std::ops::BitXor" => Rust("std::ops::BitXor", &["bitxor", "Output"]),
        "std::ops::Shl" => Rust("std::ops::Shl", &["shl", "Output"]),
        "std::ops::Shr" => Rust("std::ops::Shr", &["shr", "Output"]),
        "std::ops::Index" => Rust("std::ops::Index", &["index", "Output"]),
        "std::ops::IndexMut" => Rust("std::ops::IndexMut", &["index_mut"]),
        "std::ops::Deref" => Rust("std::ops::Deref", &["deref", "Target"]),
        "std::ops::DerefMut" => Rust("std::ops::DerefMut", &["deref_mut"]),
        _ => return None,
    })
}

/// How a function of `std` is written in Rust.
pub enum StdFn {
    /// `receiver.name(rest)`
    Method(&'static str),
    /// `a op b`
    Operator(&'static str),
    /// `a op= b`
    Assign(&'static str),
    /// `path(args)`
    Path(&'static str),
    /// `Type::name(arg)`, the type the result's
    Associated(&'static str),
    /// `x as T`, which drops the high bits.
    Truncate,
    /// `unreachable!()`: its argument is a proof that it is not called.
    Unreachable,
    Assert,
    Abort,
    /// `receiver.name(rest)`, a method of a trait in the support crate.
    Support(&'static str, &'static str),
    /// `*receiver`
    Through,
    /// `receiver[index]`
    Element,
    /// A raw operation to reject until there is a checked adapter.
    Unsafe(&'static str),
    /// `Result::or_abort`: a failed allocation ends a Rust program by itself.
    OrAbort,
    /// `Option::get`: the value inside, as a place.
    Inside,
}

/// The methods of the integers that mean the same in Rust.
const INTEGER: &[&str] = &[
    "wrapping_add",
    "wrapping_sub",
    "wrapping_mul",
    "wrapping_neg",
    "wrapping_shl",
    "wrapping_shr",
    "wrapping_pow",
    "checked_add",
    "checked_sub",
    "checked_mul",
    "checked_neg",
    "checked_shl",
    "checked_shr",
    "checked_pow",
    "overflowing_add",
    "overflowing_sub",
    "overflowing_mul",
    "overflowing_neg",
    "overflowing_shl",
    "overflowing_shr",
    "overflowing_pow",
    "saturating_add",
    "saturating_sub",
    "saturating_mul",
    "saturating_neg",
    "saturating_pow",
    "rotate_left",
    "rotate_right",
    "leading_zeros",
    "trailing_zeros",
    "count_ones",
    "count_zeros",
    "swap_bytes",
    "to_le_bytes",
    "to_be_bytes",
    "to_ne_bytes",
    "cast_signed",
    "cast_unsigned",
    "pow",
];

/// The methods of `Iterator` that Rust has under the same name.
const ITERATOR: &[&str] = &[
    "next",
    "count",
    "map",
    "take",
    "skip",
    "fuse",
    "filter",
    "fold",
    "filter_map",
    "map_while",
    "take_while",
    "skip_while",
    "step_by",
    "last",
    "reduce",
    "for_each",
    "chain",
    "zip",
    "enumerate",
    "collect",
    "partition",
    "scan",
    "flat_map",
    "size_hint",
    "nth",
    "all",
    "any",
    "find",
    "find_map",
    "position",
    "sum",
    "product",
    "min",
    "max",
    "peekable",
    "inspect",
    "cycle",
    "rev",
    "flatten",
    "copied",
    "cloned",
    "by_ref",
];

pub fn std_fn(path: &str) -> Option<StdFn> {
    use StdFn::*;
    let (owner, name) = path.rsplit_once("::")?;
    if owner.starts_with("std::prim::impl#") {
        if let Some(from) = ["from_le_bytes", "from_be_bytes", "from_ne_bytes"]
            .iter()
            .find(|&&m| m == name)
        {
            return Some(Associated(from));
        }
        return INTEGER.iter().find(|&&m| m == name).map(|m| Method(m));
    }
    Some(match (owner, name) {
        ("std::ops", "unreachable") => Unreachable,
        ("std::ops", "assert") => Assert,
        ("std::ops", "abort") => Abort,
        ("std::ops::Truncate", "truncate") => Truncate,
        ("std::mem", "replace") => Path("std::mem::replace"),
        ("std::mem", "swap") => Path("std::mem::swap"),
        ("std::vec::Vec", "new") => Path("Vec::new"),
        ("std::vec::Vec", "push") => Support("proverb_support::TryPush", "try_push"),
        ("std::vec::Vec", "extend_from_slice") => {
            Support("proverb_support::TryPush", "try_extend_from_slice")
        }
        ("std::vec::Vec", "at" | "at_mut") => Element,
        ("std::vec::Vec", "deinit") => Path("drop"),
        ("std::vec::Vec", m) => {
            return [
                "len",
                "capacity",
                "pop",
                "as_slice",
                "as_mut_slice",
                "clear",
            ]
            .iter()
            .find(|&&k| k == m)
            .map(|m| Method(m));
        }
        ("std::boxed::Box", "new") => Path("proverb_support::try_box"),
        ("std::boxed::Box", "into_inner" | "get" | "get_mut") => Through,
        ("std::lifetime::Ref" | "std::lifetime::RefMut", "get") => Through,
        ("std::ops::Deref", "deref") | ("std::ops::DerefMut", "deref_mut") => Through,
        ("std::ops::Index", "index") | ("std::ops::IndexMut", "index_mut") => Element,
        ("std::heap", "init") => Unsafe("write"),
        ("std::heap", "take") => Unsafe("read"),
        ("std::mem", "drop") => Path("drop"),
        ("std::mem", "size_of") => Path("size_of"),
        ("std::test", "expect") => Path("proverb_support::expect"),
        ("std::option::Option", "is_some") => Method("is_some"),
        ("std::option::Option", "is_none") => Method("is_none"),
        ("std::option::Option", "unwrap") => Method("unwrap"),
        ("std::option::Option", "get") => Inside,
        ("std::result::Result", "or_abort") => OrAbort,
        ("std::result::Result", "is_ok") => Method("is_ok"),
        ("std::result::Result", "is_err") => Method("is_err"),
        ("std::result::Result", "unwrap") => Method("unwrap"),
        ("std::cmp::PartialEq", "eq") => Operator("=="),
        ("std::cmp::PartialEq", "ne") => Operator("!="),
        ("std::cmp::PartialOrd", "lt") => Operator("<"),
        ("std::cmp::PartialOrd", "le") => Operator("<="),
        ("std::cmp::PartialOrd", "gt") => Operator(">"),
        ("std::cmp::PartialOrd", "ge") => Operator(">="),
        ("std::cmp::PartialOrd", "partial_cmp") => Method("partial_cmp"),
        ("std::cmp::Ord", "cmp") => Method("cmp"),
        ("std::clone::Clone", "clone") => Method("clone"),
        ("std::iter::Iterator", "checked_count") => {
            Support("proverb_support::CheckedCount", "checked_count")
        }
        ("std::iter::Iterator", m) => return ITERATOR.iter().find(|&&k| k == m).map(|m| Method(m)),
        ("std::iter::IntoIterator" | "std::iter::Consume", "into_iter") => Method("into_iter"),
        ("std::ops::Add", "add") => Operator("+"),
        ("std::ops::Sub", "sub") => Operator("-"),
        ("std::ops::Mul", "mul") => Operator("*"),
        ("std::ops::Div", "div") => Operator("/"),
        ("std::ops::Rem", "rem") => Operator("%"),
        ("std::ops::BitAnd", "bitand") => Operator("&"),
        ("std::ops::BitOr", "bitor") => Operator("|"),
        ("std::ops::BitXor", "bitxor") => Operator("^"),
        ("std::ops::Shl", "shl") => Operator("<<"),
        ("std::ops::Shr", "shr") => Operator(">>"),
        ("std::ops::AddAssign", "add_assign") => Assign("+="),
        ("std::ops::SubAssign", "sub_assign") => Assign("-="),
        ("std::ops::MulAssign", "mul_assign") => Assign("*="),
        _ => return None,
    })
}

pub fn operator(op: PrimOp) -> &'static str {
    match op {
        PrimOp::Add => "+",
        PrimOp::Sub => "-",
        PrimOp::Mul => "*",
        PrimOp::Div => "/",
        PrimOp::Rem => "%",
        PrimOp::Shl => "<<",
        PrimOp::Shr => ">>",
        PrimOp::BitAnd => "&",
        PrimOp::BitOr => "|",
        PrimOp::BitXor => "^",
        PrimOp::Eq => "==",
        PrimOp::Ne => "!=",
        PrimOp::Lt => "<",
        PrimOp::Le => "<=",
        PrimOp::Gt => ">",
        PrimOp::Ge => ">=",
        PrimOp::Not => "!",
        PrimOp::Neg => "-",
    }
}

/// Words Rust reserves and Proverb does not.
pub fn ident(name: &str) -> String {
    const RUST_ONLY: &[&str] = &[
        "abstract", "async", "await", "become", "box", "do", "dyn", "final", "gen", "macro", "mod",
        "override", "priv", "ref", "try", "typeof", "unsafe", "unsized", "virtual", "yield",
        "crate", "super",
    ];
    if RUST_ONLY.contains(&name) {
        format!("r#{name}")
    } else {
        name.to_string()
    }
}
