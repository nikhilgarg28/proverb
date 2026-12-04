//! The source of the standard library (`mod.std`), as the compiler was
//! built with it: every `.prvb` file under `std/`, with its path from
//! there, in the order of the paths.

include!(concat!(env!("OUT_DIR"), "/files.rs"));

mod integer;
pub use integer::integer_instance;
const INTEGER_TEMPLATE: &str = include_str!("../../../../std/prim/int.template");

/// Target specialization preserves source file/declaration names.
/// Size-typed declarations stay nominal; native byte contracts follow endian.
pub fn specialize(files: &mut [(String, String)], target: proverb_target::Target) {
    use proverb_target::{Endian, PointerWidth};
    if target.pointer_width == PointerWidth::W64 && target.endian == Endian::Little {
        return;
    }
    for (path, source) in files {
        let Some(name) = path
            .strip_prefix("prim/")
            .and_then(|s| s.strip_suffix(".prvb"))
        else {
            continue;
        };
        let signed = name.starts_with('i');
        let sized = matches!(name, "usize" | "isize");
        if target.endian == Endian::Little && !sized {
            continue;
        }
        let width = if sized {
            target.pointer_width.bits()
        } else {
            let Some(w) = name
                .get(1..)
                .and_then(|s| s.parse::<u32>().ok())
                .filter(|w| [8, 16, 32, 64, 128].contains(w))
            else {
                continue;
            };
            w
        };
        // Supplied replacements keep their own declarations. Only the exact
        // generated source shipped with this compiler is specialized.
        if FILES.iter().any(|(p, s)| *p == path && *s == source) {
            *source = integer::integer_for_target(
                INTEGER_TEMPLATE,
                name,
                width,
                signed,
                target.endian == Endian::Little,
            );
        }
    }
}
