use crate::Result;
use proverb_erase::{Program, Type, TypeId};

/// Upper bound for aggregate copies and zeroing guaranteed to be
/// inline by the native unit backend. Larger values may need libcalls.
pub const MAX_INLINE_BYTES: u32 = 16;

#[derive(Clone, Debug)]
pub struct Layout {
    pub size: u32,
    pub align: u32,
    pub fields: Vec<u32>,
    pub variants: Vec<Vec<u32>>,
}
pub fn align(size: u32, alignment: u32) -> Result<u32> {
    size.checked_add(alignment - 1)
        .map(|n| n & !(alignment - 1))
        .filter(|n| *n <= i32::MAX as u32)
        .ok_or_else(|| "native layout exceeds the supported object size".into())
}
impl Layout {
    fn scalar(size: u32) -> Self {
        Self {
            size,
            align: size,
            fields: vec![],
            variants: vec![],
        }
    }
}
/// Internal layout matches the current C representation for explicit runtime
/// bindings. Only qualified extern types make a public C-layout promise.
/// Pointers, function addresses and a slice's length are as wide as the
/// program's target's pointers (`Program::pointer_bits`).
pub fn layouts(p: &Program) -> Result<Vec<Layout>> {
    let mut out = vec![None; p.types.len()];
    for i in 0..p.types.len() {
        layout_for(TypeId(i), p, &mut out)?;
    }
    Ok(out.into_iter().map(Option::unwrap).collect())
}

/// Reuse exactly the AOT layout algorithm for a subset of a verified
/// program. No layout work for unrelated types is required.
pub(crate) fn layout_for(t: TypeId, p: &Program, out: &mut [Option<Layout>]) -> Result<()> {
    fn tuple(
        ts: impl Iterator<Item = TypeId>,
        p: &Program,
        out: &mut [Option<Layout>],
    ) -> Result<Layout> {
        let mut l = Layout::scalar(1);
        l.size = 0;
        for t in ts {
            layout_for(t, p, out)?;
            let f = out[t.0].as_ref().unwrap();
            l.size = align(l.size, f.align)?;
            l.fields.push(l.size);
            l.size = l.size.checked_add(f.size).ok_or("native layout overflow")?;
            l.align = l.align.max(f.align);
        }
        l.size = align(l.size, l.align)?;
        Ok(l)
    }

    if out[t.0].is_some() {
        return Ok(());
    }
    let word = p.pointer_bits() / 8;
    let l = match p.types[t.0] {
        Type::U32 => Layout::scalar(4),
        Type::Integer { bits, .. } => Layout::scalar(bits / 8),
        Type::Bool => Layout::scalar(1),
        Type::Char => Layout::scalar(4),
        Type::Float(w) => Layout::scalar(w / 8),
        Type::Unit => Layout {
            size: 0,
            ..Layout::scalar(1)
        },
        Type::Pointer(_) | Type::FnPtr(..) => Layout::scalar(word),
        Type::Array(t, n) => {
            layout_for(t, p, out)?;
            let element = out[t.0].as_ref().unwrap();
            let size = u64::from(element.size)
                .checked_mul(n)
                .filter(|n| *n <= i32::MAX as u64)
                .ok_or("native array exceeds supported object size")? as u32;
            Layout {
                size,
                align: if size == 0 { 1 } else { element.align },
                fields: vec![],
                variants: vec![],
            }
        }
        // a pointer, then a `usize` length
        Type::Slice(_) => Layout {
            size: 2 * word,
            align: word,
            fields: vec![0, word],
            variants: vec![],
        },
        Type::Struct(s) => tuple(p.structs[s].fields.iter().map(|f| f.ty), p, out)?,
        Type::Enum(e) => {
            let mut l = Layout::scalar(4);
            let mut union_size = 0;
            let mut union_align = 1;
            for v in &p.enums[e].variants {
                let v = tuple(v.fields.iter().copied(), p, out)?;
                union_align = union_align.max(v.align);
                union_size = union_size.max(v.size);
                l.variants.push(v.fields);
            }
            if p.enums[e].untagged {
                // A union stores no tag (`types.union`): its payloads
                // start at 0.
                l.align = union_align;
                l.size = align(union_size, union_align)?;
            } else if union_size != 0 {
                let payload = align(4, union_align)?;
                l.align = l.align.max(union_align);
                l.size = align(
                    payload
                        .checked_add(union_size)
                        .ok_or("native layout overflow")?,
                    l.align,
                )?;
                for v in &mut l.variants {
                    for field in v {
                        *field += payload;
                    }
                }
            }
            l
        }
    };
    out[t.0] = Some(l);
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use proverb_erase::{Field, Linkage, Struct};

    #[test]
    fn oversized_native_arrays_are_rejected_before_lowering() {
        let p = Program {
            types: vec![Type::U32, Type::Array(TypeId(0), 1 << 30)],
            ..Program::default()
        };
        assert_eq!(
            layouts(&p).unwrap_err(),
            "native array exceeds supported object size"
        );
    }

    #[test]
    fn zero_sized_fields_and_arrays_have_no_payload_or_alignment_cost() {
        let p = Program {
            types: vec![
                Type::Unit,
                Type::U32,
                Type::Array(TypeId(0), 32),
                Type::Array(TypeId(1), 0),
                Type::Struct(0),
            ],
            structs: vec![Struct {
                name: "Mixed".into(),
                linkage: Linkage::Internal,
                copy: true,
                discard: true,
                has_erased_fields: false,
                fields: [0, 2, 1, 3]
                    .into_iter()
                    .enumerate()
                    .map(|(i, t)| Field {
                        name: format!("f{i}"),
                        ty: TypeId(t),
                    })
                    .collect(),
            }],
            ..Program::default()
        };
        let l = layouts(&p).unwrap();
        for id in [0, 2, 3] {
            assert_eq!((l[id].size, l[id].align), (0, 1));
        }
        assert_eq!((l[4].size, l[4].align), (4, 4));
        assert_eq!(l[4].fields, [0, 0, 0, 4]);
    }

    #[test]
    fn pointers_and_slices_take_the_targets_pointer_width() {
        use proverb_target::{Endian, PointerWidth, Target};
        for (width, word) in [(PointerWidth::W32, 4), (PointerWidth::W64, 8)] {
            let p = Program {
                target: Some(Target {
                    pointer_width: width,
                    endian: Endian::Little,
                }),
                types: vec![Type::U32, Type::Pointer(TypeId(0)), Type::Slice(TypeId(0))],
                ..Program::default()
            };
            let l = layouts(&p).unwrap();
            assert_eq!((l[1].size, l[1].align), (word, word));
            assert_eq!((l[2].size, l[2].align), (2 * word, word));
            assert_eq!(l[2].fields, [0, word]);
        }
    }
}
