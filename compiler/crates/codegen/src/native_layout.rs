use crate::Result;
use proverb_erase::{Operand, Program, Static, Type, TypeId};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub size: u32,
    pub align: u32,
    pub fields: Vec<u32>,
    pub variants: Vec<Vec<u32>>,
    /// The variant stored as the null pointer, of an enum that is stored
    /// as the pointer its other variant holds (`Program::nullable`).
    pub null: Option<usize>,
}
/// The address of a value with no bytes: not null, since a pointer never
/// is (`types.ptr`), and a multiple of every alignment. Nothing is stored
/// there.
pub fn no_bytes_address(p: &Program) -> u64 {
    1 << (p.pointer_bits() - 1)
}
pub fn align(size: u32, alignment: u32) -> Result<u32> {
    size.checked_add(alignment - 1)
        .map(|n| n & !(alignment - 1))
        .filter(|n| *n <= i32::MAX as u32)
        .ok_or_else(|| "native layout exceeds the supported object size".into())
}
impl Layout {
    /// A value as large as it is aligned.
    fn scalar(size: u32) -> Self {
        Self::aligned(size, size)
    }
    fn aligned(size: u32, align: u32) -> Self {
        Self {
            size,
            align,
            fields: vec![],
            variants: vec![],
            null: None,
        }
    }
}
/// Internal layout matches the current C representation for explicit runtime
/// bindings. Only qualified extern types make a public C-layout promise.
/// Pointers, function addresses and a slice's length are as wide as the
/// program's target's pointers (`Program::pointer_bits`), and the other
/// scalars are aligned as its C compiler aligns them (`Program::scalar_align`).
pub fn layouts(p: &Program) -> Result<Vec<Layout>> {
    let mut out = vec![None; p.types.len()];
    for i in 0..p.types.len() {
        layout_for(TypeId(i), p, &mut out)?;
    }
    Ok(out.into_iter().map(Option::unwrap).collect())
}

/// Dense for a complete AOT unit, sparse for selected image data.
pub(crate) trait LayoutCache {
    fn lookup(&self, ty: TypeId) -> Option<&Layout>;
    fn record(&mut self, ty: TypeId, layout: Layout);
}

/// A part of a static's first bytes.
pub enum StaticPart<'s> {
    Scalar(TypeId, &'s Operand),
    /// The variant of an enum that stores one.
    Tag(u32),
}

/// Give `visit` each part of the first bytes of `s` and its offset, in
/// order. The bytes between them, and those of a union's variant without a
/// value, are unwritten: a backend may store zeros there.
pub fn static_parts<'l, 's>(
    p: &Program,
    s: &'s Static,
    layout: impl Fn(TypeId) -> Option<&'l Layout>,
    visit: impl FnMut(u32, StaticPart<'s>) -> Result<()>,
) -> Result<()> {
    StaticWalk {
        p,
        layout,
        visit,
        scalars: s.init.iter(),
        variants: s.variants.iter(),
    }
    .value(0, s.ty)
}

struct StaticWalk<'p, 's, L, V> {
    p: &'p Program,
    layout: L,
    visit: V,
    scalars: std::slice::Iter<'s, Operand>,
    variants: std::slice::Iter<'s, usize>,
}

impl<'l, 's, L, V> StaticWalk<'_, 's, L, V>
where
    L: Fn(TypeId) -> Option<&'l Layout>,
    V: FnMut(u32, StaticPart<'s>) -> Result<()>,
{
    fn value(&mut self, at: u32, t: TypeId) -> Result<()> {
        const MISSING: &str = "missing native static layout";
        const SHORT: &str = "a static initializer is shorter than its type";
        let p = self.p;
        match p.types[t.0] {
            Type::Array(element, n) => {
                let size = (self.layout)(element).ok_or(MISSING)?.size;
                // The array's layout has shown that its size fits.
                for i in 0..n as u32 {
                    self.value(at + i * size, element)?;
                }
            }
            Type::Struct(id) => {
                let offsets = &(self.layout)(t).ok_or(MISSING)?.fields;
                for (field, offset) in p.structs[id].fields.iter().zip(offsets) {
                    self.value(at + offset, field.ty)?;
                }
            }
            Type::Enum(id) => {
                let v = *self.variants.next().ok_or(SHORT)?;
                let layout = (self.layout)(t).ok_or(MISSING)?;
                if !p.enums[id].untagged && layout.null.is_none() {
                    (self.visit)(at, StaticPart::Tag(v as u32))?;
                }
                for (field, offset) in p.enums[id].variants[v]
                    .fields
                    .iter()
                    .zip(&layout.variants[v])
                {
                    self.value(at + offset, *field)?;
                }
            }
            _ => {
                let scalar = self.scalars.next().ok_or(SHORT)?;
                (self.visit)(at, StaticPart::Scalar(t, scalar))?;
            }
        }
        Ok(())
    }
}

impl LayoutCache for Vec<Option<Layout>> {
    fn lookup(&self, ty: TypeId) -> Option<&Layout> {
        self[ty.0].as_ref()
    }
    fn record(&mut self, ty: TypeId, layout: Layout) {
        self[ty.0] = Some(layout);
    }
}

pub(crate) type SelectedLayouts = std::collections::HashMap<TypeId, Layout>;

impl LayoutCache for SelectedLayouts {
    fn lookup(&self, ty: TypeId) -> Option<&Layout> {
        self.get(&ty)
    }
    fn record(&mut self, ty: TypeId, layout: Layout) {
        self.insert(ty, layout);
    }
}

/// Reuse exactly the AOT layout algorithm for a subset of a verified
/// program. No layout work for unrelated types is required.
pub(crate) fn layout_for(t: TypeId, p: &Program, out: &mut impl LayoutCache) -> Result<()> {
    fn tuple(
        ts: impl Iterator<Item = TypeId>,
        p: &Program,
        out: &mut impl LayoutCache,
    ) -> Result<Layout> {
        let mut l = Layout::scalar(1);
        l.size = 0;
        for t in ts {
            layout_for(t, p, out)?;
            let f = out.lookup(t).unwrap();
            l.size = align(l.size, f.align)?;
            l.fields.push(l.size);
            l.size = l.size.checked_add(f.size).ok_or("native layout overflow")?;
            l.align = l.align.max(f.align);
        }
        l.size = align(l.size, l.align)?;
        Ok(l)
    }

    if out.lookup(t).is_some() {
        return Ok(());
    }
    let word = p.pointer_bits() / 8;
    let l = match p.types[t.0] {
        Type::U32 => Layout::scalar(4),
        Type::Integer { bits, .. } => Layout::aligned(bits / 8, p.scalar_align().int(bits)),
        Type::Bool => Layout::scalar(1),
        Type::Char => Layout::scalar(4),
        Type::Float(w) => Layout::aligned(w / 8, p.scalar_align().float(w)),
        Type::Unit => Layout {
            size: 0,
            ..Layout::scalar(1)
        },
        Type::Pointer(_) | Type::FnPtr(..) => Layout::scalar(word),
        Type::Array(t, n) => {
            layout_for(t, p, out)?;
            let element = out.lookup(t).unwrap();
            let size = u64::from(element.size)
                .checked_mul(n)
                .filter(|n| *n <= i32::MAX as u64)
                .ok_or("native array exceeds supported object size")? as u32;
            Layout {
                size,
                ..Layout::scalar(if size == 0 { 1 } else { element.align })
            }
        }
        // a pointer, then a `usize` length
        Type::Slice(_) => Layout {
            size: 2 * word,
            fields: vec![0, word],
            ..Layout::scalar(word)
        },
        Type::Struct(s) => {
            let s = &p.structs[s];
            let mut l = tuple(s.fields.iter().map(|f| f.ty), p, out)?;
            if let Some(declared) = s.align
                && l.size != 0
            {
                let declared = u32::try_from(declared)
                    .map_err(|_| "a declared alignment exceeds the supported object size")?;
                l.align = l.align.max(declared);
                l.size = align(l.size, l.align)?;
            }
            l
        }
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
            if let Some(n) = p.nullable(e) {
                // The pointer alone, at offset 0: no field beside it has
                // bytes.
                (l.size, l.align) = (word, word);
                l.null = Some(n.null);
            } else if p.enums[e].untagged {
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
    out.record(t, l);
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use proverb_erase::{Enum, Field, Linkage, Struct, Variant};

    #[test]
    fn sparse_layouts_follow_only_dependencies_and_match_dense_offsets() {
        let mut p = Program {
            types: vec![Type::Bool; 10_000],
            structs: vec![Struct {
                name: "Pair".into(),
                linkage: Linkage::Internal,
                copy: true,
                discard: true,
                has_erased_fields: false,
                align: None,
                shared_writes: false,
                fields: vec![
                    Field {
                        name: "flag".into(),
                        ty: TypeId(0),
                    },
                    Field {
                        name: "items".into(),
                        ty: TypeId(9_998),
                    },
                ],
            }],
            ..Program::default()
        };
        p.types[9_997] = Type::U32;
        p.types[9_998] = Type::Array(TypeId(9_997), 3);
        p.types[9_999] = Type::Struct(0);
        let dense = layouts(&p).unwrap();
        let mut selected = SelectedLayouts::new();
        layout_for(TypeId(9_999), &p, &mut selected).unwrap();
        assert_eq!(selected.len(), 4);
        for (ty, actual) in selected {
            let expected = &dense[ty.0];
            assert_eq!(actual.size, expected.size);
            assert_eq!(actual.align, expected.align);
            assert_eq!(actual.fields, expected.fields);
            assert_eq!(actual.variants, expected.variants);
        }
    }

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
                align: None,
                shared_writes: false,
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
                target: Some(Target::new(width, Endian::Little)),
                types: vec![Type::U32, Type::Pointer(TypeId(0)), Type::Slice(TypeId(0))],
                ..Program::default()
            };
            let l = layouts(&p).unwrap();
            assert_eq!((l[1].size, l[1].align), (word, word));
            assert_eq!((l[2].size, l[2].align), (2 * word, word));
            assert_eq!(l[2].fields, [0, word]);
        }
    }

    #[test]
    fn an_enum_around_one_pointer_stores_only_the_pointer() {
        const UNIT: TypeId = TypeId(0);
        const WORD: TypeId = TypeId(1);
        const PTR: TypeId = TypeId(2);
        const WRAPPED: TypeId = TypeId(3);
        const PAIR: TypeId = TypeId(4);
        const ENUM: TypeId = TypeId(5);
        let structure = |fields: &[TypeId]| Struct {
            name: String::new(),
            linkage: Linkage::Internal,
            copy: true,
            discard: true,
            has_erased_fields: false,
            align: None,
            shared_writes: false,
            fields: fields
                .iter()
                .map(|&ty| Field {
                    name: String::new(),
                    ty,
                })
                .collect(),
        };
        let layout = |untagged, variants: &[&[TypeId]]| {
            let p = Program {
                types: vec![
                    Type::Unit,
                    Type::U32,
                    Type::Pointer(WORD),
                    Type::Struct(0),
                    Type::Struct(1),
                    Type::Enum(0),
                ],
                structs: vec![structure(&[UNIT, PTR, UNIT]), structure(&[PTR, WORD])],
                enums: vec![Enum {
                    name: String::new(),
                    linkage: Linkage::Internal,
                    variants: variants
                        .iter()
                        .map(|fields| Variant {
                            name: String::new(),
                            fields: fields.to_vec(),
                        })
                        .collect(),
                    untagged,
                }],
                ..Program::default()
            };
            let l = layouts(&p).unwrap().swap_remove(ENUM.0);
            (l.size, l.null)
        };
        let word = Program::default().pointer_bits() / 8;
        for (variants, null) in [
            ([&[][..], &[PTR][..]], 0),
            ([&[PTR], &[]], 1),
            ([&[UNIT], &[WRAPPED]], 0),
            ([&[], &[UNIT, PTR, UNIT]], 0),
        ] {
            assert_eq!(layout(false, &variants), (word, Some(null)));
        }
        // A tag beside the payload: nothing in it says which variant it is.
        assert_eq!(layout(false, &[&[], &[PAIR]]), (3 * word, None));
        assert_eq!(layout(false, &[&[], &[PTR, WORD]]), (3 * word, None));
        assert_eq!(layout(false, &[&[], &[WORD]]), (8, None));
        assert_eq!(layout(false, &[&[PTR], &[PTR]]), (2 * word, None));
        assert_eq!(layout(false, &[&[], &[], &[PTR]]), (2 * word, None));
        assert_eq!(layout(false, &[&[], &[]]), (4, None));
        // A union has no variant to tell.
        assert_eq!(layout(true, &[&[], &[PTR]]), (word, None));
    }
}
