use crate::Result;
use proverb_erase::{Operand, Program, Spare, Static, Type, TypeId};
use proverb_target::{
    Endian,
    layout::{self as rule, Rule},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub size: u32,
    pub align: u32,
    pub fields: Vec<u32>,
    pub variants: Vec<Vec<u32>>,
    /// How an enum says which variant it is. A union doesn't.
    pub tag: Option<Tag>,
    /// What an enum around the type knows of it, by the rule that proofs
    /// compute sizes with (`layout.enum`).
    pub parts: rule::Layout,
}

/// A number in an enum that says which variant it is (`layout.enum`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tag {
    /// The offset of its lowest bytes, as many as `read` says.
    pub at: u32,
    /// The offset of the other 8 bytes of a number of 16.
    high: u32,
    /// How many bytes it has: 1, 2, 4, 8 or 16. None where at most one variant
    /// can be there.
    pub bytes: u32,
    /// The variant of every number that is not in `values`. It may have a value
    /// of a field there, so only the other variants write the number.
    pub held: Option<usize>,
    /// The number of each variant that has one.
    pub values: Vec<Option<u128>>,
}

impl Tag {
    /// How many of its lowest bytes are enough to tell the variants apart. Each
    /// number of 16 bytes is near to 0 as a signed one.
    pub fn read(&self) -> u32 {
        self.bytes.min(8)
    }

    /// Where the other bytes are.
    pub fn high(&self) -> Option<u32> {
        (self.bytes == 16).then_some(self.high)
    }

    /// The lowest bytes, as many as `read` says, of the number of a variant.
    pub fn value(&self, variant: usize) -> Option<u64> {
        self.values[variant].map(|n| n as u64)
    }

    /// What to store for a variant: numbers of at most 8 bytes, each with its
    /// offset in the enum and its size.
    pub fn writes(&self, variant: usize) -> impl Iterator<Item = (u32, u32, u64)> + use<> {
        let (at, bytes, number) = (self.at, self.bytes, self.values[variant]);
        let other = self.high;
        let parts = number.into_iter().flat_map(move |n| {
            let high = (bytes == 16).then_some((other, 8, (n >> 64) as u64));
            [Some((at, bytes.min(8), n as u64)), high]
        });
        parts.flatten().filter(|(_, bytes, _)| *bytes > 0)
    }
}
/// The address of a value with no bytes: not null, since a pointer never
/// is (`types.ptr`), and a multiple of every alignment. Nothing is stored
/// there.
pub fn no_bytes_address(p: &Program) -> u64 {
    1 << (p.pointer_bits() - 1)
}
/// The most elements that the memory of one slice can hold: no object has more
/// than `isize::MAX` bytes. `None` for elements without bytes, whose number
/// only `usize` limits.
pub fn most_elements(p: &Program, layouts: &[Layout], slice: TypeId) -> Option<i64> {
    let Type::Slice(element) = p.types[slice.0] else {
        unreachable!("the length of a slice")
    };
    i64::MAX.checked_div(layouts[element.0].size.into())
}
pub fn align(size: u32, alignment: u32) -> Result<u32> {
    bounded(u128::from(size).next_multiple_of(alignment.into()))
}
impl Layout {
    /// What a part of the spare values of the type is, as `SpareOf` gives it.
    pub fn spare(&self, part: Spare) -> u64 {
        if part == Spare::Never {
            return self.parts.never.into();
        }
        let Some(s) = self.parts.spare else {
            return 0;
        };
        (match part {
            Spare::At => s.at,
            Spare::Bytes => s.bytes.into(),
            Spare::First => s.first,
            _ => s.last,
        }) as u64
    }

    /// A word of an enum without a declared tag, as `EnumOf` gives it.
    pub fn enum_word(&self, i: usize, order: Endian) -> u64 {
        use proverb_erase::{ENUM_HEADER, ENUM_PART, ENUM_RESULT};
        let tag = self.tag.as_ref().expect("an enum with a tag of its own");
        if i < ENUM_RESULT {
            // the numbers that are in use are in a row
            let first = tag.values.iter().position(Option::is_some);
            let (from, number, count) = match first {
                Some(from) if tag.bytes > 0 => {
                    let last = tag.values.iter().rposition(Option::is_some);
                    let count = last.expect("a number") - from + 1;
                    (from, tag.value(from).expect("a number"), count)
                }
                _ => (0, 0, 0),
            };
            let spare = |part| self.spare(part);
            return match i {
                0 => self.size.into(),
                1 => self.align.into(),
                2..7 => spare(Spare::ALL[i - 2]),
                // where the whole number starts
                7 => match tag.high() {
                    Some(high) => tag.at.min(high).into(),
                    None => tag.at.into(),
                },
                8 => tag.bytes.into(),
                9 => match tag.bytes {
                    bytes @ ..8 => (1 << (8 * bytes)) - 1,
                    _ => u64::MAX,
                },
                10 => number,
                11 => from as u64,
                12 => count as u64,
                _ => tag.held.unwrap_or(tag.values.len()) as u64,
            };
        }
        let mut i = i - ENUM_RESULT;
        for (v, fields) in self.variants.iter().enumerate() {
            if i < ENUM_HEADER {
                let Some(n) = tag.values[v] else { return 0 };
                let (low, high) = (n as u64, (n >> 64) as u64);
                return match (i, order) {
                    (4, Endian::Little) | (5, Endian::Big) => low,
                    (4 | 5, _) => high,
                    (6, _) => tag.bytes.into(),
                    _ => 0,
                };
            }
            i -= ENUM_HEADER;
            if i < ENUM_PART * fields.len() {
                // only the offset is asked for
                return match i % ENUM_PART {
                    0 => fields[i / ENUM_PART].into(),
                    _ => 0,
                };
            }
            i -= ENUM_PART * fields.len();
        }
        unreachable!("a word after the last variant")
    }

    /// A layout by the rule, unless it is over the largest size.
    fn new(l: rule::Layout) -> Result<Self> {
        let (size, align) = (bounded(l.size())?, bounded(l.align())?);
        Ok(Self {
            size,
            align,
            fields: vec![],
            variants: vec![],
            tag: None,
            parts: l,
        })
    }

    fn with(self, tag: Tag) -> Self {
        Self {
            tag: Some(tag),
            ..self
        }
    }
}
fn bounded(bytes: u128) -> Result<u32> {
    i32::try_from(bytes)
        .map(i32::cast_unsigned)
        .map_err(|_| "native layout exceeds the supported object size".into())
}
/// One register's worth of a small value on its way between Proverb functions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Word {
    /// Where it is in the value, in bytes.
    pub at: u32,
    pub kind: WordKind,
    /// Where to cut it when it is read or written, in bytes from its start. A
    /// field that starts inside one word and ends in another has words of its
    /// own, such as the payload of `Option<(u32, u32)>`. Neither may be
    /// accessed across a cut of the other, or LLVM keeps both in memory. No
    /// cut goes through a number.
    pub cuts: Vec<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WordKind {
    /// One pointer, in every variant that uses the word.
    Address,
    /// Anything else, as an integer of this many bytes. Only the last word of
    /// a value is shorter than a pointer: it ends where the value does.
    Bytes(u32),
    /// Part of an array of numbers smaller than a pointer.
    Vector { lanes: u32, bytes: u32 },
}

/// The most words of a value that travels as words. A larger one goes by
/// address.
pub const MAX_WORDS: u32 = 4;

/// Every target has vector registers of this many bytes. Wider ones depend on
/// the CPU chosen for a build.
const VECTOR: u32 = 16;

/// The words of a value of this type, or `None` if it has too many. The type
/// and its layout alone decide, so that every call of a function agrees with
/// it, also one through a pointer.
pub fn words(p: &Program, layouts: &[Layout], t: TypeId) -> Option<Vec<Word>> {
    let word = p.pointer_bits() / 8;
    let size = layouts[t.0].size;
    if size > MAX_WORDS * word {
        return None;
    }
    let (mut parts, mut fields) = (vec![], vec![]);
    scalars(p, layouts, t, 0, &mut parts, &mut fields);
    // Code that computes on a whole array uses vector registers. Taking the
    // elements out of integers and putting them back costs more than memory.
    if size > word
        && is_array(p, layouts, t)
        && let [Part { size: bytes, .. }, ..] = parts[..]
        && bytes < word
        && parts.iter().all(|part| part.size == bytes && !part.pointer)
        && parts.len() as u32 * bytes == size
    {
        let vector = |at| Word {
            at,
            kind: WordKind::Vector {
                lanes: VECTOR.min(size - at) / bytes,
                bytes,
            },
            cuts: vec![],
        };
        return Some((0..size).step_by(VECTOR as usize).map(vector).collect());
    }
    Some(
        (0..size.div_ceil(word))
            .map(|i| {
                let (at, end) = (i * word, size.min((i + 1) * word));
                let mut inside = parts
                    .iter()
                    .filter(|part| part.at < end && at < part.at + part.size)
                    .peekable();
                let address =
                    inside.peek().is_some() && inside.all(|part| part.pointer && part.at == at);
                let kind = if address {
                    WordKind::Address
                } else {
                    WordKind::Bytes(end - at)
                };
                // Where the words of a field start or end inside this one.
                let mut cuts: Vec<u32> = fields
                    .iter()
                    .filter(|(from, to)| from / word != (to - 1) / word)
                    .filter(|(from, to)| *from < end && at < *to)
                    .map(|(from, _)| from % word)
                    .filter(|cut| (1..end - at).contains(cut))
                    .filter(|cut| {
                        let cut = at + cut;
                        parts.iter().all(|p| cut <= p.at || p.at + p.size <= cut)
                    })
                    .collect();
                cuts.sort_unstable();
                cuts.dedup();
                Word { at, kind, cuts }
            })
            .collect(),
    )
}

/// Whether this is an array, or a struct with nothing else in it.
fn is_array(p: &Program, layouts: &[Layout], t: TypeId) -> bool {
    match p.types[t.0] {
        Type::Array(..) => true,
        Type::Struct(s) => {
            let mut fields = p.structs[s].fields.iter().map(|f| f.ty);
            let size = layouts[t.0].size;
            fields.any(|f| layouts[f.0].size == size && is_array(p, layouts, f))
        }
        _ => false,
    }
}

/// A number or pointer inside a value, and where it is stored.
struct Part {
    at: u32,
    size: u32,
    pointer: bool,
}

/// Those of every variant of an enum, so that they may share bytes, and where
/// each value with fields, or the fields of a variant, starts and ends.
fn scalars(
    p: &Program,
    layouts: &[Layout],
    t: TypeId,
    at: u32,
    out: &mut Vec<Part>,
    whole: &mut Vec<(u32, u32)>,
) {
    let Layout {
        size,
        fields,
        variants,
        tag,
        ..
    } = &layouts[t.0];
    if *size == 0 {
        return;
    }
    if matches!(
        p.types[t.0],
        Type::Struct(_) | Type::Enum(_) | Type::Array(..)
    ) {
        whole.push((at, at + *size));
    }
    let mut part = |at, size, pointer| out.push(Part { at, size, pointer });
    match p.types[t.0] {
        Type::Struct(s) => {
            for (f, offset) in p.structs[s].fields.iter().zip(fields) {
                scalars(p, layouts, f.ty, at + offset, out, whole);
            }
        }
        Type::Enum(e) => {
            // A number in the place of spare values is part of the variant that
            // holds them: null is an address too.
            if let Some(tag) = tag.as_ref().filter(|tag| tag.held.is_none()) {
                part(at + tag.at, tag.read(), false);
                if let Some(high) = tag.high() {
                    part(at + high, 8, false);
                }
            }
            for (v, offsets) in p.enums[e].variants.iter().zip(variants) {
                // LLVM clears the fields together where the tag is set apart.
                if let Some(first) = offsets.iter().min() {
                    whole.push((at + first, at + size));
                }
                for (&f, offset) in v.fields.iter().zip(offsets) {
                    scalars(p, layouts, f, at + offset, out, whole);
                }
            }
        }
        Type::Array(element, n) => {
            for i in 0..n as u32 {
                scalars(
                    p,
                    layouts,
                    element,
                    at + i * layouts[element.0].size,
                    out,
                    whole,
                );
            }
        }
        Type::Slice(_) => {
            part(at, fields[1], true);
            part(at + fields[1], size - fields[1], false);
        }
        Type::Pointer(_) | Type::FnPtr(..) | Type::ForeignFn => part(at, *size, true),
        _ => part(at, *size, false),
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
    /// The address of a static.
    Address(usize),
    /// The length of a slice, a `usize`.
    Length(&'s Operand),
    /// A number that says which variant of an enum it is.
    Tag {
        value: u64,
        bytes: usize,
    },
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
                for (offset, bytes, value) in layout.tag.iter().flat_map(|tag| tag.writes(v)) {
                    let bytes = bytes as usize;
                    (self.visit)(at + offset, StaticPart::Tag { value, bytes })?;
                }
                for (field, offset) in p.enums[id].variants[v]
                    .fields
                    .iter()
                    .zip(&layout.variants[v])
                {
                    self.value(at + offset, *field)?;
                }
            }
            Type::Slice(_) => {
                let (Some(Operand::Address(data)), Some(len)) =
                    (self.scalars.next(), self.scalars.next())
                else {
                    return Err(SHORT.into());
                };
                let word = (self.layout)(t).ok_or(MISSING)?.size / 2;
                (self.visit)(at, StaticPart::Address(*data))?;
                (self.visit)(at + word, StaticPart::Length(len))?;
            }
            _ => {
                let part = match self.scalars.next().ok_or(SHORT)? {
                    Operand::Address(data) => StaticPart::Address(*data),
                    scalar => StaticPart::Scalar(t, scalar),
                };
                (self.visit)(at, part)?;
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

pub type SelectedLayouts = std::collections::HashMap<TypeId, Layout>;

/// Compute layouts only for the requested types and their by-value dependencies.
pub fn selected_layouts(
    p: &Program,
    types: impl IntoIterator<Item = TypeId>,
) -> Result<SelectedLayouts> {
    let mut out = SelectedLayouts::new();
    for t in types {
        layout_for(t, p, &mut out)?;
    }
    Ok(out)
}

impl LayoutCache for SelectedLayouts {
    fn lookup(&self, ty: TypeId) -> Option<&Layout> {
        self.get(&ty)
    }
    fn record(&mut self, ty: TypeId, layout: Layout) {
        self.insert(ty, layout);
    }
}

/// The layout `l`, unless it is empty because the size is over the limit.
fn over(bytes: bool, l: rule::Layout) -> Result<rule::Layout> {
    match bytes && l.count == 0 {
        true => Err("native layout exceeds the supported object size".into()),
        false => Ok(l),
    }
}

/// The number of an enum with these variants.
fn tag(tag: rule::Tag, variants: &[proverb_erase::Variant], order: Endian) -> Tag {
    // in a number of 16 bytes
    let halves = |at, bytes| match (bytes, order) {
        (16, Endian::Big) => (at + 8, at),
        _ => (at, at + 8),
    };
    let values = |number: &dyn Fn(usize) -> Option<u128>| {
        let all = variants.iter().enumerate();
        // no value is of a variant with a field that has none
        all.map(|(i, v)| number(i).filter(|_| !v.never)).collect()
    };
    match tag {
        rule::Tag::None { held } => Tag {
            at: 0,
            high: 8,
            bytes: 0,
            held,
            values: values(&|_| None),
        },
        rule::Tag::Stored { bytes } => Tag {
            at: halves(0, bytes).0,
            high: halves(0, bytes).1,
            bytes,
            held: None,
            values: values(&|v| Some(v as u128)),
        },
        rule::Tag::Spare {
            at,
            bytes,
            held,
            from,
            first,
        } => Tag {
            // inside a variant whose size is checked
            at: halves(at as u32, bytes).0,
            high: halves(at as u32, bytes).1,
            bytes,
            held: Some(held),
            values: values(&|v| {
                let after = v.checked_sub(from).filter(|_| v != held)?;
                let max = u128::MAX >> (128 - 8 * bytes);
                Some(first.wrapping_add(after as u128) & max)
            }),
        },
    }
}

/// Reuse exactly the AOT layout algorithm for a subset of a verified
/// program. No layout work for unrelated types is required.
pub(crate) fn layout_for(t: TypeId, p: &Program, out: &mut impl LayoutCache) -> Result<()> {
    /// The layouts of these types.
    fn each(
        ts: impl Iterator<Item = TypeId>,
        p: &Program,
        out: &mut impl LayoutCache,
    ) -> Result<Vec<rule::Layout>> {
        ts.map(|t| {
            layout_for(t, p, out)?;
            Ok(out.lookup(t).unwrap().parts)
        })
        .collect()
    }
    /// Where fields go: as they are declared, or as `layout.order` has it.
    fn place(
        fields: &[rule::Layout],
        fixed: bool,
        align: Option<u64>,
    ) -> Result<(rule::Parts, Vec<u32>)> {
        let least = align.and_then(proverb_target::alignment);
        let least = least.map_or(0, u64::ilog2);
        let (parts, at) = match fixed {
            true => rule::as_declared(fields, least),
            false => rule::place(fields, 0, least),
        };
        bounded(parts.bytes)?;
        Ok((parts, at.into_iter().map(bounded).collect::<Result<_>>()?))
    }

    if out.lookup(t).is_some() {
        return Ok(());
    }
    let rule = Rule {
        pointer_bits: p.pointer_bits(),
        scalars: p.scalar_align(),
    };
    let l = match p.types[t.0] {
        Type::U32 => Layout::new(rule.int(32))?,
        Type::Integer { bits, .. } => Layout::new(rule.int(bits))?,
        Type::Bool => Layout::new(rule.bool())?,
        Type::Char => Layout::new(rule.char())?,
        Type::Float(w) => Layout::new(rule.float(w))?,
        Type::Unit => Layout::new(rule::Layout::ZERO)?,
        Type::Pointer(_) | Type::FnPtr(..) | Type::ForeignFn => Layout::new(rule.pointer())?,
        Type::Array(t, n) => {
            layout_for(t, p, out)?;
            let element = out.lookup(t).unwrap();
            u64::from(element.size)
                .checked_mul(n)
                .filter(|n| *n <= i32::MAX as u64)
                .ok_or("native array exceeds supported object size")?;
            Layout::new(rule.array(element.parts, n))?
        }
        // a pointer, then a `usize` length
        Type::Slice(_) => Layout {
            fields: vec![0, p.pointer_bits() / 8],
            ..Layout::new(rule.slice())?
        },
        Type::Struct(s) => {
            let s = &p.structs[s];
            let mut all = each(s.fields.iter().map(|f| f.ty), p, out)?;
            for &(i, values) in &s.numbers {
                let bytes = all[i].size() as u32;
                all[i].spare = values.and_then(|(a, b)| rule::Spare::new(bytes, a, b));
            }
            let (parts, at) = place(&all, s.fixed, s.align)?;
            let mut l = rule.whole(parts);
            if let Some(declared) = s.align {
                l = rule.aligned(l, declared);
            }
            // what lies in a cell gives no spare values (`cell.bytes`)
            if s.shared_writes {
                l = l.bare();
            }
            over(parts.bytes > 0, l)?;
            Layout {
                fields: at,
                ..Layout::new(l)?
            }
        }
        Type::Enum(e) => {
            let d = &p.enums[e];
            let fixed = d.fixed || d.tag.is_some();
            let mut variants = vec![];
            for v in &d.variants {
                let all = each(v.fields.iter().copied(), p, out)?;
                let (parts, at) = place(&all, fixed, None)?;
                variants.push((all, parts, at));
            }
            let bytes = variants.iter().any(|(_, parts, _)| parts.bytes > 0);
            let payloads = || {
                let all: Vec<_> = variants.iter().map(|v| rule.whole(v.1)).collect();
                over(bytes, rule.union(&all))
            };
            if d.untagged {
                // A union stores no tag (`types.union`): its payloads start at 0.
                Layout {
                    variants: variants.iter().map(|v| v.2.clone()).collect(),
                    ..Layout::new(payloads()?)?
                }
            } else if let Some(bits) = p.tag_bits(e) {
                // a struct of C: the tag, then the union (`layout.repr.tag`)
                let (tag, payloads) = (rule.int(bits), payloads()?);
                let start = bounded(rule::Parts::NONE.field(tag).next(payloads))?;
                let at = |v: &(_, _, Vec<u32>)| v.2.iter().map(|at| start + at).collect();
                Layout {
                    variants: variants.iter().map(at).collect(),
                    tag: Some(Tag {
                        at: 0,
                        high: 8,
                        bytes: bits / 8,
                        held: None,
                        values: (0..variants.len())
                            .map(|v| Some(p.tag_value(e, v).into()))
                            .collect(),
                    }),
                    ..Layout::new(over(true, rule.fixed(&[tag, payloads], None))?)?
                }
            } else {
                let mut all = vec![];
                for (v, (fields, ..)) in d.variants.iter().zip(variants) {
                    let never = v.never.then_some(rule::Layout::NEVER);
                    all.push(fields.into_iter().chain(never).collect::<Vec<_>>());
                }
                let made = rule.r#enum(&all);
                let tag = tag(made.tag, &d.variants, p.target.unwrap_or_default().endian);
                let mut at = vec![];
                for (v, offsets) in d.variants.iter().zip(made.fields) {
                    let offsets = offsets.into_iter().take(v.fields.len());
                    at.push(offsets.map(bounded).collect::<Result<_>>()?);
                }
                Layout {
                    variants: at,
                    ..Layout::new(over(bytes || tag.bytes > 0, made.layout)?)?
                }
                .with(tag)
            }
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
                foreign: false,
                align: None,
                shared_writes: false,
                fixed: false,
                numbers: vec![],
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
                foreign: false,
                align: None,
                shared_writes: false,
                fixed: false,
                numbers: vec![],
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
        // those without bytes come last (`layout.order`)
        assert_eq!(l[4].fields, [4, 4, 0, 4]);
    }

    #[test]
    fn a_word_is_a_pointer_only_where_every_variant_has_one() {
        use WordKind::{Address, Bytes, Vector};
        let vector = |lanes, bytes| Vector { lanes, bytes };
        let plain = |fields: &[usize]| Struct {
            name: "S".into(),
            linkage: Linkage::Internal,
            copy: true,
            discard: true,
            has_erased_fields: false,
            align: None,
            foreign: false,
            shared_writes: false,
            fixed: false,
            numbers: vec![],
            fields: fields
                .iter()
                .map(|&t| Field {
                    name: "f".into(),
                    ty: TypeId(t),
                })
                .collect(),
        };
        let choice = |untagged, variants: &[&[usize]]| proverb_erase::Enum {
            name: "E".into(),
            linkage: Linkage::Internal,
            untagged,
            fixed: false,
            tag: None,
            tag_values: vec![],
            variants: variants
                .iter()
                .map(|fields| proverb_erase::Variant {
                    name: "V".into(),
                    fields: fields.iter().map(|&t| TypeId(t)).collect(),
                    never: false,
                })
                .collect(),
        };
        let integer = |bits| Type::Integer {
            bits,
            signed: false,
        };
        let cases: Vec<(Type, Option<Vec<WordKind>>)> = vec![
            // 0 to 6: the parts
            (Type::Unit, Some(vec![])),
            (Type::U32, Some(vec![Bytes(4)])),
            (integer(64), Some(vec![Bytes(8)])),
            (integer(8), Some(vec![Bytes(1)])),
            (Type::Pointer(TypeId(1)), Some(vec![Address])),
            (Type::Slice(TypeId(1)), Some(vec![Address, Bytes(8)])),
            (integer(128), Some(vec![Bytes(8), Bytes(8)])),
            // (u32, u32), (u8, u64), (ptr, u8), (u128, u64)
            (Type::Struct(0), Some(vec![Bytes(8)])),
            (Type::Struct(1), Some(vec![Bytes(8), Bytes(8)])),
            (Type::Struct(2), Some(vec![Address, Bytes(8)])),
            (Type::Struct(3), Some(vec![Bytes(8); 4])),
            // Arrays that end inside a word, fill four, need a fifth, or
            // have many elements and no bytes.
            (Type::Array(TypeId(3), 3), Some(vec![Bytes(3)])),
            (Type::Array(TypeId(2), 4), Some(vec![Bytes(8); 4])),
            (Type::Array(TypeId(4), 4), Some(vec![Address; 4])),
            (Type::Array(TypeId(3), 33), None),
            (Type::Array(TypeId(0), 1 << 40), Some(vec![])),
            // Arrays of small numbers over a word, alone in a struct, and
            // beside another field
            (Type::Array(TypeId(3), 8), Some(vec![Bytes(8)])),
            (Type::Array(TypeId(3), 9), Some(vec![vector(9, 1)])),
            (Type::Array(TypeId(1), 3), Some(vec![vector(3, 4)])),
            (
                Type::Array(TypeId(3), 20),
                Some(vec![vector(16, 1), vector(4, 1)]),
            ),
            (Type::Array(TypeId(1), 8), Some(vec![vector(4, 4); 2])),
            (Type::Struct(4), Some(vec![vector(4, 4); 2])),
            (Type::Struct(5), Some(vec![Bytes(8), Bytes(8)])),
            // None | Some(u32), None | Some(ptr), ptr | u64, a slice or not. In
            // the second and the last, None is a null address.
            (Type::Enum(0), Some(vec![Bytes(8)])),
            (Type::Enum(1), Some(vec![Address])),
            (Type::Enum(2), Some(vec![Bytes(8), Bytes(8)])),
            (Type::Enum(3), Some(vec![Address, Bytes(8)])),
            // A union of a pointer and nothing, and of a pointer and a u32
            (Type::Enum(4), Some(vec![Address])),
            (Type::Enum(5), Some(vec![Bytes(8)])),
            // None | Some((u32, u32))
            (Type::Enum(6), Some(vec![Bytes(8), Bytes(4)])),
            // None | Two(u32, u32), and Two(u32, u32) | Bytes(u8, [u8; 20])
            (Type::Enum(7), Some(vec![Bytes(8), Bytes(4)])),
            (Type::Enum(8), Some(vec![Bytes(8); 3])),
        ];
        let p = Program {
            types: cases.iter().map(|(t, _)| t.clone()).collect(),
            structs: vec![
                plain(&[1, 1]),
                plain(&[3, 2]),
                plain(&[4, 3]),
                plain(&[6, 2]),
                plain(&[20, 0]),
                plain(&[18, 1]),
            ],
            enums: vec![
                choice(false, &[&[], &[1]]),
                choice(false, &[&[], &[4]]),
                choice(false, &[&[4], &[2]]),
                choice(false, &[&[], &[5]]),
                choice(true, &[&[4], &[]]),
                choice(true, &[&[4], &[1]]),
                choice(false, &[&[], &[7]]),
                choice(false, &[&[], &[1, 1]]),
                choice(false, &[&[1, 1], &[3, 19]]),
            ],
            ..Program::default()
        };
        let l = layouts(&p).unwrap();
        let cuts = |t| -> Vec<Vec<u32>> {
            let words = words(&p, &l, TypeId(t)).unwrap();
            words.into_iter().map(|w| w.cuts).collect()
        };
        // `(u32, u32)` starts inside the first word and ends in the second.
        let last = p.types.len() - 1;
        assert_eq!(cuts(last - 2), [vec![4], vec![]]);
        // So do two fields of a variant.
        assert_eq!(cuts(last - 1), [vec![4], vec![]]);
        // The bytes start at 1 and the 20 at 2. In the second word a cut there
        // would go through a `u32`.
        assert_eq!(cuts(last), [vec![1, 2, 4], vec![4], vec![1, 2, 4]]);
        assert_eq!(cuts(7), vec![Vec::<u32>::new(); 1]);
        assert_eq!(cuts(10), vec![Vec::<u32>::new(); 4]);
        for (i, (ty, expected)) in cases.iter().enumerate() {
            let words = words(&p, &l, TypeId(i));
            let kinds = words.map(|words| words.iter().map(|w| w.kind).collect::<Vec<_>>());
            assert_eq!(&kinds, expected, "{ty:?}");
        }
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
            foreign: false,
            shared_writes: false,
            fixed: false,
            numbers: vec![],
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
                            never: false,
                        })
                        .collect(),
                    untagged,
                    fixed: false,
                    tag: None,
                    tag_values: vec![],
                }],
                ..Program::default()
            };
            let l = layouts(&p).unwrap().swap_remove(ENUM.0);
            (l.size, l.tag.and_then(|t| t.held))
        };
        let word = Program::default().pointer_bits() / 8;
        for (variants, held) in [
            ([&[][..], &[PTR][..]], 1),
            ([&[PTR], &[]], 0),
            ([&[UNIT], &[WRAPPED]], 1),
            ([&[], &[UNIT, PTR, UNIT]], 1),
        ] {
            assert_eq!(layout(false, &variants), (word, Some(held)));
        }
        // A number beside the pointer makes no difference where it is in a struct.
        assert_eq!(layout(false, &[&[], &[PAIR]]), (2 * word, Some(1)));
        // A tag fits in front of it where it is not, and has values left over.
        assert_eq!(layout(false, &[&[], &[PTR, WORD]]), (2 * word, None));
        // A tag beside the payload: nothing in it says which variant it is.
        assert_eq!(layout(false, &[&[], &[WORD]]), (8, None));
        assert_eq!(layout(false, &[&[PTR], &[PTR]]), (2 * word, None));
        assert_eq!(layout(false, &[&[], &[], &[PTR]]), (2 * word, None));
        assert_eq!(layout(false, &[&[], &[]]), (1, None));
        // A union has no variant to tell.
        assert_eq!(layout(true, &[&[], &[PTR]]), (word, None));
    }
}
