//! Indexed, unaligned function bodies. The plan already owns the verified
//! declarations. Borrow those and read the actual operands from the record.
//! Only the private reader can construct a view of bytes. The public adapter
//! for an ordinary statement lets both paths use one lowering implementation.
use super::{UnitPlan, symbol};
use proverb_erase::{
    self as ir, CountOp, Index, IntegerValue, LocalId, Op, Overflow, Program, Proj, Root, StmtId,
    TypeId,
};

const MAGIC: &[u8] = b"PVIR\x05";

/// All offsets and length prefixes are written by the same code that
/// verifies them. No field from an untrusted record determines a loop
/// bound, an allocation, a slice or a deserialization before this check.
enum Sink<'a> {
    Build(&'a mut Vec<u8>),
    Check(&'a [u8]),
}

struct Writer<'a> {
    sink: Sink<'a>,
    edits: &'a [(usize, usize)],
    pos: usize,
    valid: bool,
    width: usize,
    overflow: bool,
}
impl Writer<'_> {
    // The wire visits references in Stmt::try_for_each_global order.
    // Apply sparse relocations while writing or comparing, without
    // cloning a statement (and its argument/projection vectors).
    fn global(&mut self, original: usize) -> usize {
        if let Some(((_, id), rest)) = self.edits.split_first() {
            self.edits = rest;
            *id
        } else {
            original
        }
    }

    fn put(&mut self, data: &[u8]) {
        match &mut self.sink {
            Sink::Build(v) => v.extend_from_slice(data),
            Sink::Check(bytes) => {
                self.valid &= bytes.get(self.pos..self.pos + data.len()) == Some(data)
            }
        }
        self.pos += data.len();
    }

    fn reserve(&mut self, size: usize) -> usize {
        let at = self.pos;
        self.pos += size;
        if let Sink::Build(v) = &mut self.sink {
            v.resize(self.pos, 0);
        }
        at
    }

    fn patch(&mut self, at: usize, n: usize) {
        self.overflow |= n > (u32::MAX >> (32 - 8 * self.width)) as usize;
        let word = (n as u32).to_le_bytes();
        let range = at..at + self.width;
        match &mut self.sink {
            Sink::Build(v) => v[range].copy_from_slice(&word[..self.width]),
            Sink::Check(bytes) => self.valid &= bytes.get(range) == Some(&word[..self.width]),
        }
    }
}

impl postcard::ser_flavors::Flavor for &mut Writer<'_> {
    type Output = ();

    fn try_push(&mut self, b: u8) -> postcard::Result<()> {
        self.put(&[b]);
        Ok(())
    }

    fn try_extend(&mut self, bytes: &[u8]) -> postcard::Result<()> {
        self.put(bytes);
        Ok(())
    }

    fn finalize(self) -> postcard::Result<()> {
        Ok(())
    }
}

#[derive(Clone, Copy)]
pub struct PackedUnit<'a> {
    header: &'a Program,
    index: &'a [u8],
    body: Cursor<'a>,
    slots: bool,
}

impl UnitPlan {
    // A single width covers all body offsets and list lengths. Small
    // functions usually need one byte. Retry only if this estimate was low.
    fn write_indexed(&self, sink: Sink<'_>) -> Result<(usize, usize), String> {
        let count = self.source.functions[self.root].statements.len();
        let mut out = Writer {
            sink,
            edits: &[],
            pos: 0,
            valid: true,
            overflow: false,
            width: match count {
                0..=16 => 1,
                17..=4096 => 2,
                _ => 4,
            },
        };
        loop {
            out.put(MAGIC);
            out.put(&[out.width as u8]);
            postcard::serialize_with_flavor(&self.header, &mut out).map_err(|e| e.to_string())?;
            count.write(&mut out);
            let index = out.reserve(out.width * count);
            let body = out.pos;
            let mut edits = self.relocations.as_slice();
            for (i, s) in self.source.functions[self.root]
                .statements
                .iter()
                .enumerate()
            {
                let mut n = 0;
                while edits.get(n).is_some_and(|&(at, _)| at == i) {
                    n += 1;
                }
                (out.edits, edits) = edits.split_at(n);
                out.patch(index + out.width * i, out.pos - body);
                Stmt::borrow(s).write(&mut out);
                assert!(out.edits.is_empty(), "unused IR relocation");
            }
            if !out.overflow {
                if !out.valid || matches!(out.sink, Sink::Check(bytes) if bytes.len()!=out.pos) {
                    return Err("indexed IR does not match the checked instance".into());
                }
                return Ok((index, out.width));
            }
            if out.width == 4 {
                return Err("oversized indexed IR record".into());
            }
            if let Sink::Build(v) = &mut out.sink {
                v.clear();
            }
            out.width *= 2;
            out.pos = 0;
            out.valid = true;
            out.overflow = false;
        }
    }

    /// Encode one v5 record for [Self::view]. The record may start at
    /// any byte offset in an immutable mapping.
    pub fn pack_indexed(&self) -> Result<Vec<u8>, String> {
        let mut record = Vec::new();
        self.write_indexed(Sink::Build(&mut record))?;
        Ok(record)
    }

    /// Bind this exact record (including every offset) to the current
    /// revision. Replay the encoder into a comparator, never a second buffer.
    pub fn view<'a>(&'a self, bytes: &'a [u8]) -> Result<PackedUnit<'a>, String> {
        if !bytes.starts_with(MAGIC) {
            return Err("unknown packed IR format".into());
        }
        let (start, width) = self.write_indexed(Sink::Check(bytes))?;
        let (index, body) =
            bytes[start..].split_at(width * self.source.functions[self.root].statements.len());
        Ok(PackedUnit {
            header: &self.header,
            index,
            body: Cursor { bytes: body, width },
            slots: self.uses_slots,
        })
    }
}

#[derive(Clone, Copy)]
struct Cursor<'a> {
    bytes: &'a [u8],
    width: usize,
}

impl<'a> Cursor<'a> {
    fn offset(self, word: &[u8]) -> usize {
        match self.width {
            1 => word[0] as usize,
            2 => u16::from_le_bytes(word[..2].try_into().unwrap()) as usize,
            4 => u32::from_le_bytes(word[..4].try_into().unwrap()) as usize,
            _ => unreachable!("verified width"),
        }
    }
    fn at(self, word: &[u8]) -> Self {
        Self {
            bytes: &self.bytes[self.offset(word)..],
            ..self
        }
    }
    fn list(&mut self) -> Self {
        let len = self.offset(self.bytes);
        let (bytes, rest) = self.bytes[self.width..].split_at(len);
        self.bytes = rest;
        Self { bytes, ..*self }
    }
}

impl<'a> PackedUnit<'a> {
    /// Localized declarations only. Use [Self::statement] to access
    /// the root function's statements in the borrowed record.
    pub fn header(self) -> &'a Program {
        self.header
    }
    pub fn uses_slot_stack(self) -> bool {
        self.slots
    }
    pub fn symbols(self) -> Vec<String> {
        (0..self.header.functions.len())
            .map(|id| symbol(self.header, id))
            .collect()
    }
    /// Read a statement ID from the root declaration or this record.
    /// Panics for an out-of-bounds ID.
    pub fn statement(self, id: StmtId) -> Stmt<'a> {
        Stmt::read(&mut self.body.at(&self.index[id.0 * self.body.width..]))
    }
    pub fn breaks(self) -> impl Iterator<Item = usize> + 'a {
        self.index
            .chunks_exact(self.body.width)
            .filter_map(move |entry| {
                let mut bytes = self.body.at(entry);
                if bytes.bytes[0] != BREAK {
                    return None;
                }
                let Stmt::Break(label) = Stmt::read(&mut bytes) else {
                    unreachable!()
                };
                Some(label)
            })
    }
}

// Small scalar fields live in registers. Every variable-length field
// remains a slice of the input (including case bindings and projections).
trait Field<'a>: Sized {
    type Source;
    fn borrow(source: &'a Self::Source) -> Self;
    fn write(&self, out: &mut Writer<'_>);
    fn read(bytes: &mut Cursor<'a>) -> Self;
}

// The types with a global index inside them have distinct encoders.
// All other scalars are stored as compact Postcard fields.
macro_rules! scalar {
    ($($t:ty),*) => {$(
        impl<'a> Field<'a> for $t {
            type Source = Self;
            fn borrow(v: &'a Self) -> Self { *v }
            fn write(&self, out: &mut Writer<'_>) {
                postcard::serialize_with_flavor(self, out).expect("infallible scalar sink");
            }
            fn read(bytes: &mut Cursor<'a>) -> Self {
                let (value, rest) = postcard::take_from_bytes(bytes.bytes).expect("verified scalar");
                bytes.bytes = rest;
                value
            }
        }
    )*};
}
scalar!(
    usize, u32, bool, i128, u128, Proj, StmtId, LocalId, Op, Overflow, CountOp, Index
);

impl<'a> Field<'a> for Root {
    type Source = Root;
    fn borrow(v: &'a Root) -> Self {
        *v
    }
    fn write(&self, w: &mut Writer<'_>) {
        let root = match *self {
            Self::Static(id) => Self::Static(w.global(id)),
            local => local,
        };
        postcard::serialize_with_flavor(&root, w).expect("infallible root sink");
    }
    fn read(b: &mut Cursor<'a>) -> Self {
        let (root, rest) = postcard::take_from_bytes(b.bytes).expect("verified root");
        b.bytes = rest;
        root
    }
}
impl<'a> Field<'a> for TypeId {
    type Source = TypeId;
    fn borrow(v: &'a TypeId) -> Self {
        *v
    }
    fn write(&self, w: &mut Writer<'_>) {
        w.global(self.0).write(w)
    }
    fn read(b: &mut Cursor<'a>) -> Self {
        Self(usize::read(b))
    }
}

impl<'a> Field<'a> for IntegerValue {
    type Source = Self;
    fn borrow(v: &'a Self) -> Self {
        *v
    }
    fn write(&self, w: &mut Writer<'_>) {
        match self {
            Self::Signed(n) => {
                true.write(w);
                n.write(w)
            }
            Self::Unsigned(n) => {
                false.write(w);
                n.write(w)
            }
        }
    }
    fn read(b: &mut Cursor<'a>) -> Self {
        if bool::read(b) {
            Self::Signed(i128::read(b))
        } else {
            Self::Unsigned(u128::read(b))
        }
    }
}

macro_rules! list {
    ($name:ident, $source:ty, $item:ty) => {
        #[derive(Clone, Copy)]
        pub struct $name<'a>(List<'a, $source>);
        impl PartialEq for $name<'_> {
            fn eq(&self, other: &Self) -> bool {
                self.iter().eq(other.iter())
            }
        }
        impl<'a> $name<'a> {
            pub fn iter(&self) -> impl Iterator<Item = $item> + 'a {
                let mut list = self.0;
                std::iter::from_fn(move || match &mut list {
                    List::Source(s) => {
                        let (item, rest) = s.split_first()?;
                        *s = rest;
                        Some(<$item>::borrow(item))
                    }
                    List::Bytes(b) => (!b.bytes.is_empty()).then(|| <$item>::read(b)),
                })
            }
        }
        impl<'a> Field<'a> for $name<'a> {
            type Source = Vec<$source>;
            fn borrow(s: &'a Self::Source) -> Self {
                Self(List::Source(s))
            }
            fn write(&self, w: &mut Writer<'_>) {
                let at = w.reserve(w.width);
                for item in self.iter() {
                    item.write(w);
                }
                w.patch(at, w.pos - at - w.width);
            }
            fn read(b: &mut Cursor<'a>) -> Self {
                Self(List::Bytes(b.list()))
            }
        }
    };
}

enum List<'a, T> {
    Source(&'a [T]),
    Bytes(Cursor<'a>),
}
impl<T> Copy for List<'_, T> {}
impl<T> Clone for List<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

list!(Path, Proj, Proj);
list!(Args, ir::Arg, Arg<'a>);
list!(Operands, ir::Operand, Operand<'a>);
list!(Children, StmtId, StmtId);
list!(Arms, ir::Arm, Arm<'a>);
list!(Binds, LocalId, LocalId);

macro_rules! record {
    ($name:ident { $($field:ident: $ty:ty),+ }) => {
        #[derive(Clone, Copy, PartialEq)]
        pub struct $name<'a> { $(pub $field: $ty),+ }

        impl<'a> Field<'a> for $name<'a> {
            type Source = ir::$name;
            fn borrow(v: &'a Self::Source) -> Self {
                Self { $($field: <$ty>::borrow(&v.$field)),+ }
            }
            fn write(&self, w: &mut Writer<'_>) {
                $(self.$field.write(w);)+
            }
            fn read(b: &mut Cursor<'a>) -> Self {
                Self { $($field: <$ty>::read(b)),+ }
            }
        }
    };
}
record!(Place { root: Root, path: Path<'a> });
record!(Arm { variant: usize, binds: Binds<'a>, body: StmtId });

// Bare usize fields marked #[global] are function or nominal type
// references. Labels, variant indices and local IDs are never relocated.
macro_rules! write_field {
    (global, $value:expr, $w:expr) => {
        $w.global(*$value).write($w)
    };
    (, $value:expr, $w:expr) => {
        $value.write($w)
    };
}

// One exhaustive schema generates the owned adapter and both sides of the
// wire format. Tags are explicit so reordering Rust variants is harmless.
macro_rules! variants {
    ($name:ident { $(
        $tag:tt => $variant:ident
        $( ( $( $(#[$mode:ident])? $field:ident: $ty:ty ),+ ) )?
        $( { $($named:ident: $kind:ty),+ } )?
    ),+ $(,)? }) => {
        #[derive(Clone, Copy, PartialEq)]
        pub enum $name<'a> {
            $($variant $(($($ty),+))? $({$($named: $kind),+})?),+
        }

        impl<'a> Field<'a> for $name<'a> {
            type Source = ir::$name;
            fn borrow(v: &'a Self::Source) -> Self {
                match v {
                    $(ir::$name::$variant $(($($field),+))? $({$($named),+})? =>
                        Self::$variant
                            $(($(<$ty>::borrow($field)),+))?
                            $({$($named: <$kind>::borrow($named)),+})?,)+
                }
            }
            fn write(&self, w: &mut Writer<'_>) {
                match self {
                    $(Self::$variant $(($($field),+))? $({$($named),+})? => {
                        w.put(&[$tag]);
                        $($(write_field!($($mode)?, $field, w);)+)?
                        $($($named.write(w);)+)?
                    })+
                }
            }
            fn read(b: &mut Cursor<'a>) -> Self {
                let tag = b.bytes[0];
                b.bytes = &b.bytes[1..];
                match tag {
                    $($tag => Self::$variant
                        $(($(<$ty>::read(b)),+))?
                        $({$($named: <$kind>::read(b)),+})?,)+
                    _ => unreachable!("verified instruction tag"),
                }
            }
        }
    };
}

variants!(Arg {
    0 => Value(value: Operand<'a>),
    1 => Shared(place: Place<'a>),
    2 => Mutable(place: Place<'a>),
});

variants!(Operand {
    0 => Function(#[global] id: usize),
    1 => Read(place: Place<'a>),
    2 => U32(n: u32),
    3 => Integer { bits: u32, signed: bool, value: IntegerValue },
    4 => Bool(b: bool),
    5 => Char(c: u32),
    6 => Unit,
    7 => SizeOf(t: TypeId),
    8 => AlignOf(t: TypeId),
});

variants!(Value {
    0 => Use(o: Operand<'a>),
    1 => Count(op: CountOp, o: Operand<'a>),
    2 => Prim(op: Op, mode: Overflow, lhs: Operand<'a>, rhs: Operand<'a>),
    3 => Not(o: Operand<'a>),
    4 => Neg(mode: Overflow, o: Operand<'a>),
    5 => Convert(mode: Overflow, o: Operand<'a>, to: TypeId),
    6 => CharConversion(o: Operand<'a>),
    7 => FloatBitConversion(o: Operand<'a>),
    8 => Call(#[global] id: usize, args: Args<'a>),
    9 => Struct(#[global] id: usize, fields: Operands<'a>),
    10 => Enum(#[global] id: usize, variant: usize, fields: Operands<'a>),
    11 => Address(p: Place<'a>),
    12 => Load(local: LocalId),
    13 => PointerCast(o: Operand<'a>, to: TypeId),
    14 => Offset(base: Operand<'a>, offset: Operand<'a>),
    15 => Slot(size: Operand<'a>, align: Operand<'a>),
    16 => SlotMark,
    17 => Array(fields: Operands<'a>),
    18 => ArrayRepeat(o: Operand<'a>),
    19 => Range(p: Place<'a>, start: Index, end: Index),
    20 => Len(p: Place<'a>, bits: u32),
    21 => CallPtr(o: Operand<'a>, args: Args<'a>),
});

const BREAK: u8 = 8;
variants!(Stmt {
    0 => Block(children: Children<'a>),
    1 => Assign(dest: Place<'a>, value: Value<'a>),
    2 => If(test: Operand<'a>, yes: StmtId, no: StmtId),
    3 => Case(o: Operand<'a>, arms: Arms<'a>),
    4 => CasePlace(p: Place<'a>, arms: Arms<'a>),
    5 => CaseMove(p: Place<'a>, arms: Arms<'a>),
    6 => CaseShared(p: Place<'a>, arms: Arms<'a>),
    7 => Loop(label: usize, body: StmtId),
    BREAK => Break(label: usize),
    9 => Continue(label: usize),
    10 => Return(o: Operand<'a>),
    11 => Unreachable,
    12 => Abort,
    13 => End(local: LocalId),
    14 => Assert(o: Operand<'a>),
    15 => Store(local: LocalId, o: Operand<'a>),
    16 => CopyBytes(dst: Operand<'a>, src: Operand<'a>, n: Operand<'a>),
    17 => SlotRelease(mark: Operand<'a>),
});

impl<'a> From<&'a ir::Stmt> for Stmt<'a> {
    fn from(stmt: &'a ir::Stmt) -> Self {
        Self::borrow(stmt)
    }
}
impl<'a> From<&'a ir::Place> for Place<'a> {
    fn from(place: &'a ir::Place) -> Self {
        Self::borrow(place)
    }
}
