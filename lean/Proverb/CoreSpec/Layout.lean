import Proverb.CoreSpec.Erase

/-!
# Native layout of IR types

The size, alignment and field offsets in bytes of every IR type: the Lean
twin of `proverb_codegen::native_layout`, which the C, Cranelift and LLVM
backends share. `CoreSpec.IRRun` keeps values in byte-addressed memory laid
out by this rule, so `cargo xtask diff-run --core` checks the offsets the
backends use against the model (issues/witness-table-dictionaries.md, W4).

- The size of a scalar: `u32`, `char` 4; an integer of `w` bits `w / 8`;
  `bool` 1; a float of `w` bits `w / 8`; a pointer or function address as
  many bytes as the target's pointers (`IProgram.word` bits). It is aligned
  to its size, but for the integers of 64 and 128 bits and the float of 64,
  which the target may align to less (`IProgram.scalarAlign`). `()` has size
  0 and alignment 1.
- A slice is a pointer at 0 and a `usize` length after it: twice a
  pointer's size, aligned as a pointer.
- An array of `n` elements is `n` element sizes, aligned as its element,
  or to 1 when its size is 0.
- A struct, and the payload of each enum variant, places its fields in
  order, each at the next multiple of its alignment, and rounds the total
  up to the largest alignment.
- A struct declared with an alignment (`layout.repr.align`) that its fields
  do not reach is aligned to it, and its size is rounded up to a multiple of
  it. One without bytes is not.
- An enum stores its declared tag, or a `u32`, at 0. When some variant has a payload, the
  payloads share the space after the tag, starting at its size rounded up to the
  largest payload alignment, and the size is rounded up to the enum's
  alignment.
- An enum of two variants, one with nothing at run time and the other with
  one pointer, has no tag: it is that pointer, null for the first variant.
  A pointer in a cell doesn't count.
  A pointer is never null (`types.ptr`), so `Option<Ptr<T>>` is a nullable
  C pointer (`trust.layout`).
- No object is larger than `2^31 - 1` bytes.
-/
namespace Proverb.CoreSpec.Layout
open Proverb.CoreSpec.Erase

structure Layout where
  size : Nat
  align : Nat
  /-- The offset of each field of a struct. -/
  fields : List Nat := []
  /-- The offsets of each variant's payload fields, for an enum. -/
  variants : List (List Nat) := []
  /-- The variant stored as the null pointer, of an enum with no tag. -/
  null : Option Nat := none
  deriving Inhabited, Repr

def maxObject : Nat := 2 ^ 31 - 1

/-- `n` rounded up to a multiple of `a`. -/
def alignUp (n a : Nat) : Except String Nat :=
  let r := (n + a - 1) / a * a
  if r ≤ maxObject then pure r else throw "native layout exceeds the supported object size"

def scalar (size : Nat) (align : Nat := size) : Layout := { size, align }

/-- Whether a value of the type has no bytes. -/
partial def noBytes (P : IProgram) : IType → Bool
  | .unit => true
  | .array t n => n == 0 || noBytes P t
  | .struct n => ((P.structs.lookup n).getD []).all (noBytes P ·.2)
  -- a union stores no tag: it is its payloads
  | .enum n => P.untagged.contains n &&
    ((P.enums.lookup n).getD []).all (·.2.all (noBytes P))
  | _ => false

/-- The one type with bytes among `ts`. -/
def soleType (P : IProgram) (ts : List IType) : Option IType :=
  match ts.filter (!noBytes P ·) with
  | [t] => some t
  | _ => none

/-- Whether a value of the type is one pointer, alone or in structs. What lies
in a cell doesn't count: it gives no spare values (`cell.bytes`), so the tag
of an enum around it is a word of its own that nothing else writes. -/
partial def isPointer (P : IProgram) : IType → Bool
  | .ptr _ | .foreignFn => true
  | .struct n => !P.shared.contains n && (P.aligned.lookup n).all (· ≤ P.word / 8) && (soleType P (((P.structs.lookup n).getD []).map (·.2))).any (isPointer P)
  | _ => false

/-- The variant of an enum that is stored as the null pointer. -/
def nullVariant (P : IProgram) (variants : List (List IType)) : Option Nat :=
  match variants.map fun ts => (ts.all (noBytes P), (soleType P ts).any (isPointer P)) with
  | [(true, _), (_, true)] => some 0
  | [(_, true), (true, _)] => some 1
  | _ => none

mutual

/-- Fields in order, each at the next multiple of its alignment. -/
partial def tuple (P : IProgram) (ts : List IType) : Except String Layout := do
  let mut l : Layout := { size := 0, align := 1 }
  for t in ts do
    let f ← layout P t
    let at_ ← alignUp l.size f.align
    l := { l with size := at_ + f.size, align := max l.align f.align, fields := l.fields ++ [at_] }
  pure { l with size := ← alignUp l.size l.align }

partial def layout (P : IProgram) : IType → Except String Layout
  | .u32 | .char => pure (scalar 4)
  | .int w _ => pure (scalar (w / 8) (P.scalarAlign.int w))
  | .bool => pure (scalar 1)
  | .float w => pure (scalar (w / 8) (P.scalarAlign.float w))
  | .unit => pure { size := 0, align := 1 }
  | .ptr _ | .fnPtr .. | .foreignFn => pure (scalar (P.word / 8))
  | .slice _ => pure { size := 2 * (P.word / 8), align := P.word / 8, fields := [0, P.word / 8] }
  | .array t n => do
    let e ← layout P t
    let size := e.size * n
    if size > maxObject then throw "native array exceeds supported object size"
    pure { size, align := if size == 0 then 1 else e.align }
  | .struct n => do
    let some fs := P.structs.lookup n | throw s!"no struct {n}"
    let l ← tuple P (fs.map (·.2))
    let align := max l.align ((P.aligned.lookup n).getD 1)
    if l.size == 0 then pure l else pure { l with align, size := ← alignUp l.size align }
  | .enum n => do
    let some vs := P.enums.lookup n | throw s!"no enum {n}"
    let payloads ← vs.mapM fun (_, ts) => tuple P ts
    let unionSize := payloads.foldl (fun k v => max k v.size) 0
    let unionAlign := payloads.foldl (fun k v => max k v.align) 1
    -- A union stores no tag (`types.union`): its payloads start at 0.
    if P.untagged.contains n then
      return { size := ← alignUp unionSize unionAlign, align := unionAlign,
               variants := payloads.map (·.fields) }
    if let (none, some null) := (P.tags.lookup n, nullVariant P (vs.map (·.2))) then
      return { scalar (P.word / 8) with variants := payloads.map (·.fields), null := some null }
    -- an enum with a declared tag names the type of its tag (`layout.repr.tag`)
    let tag ← layout P ((P.tags.lookup n).getD .u32)
    if unionSize == 0 then
      pure { tag with variants := payloads.map (·.fields) }
    else
      let start ← alignUp tag.size unionAlign
      let align := max tag.align unionAlign
      pure { size := ← alignUp (start + unionSize) align, align,
             variants := payloads.map fun v => v.fields.map (· + start) }

end

end Proverb.CoreSpec.Layout
