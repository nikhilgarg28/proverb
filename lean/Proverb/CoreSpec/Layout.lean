import Proverb.CoreSpec.Erase
import Proverb.SpareValues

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
- An enum with a declared tag is a struct of C: the tag, then the payloads, which
  share the space after it (`layout.repr.tag`). A union is its payloads alone.
- Any other enum says which variant it is by a number, whose place and size
  follow from the types of its variants (`layout.enum`, `Proverb.SpareValues`): one
  of its own, or one that no value of the largest variant has there. A pointer
  is never null (`types.ptr`), so `Option<Ptr<T>>` is a nullable C pointer
  (`trust.layout`). What lies in a cell gives no such numbers (`cell.bytes`).
- No object is larger than `2^31 - 1` bytes.
-/
namespace Proverb.CoreSpec.Layout
open Proverb.CoreSpec.Erase

/-- A number in an enum that says which variant it is. -/
structure Tag where
  offset : Nat := 0
  /-- None where at most one variant can be there. -/
  bytes : Nat := 0
  /-- The variant of every number that is not in `values`. Only the other
  variants write the number, since a field of this one can lie there. -/
  held : Option Nat := none
  /-- The number of each variant that has one. -/
  values : List (Option Nat) := []
  deriving Inhabited, Repr

structure Layout where
  /-- What an enum around the type knows of it. -/
  parts : SpareValues.Layout
  /-- The offset of each field of a struct. -/
  fields : List Nat := []
  /-- The offsets of each variant's payload fields, for an enum. -/
  variants : List (List Nat) := []
  /-- How an enum says which variant it is. A union doesn't. -/
  tag : Option Tag := none
  deriving Inhabited, Repr

def Layout.size (l : Layout) : Nat := l.parts.size
def Layout.align (l : Layout) : Nat := l.parts.align

def maxObject : Nat := 2 ^ 31 - 1

/-- `n` rounded up to a multiple of `a`. -/
def alignUp (n a : Nat) : Except String Nat :=
  let r := (n + a - 1) / a * a
  if r ≤ maxObject then pure r else throw "native layout exceeds the supported object size"

/-- A layout that isn't too large. -/
def checked (l : SpareValues.Layout) : Except String Layout :=
  if l.size ≤ maxObject then pure { parts := l } else throw "native layout exceeds the supported object size"

/-- What `IOperand.spareOf` says: where the number is, its bytes, the lowest
64 bits of the first and the last, and whether the type has no values. -/
def Layout.spares (l : Layout) : List Nat :=
  let s := l.parts.spare.getD { bytes := 0, first := 0, last := 0 }
  [s.start, s.bytes, s.first % 2 ^ 64, s.last % 2 ^ 64, if l.parts.never then 1 else 0]

/-- The words that shared code reads of an enum without a declared tag, where the
table of `lowerEnumLayout` has them: what the whole is, then for each variant its
number, and for each of its fields the offset. -/
def Layout.enumWords (big : Bool) (l : Layout) : List Nat :=
  let tag := l.tag.getD {}
  let numbers := tag.values.zipIdx.filterMap fun (n, i) => n.map (·, i)
  -- the numbers that are in use are in a row
  let (number, from_, count) := match numbers.head?, numbers.getLast? with
    | some (n, i), some (_, last) => if tag.bytes == 0 then (0, 0, 0) else (n, i, last - i + 1)
    | _, _ => (0, 0, 0)
  let mask := 2 ^ (8 * min tag.bytes 8) - 1
  let result := [l.size, l.align] ++ l.spares ++
    [tag.offset, tag.bytes, mask, number % 2 ^ 64, from_, count, tag.held.getD tag.values.length]
  let variant := fun (n, offsets) =>
    let number := match n with
      | some n =>
        let (low, high) := (n % 2 ^ 64, n / 2 ^ 64)
        (if big then [high, low] else [low, high]) ++ [tag.bytes]
      | none => [0, 0, 0]
    [0, 0, 0, 0] ++ number ++ offsets.flatMap fun at_ => [at_, 0, 0, 0, 0, 0, 0]
  result ++ (tag.values.zip l.variants).flatMap variant

mutual

/-- Fields in the order of `layout.order`, or as they are declared, each at the next multiple of
its alignment. -/
partial def tuple (all : List SpareValues.Layout) (fixed : Bool) (least : Nat := 1) : Except String Layout := do
  let (_, offsets) := if fixed then SpareValues.asDeclared all least else SpareValues.place all (least := least)
  for off in offsets do
    if off > maxObject then throw "native layout exceeds the supported object size"
  let whole := if fixed then SpareValues.fixed all least else SpareValues.product all least
  pure { ← checked whole with fields := offsets }

partial def layout (P : IProgram) : IType → Except String Layout
  | .u32 => checked (.scalar 4)
  | .char => checked SpareValues.char
  | .int w _ => checked (.scalar (w / 8) (P.scalarAlign.int w))
  | .bool => checked SpareValues.bool
  | .float w => checked (.scalar (w / 8) (P.scalarAlign.float w))
  | .unit => checked {}
  | .ptr _ | .fnPtr .. | .foreignFn => checked (SpareValues.pointer (P.word / 8))
  | .slice _ => do pure { ← checked (SpareValues.slice (P.word / 8)) with fields := [0, P.word / 8] }
  | .array t n => do checked (SpareValues.array (← layout P t).parts n)
  | .struct n => do
    let some fs := P.structs.lookup n | throw s!"no struct {n}"
    let bounded := (P.numbers.lookup n).getD []
    -- a proof of the struct bounds the number (`layout.spare.read`)
    let all ← fs.zipIdx.mapM fun ((_, t), i) => do
      let part := (← layout P t).parts
      pure <| match bounded.lookup i with
        | some range => { part with spare := range.map fun (first, last) =>
            { bytes := part.size, first, last } }
        | none => part
    let l ← tuple all (P.fixed.contains n) ((P.aligned.lookup n).getD 1)
    pure (if P.shared.contains n then { l with parts := l.parts.bare } else l)
  | .enum n => do
    let some vs := P.enums.lookup n | throw s!"no enum {n}"
    let fixed := P.fixed.contains n || (P.tags.lookup n).isSome
    let payloads ← vs.mapM fun (_, ts) => do
      tuple (← ts.mapM fun t => (·.parts) <$> layout P t) fixed
    let union := SpareValues.over (payloads.map (·.parts))
    -- A union stores no tag (`types.union`): its payloads start at 0.
    if P.untagged.contains n then
      return { ← checked union with variants := payloads.map (·.fields) }
    if let some tag := P.tags.lookup n then
      let tag := (← layout P tag).parts
      let start := SpareValues.upTo tag.size union.align
      return { ← checked (SpareValues.fixed [tag, union]) with
               variants := payloads.map fun v => v.fields.map (· + start)
               tag := some { bytes := tag.size, values := ((P.tagValues.lookup n).getD []).map some } }
    let never := (P.never.lookup n).getD []
    let all ← vs.zipIdx.mapM fun ((_, ts), i) => do
      let fields ← ts.mapM fun t => (·.parts) <$> layout P t
      pure (if never.contains i then fields ++ [SpareValues.never] else fields)
    let made := SpareValues.enum P.scalarAlign.int all
    -- no value is of a variant with a field that has none
    let number i := if never.contains i then none else (made.tag.write i).map (·.2.2)
    let values := (List.range vs.length).map number
    let (offset, bytes) := made.tag.place?.getD (0, 0)
    let held := match made.tag with
      | .spare _ _ held .. => some held
      | .stored _ => none
      -- the one variant that is there
      | .none => (all.zipIdx.find? fun (v, _) => !(v.any (·.never) && v.all fun l => l.size == 0)).map (·.2)
    pure { ← checked made.layout with
           variants := (made.fields.zip vs).map fun (offsets, (_, ts)) => offsets.take ts.length
           tag := some { offset, bytes, held, values } }

end

end Proverb.CoreSpec.Layout
