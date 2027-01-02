import Proverb.CoreSpec.Layout

/-!
Read batches of type declarations from the layout differential test.
Each line describes a type using indices of earlier types, followed by
the native size, alignment and offsets. Recompute these using the model.
-/

open Proverb.CoreSpec.Erase Proverb.CoreSpec.Layout

/-- An offset query needs the entire enclosing layout, even if the
requested field is first. A genuine empty array remains admissible. -/
private def checkLimit (p : IProgram) : IO Unit := do
  let byte := IType.int 8 false
  let tuple (ts : List IType) (fixed : Bool) : Except String Proverb.CoreSpec.Layout.Layout := do
    let parts ← ts.mapM fun t => do pure (← layout p t).parts
    Proverb.CoreSpec.Layout.tuple parts fixed
  for ts in [[.array byte maxObject, .u32], [.u32, .array byte maxObject],
             [.array byte (maxObject + 1), .u32]] do
    for fixed in [true, false] do
      if let .ok _ := tuple ts fixed then throw (IO.userError "oversized record accepted")
  let .ok empty := tuple [.array byte 0, .u32] true | throw (IO.userError "empty array rejected")
  unless empty.size == 4 && empty.fields == [0, 0] do
    throw (IO.userError "empty array occupied storage")

def main : IO Unit := do
  let input ← IO.getStdin
  let mut p : IProgram := { statics := [], structs := [], enums := [], functions := [] }
  checkLimit p
  let mut types : Array IType := #[]
  let mut line := 0
  repeat
    let src ← input.getLine
    if src.isEmpty then break
    line := line + 1

    -- op, a, b and extra describe the declaration. The last columns
    -- contain the observed spare values, the offsets in declaration order and,
    -- for an enum, its number: where it is, its bytes, the variant of any other
    -- number and the number of each variant, these from 1 on.
    let some (u64 :: u128 :: word :: i :: op :: a :: b :: extra :: width :: signed :: seed ::
              size :: align :: observed) :=
        (src.trimAscii.toString.splitOn " ").mapM String.toNat? | throw (IO.userError s!"bad row {line}")
    if i == 8 then
      types := #[.int 8 false, .int 16 false, .u32, .int 64 false, .ptr .u32, .unit, .bool, .char]
      p := { word, scalarAlign := { u64, u128 }, statics := [], structs := [], enums := [], functions := [] }
    if i != types.size then throw (IO.userError s!"out of order at {line}")
    let n := toString i
    let t := types[a]!
    let mut ty := IType.unit
    match op with
    | 0 => ty := .array t b
    | 1 | 2 | 5 | 6 =>
      ty := .struct n
      let fields := match op with
        | 5 => [("a", t), ("b", t), ("c", t)]
        | 6 => [("a", t), ("empty", .unit), ("b", types[b]!)]
        | _ => [("a", t), ("b", types[b]!)]
      -- as C lays it out
      p := { p with structs := (n, fields) :: p.structs, fixed := n :: p.fixed }
      if op == 2 then p := { p with aligned := (n,extra) :: p.aligned }
    | _ =>
      ty := .enum n
      let variants := match op with
        | 7 => if extra == 0 then [("A", []), ("B", [t])] else [("A", [t]), ("B", [])]
        | 9 => if extra == 0 then [("A", []), ("B", [types[4]!])]
          else [("A", [types[4]!]), ("B", [])]
        | 8 => [("A", [t]), ("B", [types[b]!]), ("C", [types[extra]!])]
        | 4 => [("A", [t]), ("B", [types[b]!])] ++ [("C", []), ("D", [])].take extra
        | _ => [("A", [t]), ("B", [types[b]!])]
      p := { p with enums := (n, variants) :: p.enums }
      if op == 3 then p := { p with untagged := n :: p.untagged }
      if width != 0 then
        let bits := if width == 1 then word else width
        let first := if signed == 1 then 2 ^ bits - seed else seed
        let tags := [first, seed + 17, seed + 34].take variants.length
        p := { p with tags := (n, .int bits (signed == 1)) :: p.tags,
                       tagValues := (n, tags) :: p.tagValues }
    types := types.push ty
    let .ok l := layout p ty | throw (IO.userError s!"invalid type at {line}")
    let from1 (n : Option Nat) := (n.map Nat.succ).getD 0
    let number := match l.tag with
      | some tag => [tag.offset, tag.bytes, from1 tag.held] ++ tag.values.map from1
      | none => []
    if l.size != size || l.align != align ||
        l.spares ++ l.fields ++ l.variants.flatten ++ number != observed then
      throw (IO.userError s!"layout mismatch at {line}, input {src}, model {repr l}")
