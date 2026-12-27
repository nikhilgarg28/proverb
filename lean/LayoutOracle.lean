import Proverb.CoreSpec.Layout

/-!
Read batches of type declarations from the layout differential test.
Each line describes a type using indices of earlier types, followed by
the native size, alignment and offsets. Recompute these using the model.
-/

open Proverb.CoreSpec.Erase Proverb.CoreSpec.Layout

def main : IO Unit := do
  let input ← IO.getStdin
  let mut p : IProgram := { statics := [], structs := [], enums := [], functions := [] }
  let mut types : Array IType := #[]
  let mut line := 0
  repeat
    let src ← input.getLine
    if src.isEmpty then break
    line := line + 1
    let some [u64, i, op, a, b, size, align, x, y] :=
        (src.trimAscii.toString.splitOn " ").mapM String.toNat? | throw (IO.userError s!"bad row {line}")
    if i == 4 then
      types := #[.int 8 false, .int 16 false, .u32, .int 64 false]
      p := { statics := [], structs := [], enums := [], functions := [] }
    if i != types.size then throw (IO.userError s!"out of order at {line}")
    let n := toString i
    let t := types[a]!
    let mut ty := IType.unit
    let mut offsets := [x,y]
    match op with
    | 0 =>
      ty := .array t b
      offsets := []
    | 1 | 2 =>
      ty := .struct n
      p := { p with structs := (n, [("a",t), ("b",types[b]!)]) :: p.structs }
      if op == 2 then p := { p with aligned := (n,16) :: p.aligned }
    | _ =>
      ty := .enum n
      p := { p with enums := (n,[("A",[t]), ("B",[types[b]!])]) :: p.enums }
      if op == 3 then p := { p with untagged := n :: p.untagged }
      if op > 4 then p := { p with tags := (n,.int op false) :: p.tags }
    types := types.push ty
    let .ok l := layout {p with scalarAlign := { u64 }} ty
      | throw (IO.userError s!"invalid type at {line}")
    if l.size != size || l.align != align || l.fields ++ l.variants.flatten != offsets then
      throw (IO.userError s!"layout mismatch at {line}, input {src}, model {repr l}")
