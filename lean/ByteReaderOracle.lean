import Proverb.Machine.ByteScalars

/-!
Run the actual readers of bytes.value over the differential test's
declarations. Each type can mention earlier ones. Keep only success
or failure at a field boundary, after checking the field's value.
-/

open Proverb.Machine Proverb.Machine.ByteAggregates Proverb.Machine.ByteScalars

private def forget {α : Type} (r : Rule α) : Rule Unit where
  valid := r.valid
  read b := (r.read b).map fun _ => ()
  correct b := by rw [r.correct]; cases r.read b <;> simp

private def fixed {α : Type} (r : Rule α) (size : Nat) :=
  forget (r.fits (· = size))

private def field (rs : Array (Rule Unit)) (i off size : Nat) : Option (Rule Unit) := do
  return (← rs[i]?).field off size

private def reader (rs : Array (Rule Unit)) : List Nat → Option (Rule Unit)
  | [0, size] => some (forget (number size))
  | [1] => some (forget boolean)
  | [2, order] => some (forget (character (order == 1)))
  | [3, limit] => some (forget (text limit))
  | [4, stride, count, i] => do
    return fixed ((← rs[i]?).array stride count) (stride * count)
  | [5, stride, limit, i] => do
    return forget ((← rs[i]?).slice stride limit)
  | [6, size, i, left, a, j, right, b] => do
    let x ← field rs i left a
    let y ← field rs j right b
    return fixed (pair x y) size
  | [7, size, off, t, i, a, u, j, b] => do
    guard (t < 256 && u < 256 && t != u)
    let x ← field rs i off a
    let y ← field rs j off b
    let tag := (checked fun bs => bs == [.data t.toUInt8] || bs == [.data u.toUInt8]).field 0 1
    let payload := fun k => if k == [.data t.toUInt8] then x else y
    return fixed (tagged tag (payload := fun _ => Unit) fun k => payload k.val) size
  | [8] => some (forget (unit.guard (fun _ => False) (fun _ => false) (by simp)))
  | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  let mut rs := #[]
  let mut line := 0
  let mut count := 0
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    line := line + 1
    let some cols := (row.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError s!"bad number at row {line}")
    match cols with
    | 0 :: args =>
      let some rule := reader rs args | throw (IO.userError s!"bad type at row {line}")
      rs := rs.push rule
    | 1 :: i :: expected :: bytes =>
      let some rule := rs[i]? | throw (IO.userError s!"unknown type at row {line}")
      unless expected < 2 && bytes.all (· < 256) do
        throw (IO.userError s!"bad test at row {line}")
      let got := (rule.read (bytes.map fun b => .data b.toUInt8)).isSome
      unless got == (expected == 1) do
        throw (IO.userError s!"byte validity differs at row {line} for type {i} on {bytes}")
      count := count + 1
    | _ => throw (IO.userError s!"bad row {line}")
  IO.println s!"{rs.size} types, {count} reads"
