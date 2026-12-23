import Scopes

/-!
Runs the exported resolver on every program of up to five tokens, and
prints the same three numbers as `stage/brute.c` does for the compiled one:
how many lookups, how many found a declaration, and a hash of the answers.
-/
open Proverb

def toList : _root_.List Nat → Proverb.List U32
  | [] => .Nil _
  | n :: r => .Cons _ (if h : Nat.ble n 4294967295 = true then U32.lit n h else U32.lit 0) (toList r)

def toSlice (l : _root_.List Nat) : Slice U32 :=
  if h : Proverb.List.length U32 (toList l) ≤ 18446744073709551615 then ⟨toList l, h⟩
  else ⟨.Nil _, Nat.zero_le _⟩

def kinds := #[1, 2, 3, 3, 4]
def names := #[0, 0, 7, 8, 7]

def main : IO Unit := do
  let mut lookups := 0
  let mut found := 0
  let mut hash : UInt64 := 7
  for len in [0:6] do
    for code in [0:5 ^ len] do
      let digits := (_root_.List.range len).map fun x => code / 5 ^ x % 5
      let ks := toSlice (digits.map (kinds[·]!))
      let ns := toSlice (digits.map (names[·]!))
      for i in [0:len + 1] do
        for name in [U32.lit 7, U32.lit 8] do
          let at_ : U64 := if h : Nat.ble i 18446744073709551615 = true then U64.lit i h else U64.lit 0
          let answer ← match scopes.resolve (len + 1) ks ns at_ name with
            | .ret (.Some _ j) => found := found + 1; pure (j.1 + 1)
            | .ret (.None _) => pure 0
            | .fault => throw (IO.userError "undefined behaviour")
            | .fuel => throw (IO.userError "did not finish in one turn per token")
          lookups := lookups + 1
          hash := hash * 31 + answer.toUInt64
  IO.println s!"{lookups} lookups, {found} found a declaration, hash {hash}"
