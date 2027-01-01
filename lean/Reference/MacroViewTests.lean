/-! RFC 0016. The arguments and generic captures of a private computation
already have handles. Field identities occupy a separate interval after
those inputs. Reordering a view moves the handles, never their meanings.
An output constructor can refer only to this view and its own receiver. -/
namespace Reference.MacroView

structure View where
  inputs : Nat
  size : Nat

def View.fields (v : View) : List Nat := List.range' v.inputs v.size

def View.ordinal (v : View) (h : Nat) : Option Nat :=
  if v.inputs ≤ h ∧ h < v.inputs + v.size then some (h - v.inputs) else none

theorem roundTrip (v : View) (i : Nat) (inside : i < v.size) :
    v.ordinal (v.inputs + i) = some i := by
  unfold View.ordinal
  split <;> first | omega | simp

theorem distinct (v : View) (h : Nat) (argument : h < v.inputs) :
    v.ordinal h = none := by
  unfold View.ordinal
  split <;> first | omega | rfl

theorem exact (v : View) (h i : Nat) (ok : v.ordinal h = some i) :
    h = v.inputs + i ∧ i < v.size := by
  unfold View.ordinal at ok
  split at ok
  · injection ok with eq
    omega
  · contradiction

def check (v : View) (receiver : Nat) (hs : List Nat) : Bool :=
  receiver < v.inputs && hs.all (fun h => (v.ordinal h).isSome) &&
    hs.mergeSort == v.fields

#guard check ⟨3, 0⟩ 1 []
#guard check ⟨3, 3⟩ 1 [5, 4, 3]
#guard !check ⟨3, 3⟩ 1 [3, 4, 4]
#guard !check ⟨3, 3⟩ 1 [3, 4]
#guard !check ⟨3, 3⟩ 1 [3, 4, 6]
#guard !check ⟨3, 3⟩ 3 [3, 4, 5]

private def exercise : Nat → Nat → Bool
  | 0, _ => true
  | k+1, seed =>
    let s := (1664525 * seed + 1013904223) % 4294967296
    let v := View.mk (s % 8 + 2) ((s / 8) % 32)
    check v 1 v.fields.reverse && !check v 1 (1 :: v.fields) &&
      !check v 1 (v.fields ++ [v.inputs + v.size]) && exercise k s

#guard exercise 128 17
end Reference.MacroView
