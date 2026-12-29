import Reference.Validity.YieldPass

/-! A normalized frame stores each shared observation and retained part itself. Only exclusive positions take a replacement. Addresses name the original storage and its exact extent, including empty slices. -/
namespace Reference.Validity.RestFrame
open YieldBase

-- spec: fn.accessor.restore core.check.release
structure Address where
  origin : Nat
  path : List Nat
  offset : Nat
  extent : Nat
  deriving DecidableEq

variable {V : Type}

-- spec: fn.accessor.restore core.check.release
structure Part (V : Type) where
  atHome : Address
  role : Option Loan
  entry : V

-- spec: fn.accessor.restore core.check.release
abbrev Store (V : Type) := List (Address × V)

-- spec: fn.accessor.restore core.check.release
abbrev Endings (V : Type) := List (Address × Option V)

-- spec: fn.accessor.restore core.check.release
def initial (fs : List (Part V)) : Store V :=
  fs.map fun p => (p.atHome,p.entry)

-- spec: fn.accessor.restore core.check.release
def changed (p : Part V) := p.role = some Loan.exclusive

-- spec: fn.accessor.restore core.check.release
inductive Fits : List (Part V) → Store V → Prop where
  | nil : Fits [] []
  | fixed : ¬changed p → Fits fs xs → Fits (p :: fs) ((p.atHome,p.entry) :: xs)
  | write : changed p → Fits fs xs → Fits (p :: fs) ((p.atHome,v) :: xs)

-- spec: fn.accessor.restore core.check.release
theorem unchanged (fs : List (Part V)) : Fits fs (initial fs) := by
  induction fs with
  | nil => exact .nil
  | cons p ps ih =>
    by_cases h : p.role = some Loan.exclusive
    · exact .write h ih
    · exact .fixed h ih

-- spec: fn.accessor.restore core.check.release
theorem footprint {xs : Store V} (h : Fits fs xs) :
    xs.map Prod.fst = fs.map Part.atHome ∧ xs.length = fs.length := by
  induction h <;> simp_all

-- spec: fn.accessor.restore core.check.release
theorem location {i : Nat} {xs : Store V} (h : Fits fs xs) (part : fs[i]? = some p) :
    ∃ v, xs[i]? = some (p.atHome,v) ∧ (¬changed p → v = p.entry) := by
  induction h generalizing i with
  | nil => simp at part
  | fixed no _ ih | write no _ ih =>
    cases i with
    | zero =>
      simp at part; subst p
      first | exact ⟨_,rfl,fun _ => rfl⟩ | exact ⟨_,rfl,fun n => (n no).elim⟩
    | succ i => exact ih (by simpa using part)

-- spec: fn.accessor.restore core.check.release
def receipts : List (Part V) → Store V → Endings V
  | p :: fs, (_,v) :: xs =>
    if p.role = some .exclusive then (p.atHome,some v) :: receipts fs xs
    else receipts fs xs
  | _,_ => []

-- spec: fn.accessor.restore core.check.release
theorem whole {xs : Store V} (h : Fits fs xs) :
    (receipts fs xs).map Prod.fst =
      (fs.filter (fun p => decide (p.role = some .exclusive))).map Part.atHome ∧
    ∀ z ∈ receipts fs xs, z.2 ≠ none := by
  induction h with
  | nil => simp [receipts]
  | fixed no _ ih => unfold changed at no; simp [receipts,no,ih.1]; exact fun _ _ => ih.2 _
  | write yes _ ih => unfold changed at yes; simp [receipts,yes,ih.1]; exact fun _ _ => ih.2 _

-- spec: fn.accessor.restore core.check.release
theorem current {p : Part V} (w : changed p) (v : V) (fs : List (Part V)) (xs : Store V) :
    receipts (p :: fs) ((p.atHome,v) :: xs) = (p.atHome,some v) :: receipts fs xs := by
  unfold changed at w
  rw [receipts,ite_eq_left w]

end Reference.Validity.RestFrame
