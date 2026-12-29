import Reference.Validity.KeptProofProgram
import Reference.Validity.LoopExitBindings

/-! A parameter is a column in the loop signature. Keep the caller's
term at each edge, even when different arguments prove the same type.
Keys range over resolved declarations in scope outside the loop. The
incoming sites carry checked values after any explicit transport. -/
namespace Reference.Validity.CarryParameter
open VersionRead VersionPath JoinFactFresh LoopExitBindings

-- spec: elab.kept
structure Value (V : Type) where
  term : V
  type : Statement

-- spec: elab.kept
structure Site (K V : Type) where
  now : Versions
  locals : K → Value V

-- spec: elab.kept
abbrev Input (K V : Type) := Loop K (Site K V)

-- spec: elab.kept
structure Top where
  outer : Versions
  listed : Place → Option Nat

-- spec: elab.kept
def version (t : Top) : Versions := fun a => (t.listed a).getD (t.outer a)

-- spec: elab.kept logic.version
theorem listed (t : Top) (a : Place) (n : Nat) (h : t.listed a = some n) :
    version t a = n := by simp [version,h]

-- spec: elab.kept logic.version
theorem unchanged (t : Top) (a : Place) (h : t.listed a = none) :
    version t a = t.outer a := by simp [version,h]

-- spec: elab.kept
structure Column (K V : Type) where
  key : K
  parameter : Statement
  entry : V
  edges : List (Option V)

variable {K V : Type} (p : K → Fact) (t : Top)

-- spec: elab.kept
def argument (k : K) (a : Arm K (Site K V)) : Option V :=
  match a.exit with
  | .back => some (a.site.locals k).term
  | _ => none

-- spec: elab.kept
def issue (i : Input K V) (k : K) : Column K V :=
  ⟨k,read (version t) (p k),(i.entry.locals k).term,i.edges.map (argument k)⟩

-- spec: elab.kept
def Sent (k : K) (a : Arm K (Site K V)) (v : Option V) :=
  (a.exit = .back → v = some (a.site.locals k).term) ∧ (a.exit ≠ .back → v = none)

-- spec: elab.kept
theorem sent (k : K) (a : Arm K (Site K V)) (v : Option V) :
    argument k a = v ↔ Sent k a v := by
  unfold argument Sent
  cases a.exit <;> simp [eq_comm]

-- spec: elab.kept
def Listed (i : Input K V) (k : K) (c : Column K V) :=
  c.key = k ∧ c.parameter = read (version t) (p k) ∧ c.entry = (i.entry.locals k).term ∧
  Each (Sent k) i.edges c.edges

-- spec: elab.kept
theorem arguments (k : K) (as : List (Arm K (Site K V))) (vs : List (Option V)) :
    as.map (argument k) = vs ↔ Each (Sent k) as vs := by
  induction as generalizing vs with
  | nil => exact ⟨by rintro rfl; exact .nil,by intro h; cases h; rfl⟩
  | cons a as ih =>
    constructor
    · rintro rfl
      exact .cons ((sent ..).mp rfl) ((ih _).mp rfl)
    · intro h
      cases h with
      | cons head tail => rw [List.map_cons,(sent ..).mpr head,(ih _).mpr tail]

-- spec: elab.kept
theorem issued (i : Input K V) (k : K) (c : Column K V) :
    issue p t i k = c ↔ Listed p t i k c := by
  cases c
  rw [issue,Column.mk.injEq,arguments,Listed]
  simp only [eq_comm]

end Reference.Validity.CarryParameter
