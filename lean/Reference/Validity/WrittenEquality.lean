import Reference.Validity.SignatureView

/-! The test common to U1 and U2 is on resolved syntax. Remove
the markers without substituting any body. This is distinct from
the type seen after elaboration. Binding identities, let reductions
and ordinary equality tests outside this rule come from their own
stages. A use from another declaration has only its expanded type. -/
namespace Reference.Validity.WrittenEquality
open SignatureCall SignatureTree EquationPattern

-- spec: logic.unfold.scope logic.unfold.open
inductive Source where
  | body (term : Term)
  | signature (term : Term) (earlier : List Binding)
  | external (binding : Binding)

-- spec: logic.unfold.scope logic.unfold.open
def term : Source → Term
  | .body t | .signature t _ => t
  | .external b => .plain b.type

-- spec: logic.unfold.scope logic.unfold.open
inductive Removes : Term → Expr → Prop where
  | plain : Removes (.plain e) e
  | app : Removes f g → Removes x y → Removes (.app f x) (.app g y)
  | mark : Removes x y → Removes (.opening s x) y

-- spec: logic.unfold.scope logic.unfold.open
def strip : Term → Expr
  | .plain e => e
  | .app f x => .app (strip f) (strip x)
  | .opening _ x => strip x

-- spec: logic.unfold.scope logic.unfold.open
theorem stripped (t : Term) (e : Expr) : strip t = e ↔ Removes t e := by
  constructor
  · rintro rfl
    induction t with
    | plain => exact .plain
    | app _ _ l r => exact .app l r
    | opening _ _ ih => exact .mark ih
  · intro h
    induction h with
    | plain => rfl
    | app _ _ l r => rw [strip,l,r]
    | mark _ ih => exact ih

-- spec: logic.unfold.scope logic.unfold.open
structure Pair where
  actual : Source
  expected : Source

-- spec: logic.unfold.scope logic.unfold.open
def Same (p : Pair) (e : Expr) :=
  Removes (term p.actual) e ∧ Removes (term p.expected) e

-- spec: logic.unfold.scope logic.unfold.open
def align (p : Pair) : Except Unit Expr :=
  let e := strip (term p.actual)
  if e = strip (term p.expected) then .ok e else .error ()

-- spec: logic.unfold.scope logic.unfold.open
theorem aligned (p : Pair) (e : Expr) : align p = .ok e ↔ Same p e := by
  simp only [align,Same,← stripped]
  split
  · next eq => simp [eq]
  · next ne => simp; exact fun h eq => ne (h.trans eq.symm)

-- spec: logic.unfold.scope logic.unfold.open
theorem mismatch (p : Pair) (u : Unit) : align p = .error u ↔ ¬ ∃ e, Same p e := by
  cases u
  simp [align,Same,← stripped,eq_comm]

-- spec: logic.unfold.scope logic.unfold.open
def stage : Stage Pair Expr Unit :=
  ⟨Same,fun p _ => ¬ ∃ e, Same p e,align,aligned,mismatch⟩

-- spec: logic.unfold.scope logic.unfold.open
theorem reverse (a b : Source) : align ⟨a,b⟩ = align ⟨b,a⟩ := by
  unfold align
  dsimp only
  by_cases eq : strip (term a) = strip (term b)
  · simp [eq]
  · simp [eq,Ne.symm eq]

-- spec: logic.unfold.scope logic.unfold.open
theorem ordinary (t : Term) (none : sites t = []) : check f t = .ok g →
    PublishedOpening.expand g = (strip t,[]) := by
  intro ok
  have deriv := (checked ..).mp ok
  clear ok
  induction deriv with
  | plain => rfl
  | app _ _ l r =>
    obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp none
    simp only [PublishedOpening.expand,strip,l a,r b,List.append_nil]
  | opening => simp [sites] at none

-- spec: logic.unfold.scope logic.unfold.open
theorem origins (b : Binding) (t : Term) (prior : List Binding) :
    term (.external b) = .plain b.type ∧ sites (term (.external b)) = [] ∧
    term (.body t) = t ∧ term (.signature t prior) = t := ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.WrittenEquality
