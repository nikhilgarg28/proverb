import Reference.Validity.OpeningRecord

/-! Bodies are resolved before instantiation. Binders and occurrences
have fresh rigid identities. Formal parameters alone are slots.
Track the origin of every atom without consulting caller lookup. -/
namespace Reference.Validity.OpeningIdentity
open EquationPattern OpeningRecord
variable {n : Nat}

-- spec: logic.unfold.privacy mod.vis.signature
inductive Mentions (k : Atom) : Expr → Prop where
  | leaf : Mentions k (.leaf k)
  | fn : Mentions k f → Mentions k (.app f x)
  | arg : Mentions k x → Mentions k (.app f x)

-- spec: logic.unfold.privacy mod.vis.signature
theorem both (k : Atom) (f x : Expr) :
    Mentions k (.app f x) ↔ Mentions k f ∨ Mentions k x := by
  constructor
  · intro h
    cases h with
    | fn p => exact .inl p
    | arg p => exact .inr p
  · exact fun h => h.elim Mentions.fn Mentions.arg

-- spec: logic.unfold.privacy
inductive Fixed (k : Atom) : Pattern n → Prop where
  | leaf : Fixed k (.leaf k)
  | fn : Fixed k f → Fixed k (.app f x)
  | arg : Fixed k x → Fixed k (.app f x)

-- spec: logic.unfold.privacy logic.unfold.application
theorem origin (a : Args n) (p : Pattern n) (k : Atom) :
    Mentions k (fill a p) ↔ Fixed k p ∨ ∃ i, InLeft i p ∧ Mentions k (a i) := by
  constructor
  · induction p with
    | slot i => exact fun h => .inr ⟨i,.here,h⟩
    | leaf =>
      intro h
      cases h
      exact .inl .leaf
    | app f x l r =>
      intro h
      cases h with
      | fn h =>
        rcases l h with yes|⟨i,m,here⟩
        · exact .inl (.fn yes)
        · exact .inr ⟨i,.fn m,here⟩
      | arg h =>
        rcases r h with yes|⟨i,m,here⟩
        · exact .inl (.arg yes)
        · exact .inr ⟨i,.arg m,here⟩
  · rintro (fixed|⟨i,slot,arg⟩)
    · induction fixed with
      | leaf => exact .leaf
      | fn _ ih => exact .fn ih
      | arg _ ih => exact .arg ih
    · induction slot with
      | here => exact arg
      | fn _ ih => exact .fn ih
      | arg _ ih => exact .arg ih

-- spec: logic.unfold.privacy logic.unfold.application
theorem preserved (c : OpeningAccess.Caller) (r : Request) (o : Receipt)
    (ok : issue c r = .ok o) (k : Atom) :
    Mentions k o.equation.right ↔ Fixed k r.supply.rhs ∨
      ∃ i, InLeft i r.supply.rhs ∧ Mentions k (r.args i) := by
  rw [((recorded ..).mp ok).2.2.2.2.2,origin]

-- spec: logic.unfold.privacy logic.unfold.application
theorem same (c d : OpeningAccess.Caller) (r : Request) (x y : Receipt)
    (left : issue c r = .ok x) (right : issue d r = .ok y) : x = y := by
  unfold issue at left right
  split at left <;> split at right <;> first | contradiction | exact Except.ok.inj (left.symm.trans right)

end Reference.Validity.OpeningIdentity
