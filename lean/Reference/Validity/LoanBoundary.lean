import Reference.Validity.LoanSource

/-! The alternative to assembling separate places is a
single loan of the whole tuple, checked by the ordinary place
judgment for that parameter. A whole place needs no extra terms,
even at a type whose proof fields would forbid splitting. -/
namespace Reference.Validity.LoanBoundary
open LoanShape LoanSource
open PermissionPlan (Mode)

-- spec: values.place.tuple.proofs
inductive Request where
  | single (id : Nat)
  | parts (s : Source)

-- spec: values.place.tuple.proofs
inductive Result where
  | single (id : Nat)
  | parts (g : Group (Option Nat))

variable (ordinary : Stage (Mode × Nat) Unit Unit) (m : Mode) (xs : Rows)

-- spec: values.place.tuple.proofs
inductive Allowed : Request → Result → Prop where
  | single : m ≠ .take → ordinary.valid (m,i) () → Allowed (.single i) (.single i)
  | parts : Valid m xs s g → Allowed (.parts s) (.parts g)

-- spec: values.place.tuple.proofs
def choose : Request → Except Unit Result
  | .single i =>
    if m ≠ .take then (ordinary.check (m,i)).map (fun _ => .single i) else .error ()
  | .parts s => Result.parts <$> split m xs s

-- spec: values.place.tuple.proofs
theorem chosen (q : Request) (r : Result) :
    choose ordinary m xs q = .ok r ↔ Allowed ordinary m xs q r := by
  constructor
  · cases q with
    | single i =>
      rw [choose,guard_success]
      rintro ⟨a,b⟩
      cases h : ordinary.check (m,i) with
      | error => rw [h] at b; cases b
      | ok u => cases u; rw [h] at b; cases b; exact .single a ((Stage.accepts ..).mp h)
    | parts s =>
      simp only [choose,map_ok,separated]
      rintro ⟨_,h,rfl⟩; exact .parts h
  · intro h
    cases h with
    | single a p => rw [choose,ite_eq_left a,(Stage.accepts ..).mpr p]; rfl
    | parts p => rw [choose,(separated ..).mpr p]; rfl

-- spec: values.place.tuple.proofs
def stage := Stage.ofDecision (choose ordinary m xs) (Allowed ordinary m xs) (chosen ordinary m xs)

-- spec: values.place.tuple.proofs
def NeedsWhole :=
  ghost xs = true ∨ (m = .write ∧ proofs xs ≠ []) ∨ places xs = 0

-- spec: values.place.tuple.proofs
theorem only_whole (reason : NeedsWhole m xs) (q : Request) (r : Result) :
    (stage ordinary m xs).check q = .ok r ↔
    ∃ i, q = .single i ∧ r = .single i ∧ m ≠ .take ∧ ordinary.valid (m,i) () := by
  rw [Stage.accepts]
  constructor
  · intro h
    cases h with
    | single a b => exact ⟨_,rfl,rfl,a,b⟩
    | parts h =>
      obtain ⟨_,a,b⟩ := h
      obtain ⟨_,_,no,write⟩ := sized m b
      rcases reason with y|⟨rfl,p⟩|u
      · cases no.symm.trans y
      · exact (p (write (by decide))).elim
      · exact (Nat.ne_of_gt a u).elim
  · rintro ⟨_,rfl,rfl,a,b⟩; exact .single a b

-- spec: values.place.tuple.proofs
theorem logical (h : ghost xs = true) (s : Source) :
    (stage ordinary m xs).check (.parts s) = .error () := by
  rw [Stage.errors]; rintro ⟨_,p⟩
  obtain ⟨_,e,_⟩ := (only_whole ordinary m xs (.inl h) ..).mp ((Stage.accepts ..).mpr p)
  cases e

-- spec: values.place.tuple.proofs
theorem exclusive (h : proofs xs ≠ []) (s : Source) :
    (stage ordinary .write xs).check (.parts s) = .error () := by
  rw [Stage.errors]; rintro ⟨_,p⟩
  obtain ⟨_,e,_⟩ := (only_whole ordinary .write xs (.inr (.inl ⟨rfl,h⟩)) ..).mp
    ((Stage.accepts ..).mpr p)
  cases e

-- spec: values.place.tuple.proofs
theorem shared (s : Source) (g : Group (Option Nat)) :
    (stage ordinary .read xs).check (.parts s) = .ok (.parts g) ↔
      (LoanSource.stage .read xs).check s = .ok g := by
  rw [Stage.accepts,Stage.accepts]
  exact ⟨fun h => by cases h; assumption,Allowed.parts⟩

end Reference.Validity.LoanBoundary
