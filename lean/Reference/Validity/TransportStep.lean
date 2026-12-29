import Reference.Validity.LogicalComparison

/-! A position already chosen among the direct logical arguments of
a type. Argument keys name resolved terms, so two different keys can
denote the same logical value. The evaluator may return a tagged value
to accommodate a heterogeneous argument list. -/
namespace Reference.Validity.TransportStep
open Reference.Validity.Equivalence LogicalComparison

variable {I V : Type} [DecidableEq I] (val : I → V)

-- spec: logic.transport
def change (a b : I) : Nat → List I → Except Unit (List I)
  | _, [] => .error ()
  | 0, x :: xs => if x = a then .ok (b :: xs) else .error ()
  | i+1, x :: xs => (change a b i xs).map (x :: ·)

-- spec: logic.transport
def At (a b : I) (i : Nat) (xs ys : List I) : Prop :=
  ∃ left right, left.length = i ∧ xs = left ++ a :: right ∧ ys = left ++ b :: right

-- spec: logic.transport
theorem changed (a b : I) (i : Nat) (xs ys : List I) :
    change a b i xs = .ok ys ↔ At a b i xs ys := by
  induction i generalizing xs ys with
  | zero =>
    constructor
    · cases xs with
      | nil => simp [change]
      | cons x xs =>
        rw [change]
        split
        · rintro h
          exact ⟨[],xs,rfl,by simp [*],(Except.ok.inj h).symm⟩
        · simp
    · rintro ⟨left,right,len,rfl,rfl⟩
      obtain rfl := List.length_eq_zero_iff.mp len
      simp [change]
  | succ i ih =>
    constructor
    · cases xs with
      | nil => simp [change]
      | cons x xs =>
        rw [change]
        cases h : change a b i xs with
        | error => simp [Except.map]
        | ok rest =>
          intro ok
          obtain ⟨pre,post,len,eq,after⟩ := (ih ..).mp h
          exact ⟨x :: pre,post,by simp [len],by simp [eq],by
            have h' : x :: rest = ys := Except.ok.inj ok
            simp [← h',after]⟩
    · rintro ⟨left,right,len,rfl,rfl⟩
      cases left with
      | nil => contradiction
      | cons x pre =>
        have ok := (ih (pre ++ a :: right) (pre ++ b :: right)).mpr
          ⟨pre,right,Nat.succ.inj len,rfl,rfl⟩
        simp [change,ok,Except.map]

omit [DecidableEq I] in
-- spec: logic.transport
theorem preserves {a b : I} {i : Nat} {xs ys : List I} (atPos : At a b i xs ys)
    (h : val a = val b) : xs.length = ys.length ∧ xs.map val = ys.map val := by
  obtain ⟨pre,post,_,rfl,rfl⟩ := atPos
  simp [h]

/-- The input of the selected step records the conclusion after checking
it against an identity proposition. An unrelated conclusion is refused
by the equation judgment regardless of the quality of its proof. -/
-- spec: logic.transport logic.eq.replace
structure Request where
  pos : Nat
  term : Term I
  proof : Body (∀ a b, asEquation term = .ok (a,b) → val a = val b)

-- spec: logic.transport logic.eq.replace
def applyAt (q : Request val) (xs : List I) : Except Unit (List I) :=
  match asEquation q.term,q.proof.diagnostic with
  | .ok (a,b),none => change a b q.pos xs
  | _,_ => .error ()

-- spec: logic.transport logic.eq.replace
def Valid (q : Request val) (xs ys : List I) : Prop :=
  Supplies q.proof ∧ ∃ a b, q.term = .identity a b ∧ At a b q.pos xs ys

-- spec: logic.transport logic.eq.replace
theorem applied (q : Request val) (xs ys : List I) :
    applyAt val q xs = .ok ys ↔ Valid val q xs ys := by
  unfold applyAt Valid
  rw [body_verdict]
  generalize q.proof.diagnostic = d
  cases h : asEquation q.term with
  | error =>
    have no : ∀ a b, q.term ≠ .identity a b := by
      intro a b bad
      rw [bad] at h
      contradiction
    simp [no]
  | ok ab =>
    rcases ab with ⟨a,b⟩
    have shape : q.term = .identity a b := (equations ..).mp h
    cases d <;> simp [shape,changed,and_assoc]

-- spec: logic.transport logic.eq.replace
def stage (q : Request val) : Stage (List I) (List I) Unit :=
  Stage.ofDecision (applyAt val q) (Valid val q) (applied val q)

omit [DecidableEq I] in
-- spec: logic.transport logic.eq.replace
theorem sound (q : Request val) {xs ys : List I} (ok : Valid val q xs ys) :
    xs.length = ys.length ∧ xs.map val = ys.map val := by
  obtain ⟨provided,a,b,shape,pos⟩ := ok
  have verified : ∀ {P : Prop} {body : Body P}, Supplies body → P :=
    fun {_ _} h => match h with | .proved term => term
  exact preserves val pos (verified provided a b ((equations ..).mpr shape))

end Reference.Validity.TransportStep
