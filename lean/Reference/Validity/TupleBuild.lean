import Reference.Validity.TupleOperand

/-! Check one component at a time. Both the evidence available to
the provider and the substitution for the expected type grow with
the checked prefix. The simultaneous specification below can only
use the whole tuple for substitution, never for evidence. -/
namespace Reference.Validity.TupleBuild
open TupleReads TupleValues TupleOperand
open VersionRead (refs)

variable (p : Rules) (w : World)

-- spec: types.tuple.dependent types.struct.dependent
inductive Builds (see : List Value → List Value) :
    List Value → List Field → List Input → List Value → Prop where
  | nil : Builds see pre [] [] []
  | cons : Accepts p ⟨pre,expected w (see pre) x⟩ a v →
      Builds see (pre ++ [v]) xs as' vs →
      Builds see pre (x :: xs) (a :: as') (v :: vs)

-- spec: types.tuple.dependent types.struct.dependent
def run (pre : List Value) : List Field → List Input → Except Unit (List Value)
  | [],[] => .ok []
  | x :: xs,a :: args => do
    let v ← TupleOperand.check p ⟨pre,expected w pre x⟩ a
    let vs ← run (pre ++ [v]) xs args
    return v :: vs
  | _,_ => .error ()

-- spec: types.tuple.dependent types.struct.dependent
theorem executed (pre : List Value) (xs : List Field) (args : List Input) (vs : List Value) :
    run p w pre xs args = .ok vs ↔ Builds p w id pre xs args vs := by
  constructor
  · induction xs generalizing pre args vs with
    | nil => cases args <;> intro h <;> cases h; exact .nil
    | cons x xs ih =>
      cases args with
      | nil => intro h; cases h
      | cons a as' =>
        simp only [run,bind_ok,TupleOperand.checked,pure,Except.pure,Except.ok.injEq]
        rintro ⟨_,h,_,g,rfl⟩; exact .cons h (ih _ _ _ g)
  · intro h
    induction h with
    | nil => rfl
    | cons a _ ih => rw [run,bind_ok]; exact ⟨_,(TupleOperand.checked ..).mpr a,by rw [ih]; rfl⟩

-- spec: types.tuple.dependent types.struct.dependent
def stage (pre : List Value) (xs : List Field) :=
  Stage.ofDecision (run p w pre xs) (Builds p w id pre xs) (executed p w pre xs)

-- spec: types.tuple.dependent types.struct.dependent
theorem sizes (h : Builds p w f pre xs args vs) :
    args.length = xs.length ∧ vs.length = xs.length ∧ vs.map kind = xs.map SignatureRows.Part.kind := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a _ ih =>
    have cls := classified _ _ a
    simp [ih.1,ih.2.1,ih.2.2,cls,expected]

-- spec: types.tuple.dependent types.struct.literal
theorem arity {args : List Input} {xs : List Field} (bad : args.length ≠ xs.length) : (stage p w pre xs).check args = .error () := by
  rw [Stage.errors]
  rintro ⟨_,h⟩
  exact bad (sizes p w h).1

-- spec: types.tuple.dependent types.struct.dependent
theorem next (scope : TupleScope.Valid e decl (x :: xs)) :
    Prior decl.length x ∧ TupleScope.Valid e (decl ++ [x]) xs := by
  constructor
  · intro u m i pos
    simpa only [List.append_nil] using
      TupleScope.earlier_only e scope (left := []) (right := xs) rfl m pos
  · intro left y right eq
    rw [List.append_assoc,List.singleton_append]
    exact scope (x :: left) y right (congrArg (x :: ·) eq)

-- spec: types.tuple.dependent types.struct.dependent
def Together (pre : List Value) (xs : List Field) (args : List Input) (vs : List Value) :=
  Builds p w (fun _ => pre ++ vs) pre xs args vs

-- spec: types.tuple.dependent types.struct.dependent
theorem simultaneous {pre : List Value} (scope : TupleScope.Valid e decl xs) (size : pre.length = decl.length)
    (args : List Input) (vs : List Value) :
    Builds p w id pre xs args vs ↔ Together p w pre xs args vs := by
  induction xs generalizing pre decl args vs with
  | nil =>
    constructor <;> intro h <;> cases h <;> exact .nil
  | cons x xs ih =>
    obtain ⟨before,tail⟩ := next scope
    rw [← size] at before
    have length (v : Value) : (pre ++ [v]).length = (decl ++ [x]).length := by simp [size]
    constructor
    · intro h; cases h with
      | @cons _ _ _ v _ _ vs a b =>
        apply Builds.cons
        · rw [stable w pre (v :: vs) before]; exact a
        · have h := (ih tail (length v) _ _).mp b
          simp only [Together,List.append_assoc,List.singleton_append] at h
          exact h
    · intro h; cases h with
      | @cons _ _ _ v _ _ vs a b =>
        apply Builds.cons
        · rw [stable w pre (v :: vs) before] at a; exact a
        · apply (ih tail (length v) _ _).mpr
          simp only [Together,List.append_assoc,List.singleton_append]
          exact b

-- spec: types.tuple.dependent types.struct.dependent
theorem agrees {pre : List Value} (scope : TupleScope.Valid e decl xs) (size : pre.length = decl.length)
    (args : List Input) (vs : List Value) :
    (stage p w pre xs).check args = .ok vs ↔ Together p w pre xs args vs :=
  (Stage.accepts ..).trans (simultaneous p w scope size args vs)

-- spec: types.tuple.dependent types.struct.dependent
theorem position (h : Builds p w id pre xs args vs) {i : Nat} (pos : xs[i]? = some x) :
    ∃ a v, args[i]? = some a ∧ vs[i]? = some v ∧
      Accepts p ⟨pre ++ vs.take i,expected w (pre ++ vs.take i) x⟩ a v := by
  induction h generalizing i with
  | nil => cases pos
  | cons a _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
      cases pos
      rw [List.take_zero,List.append_nil]
      exact ⟨_,_,rfl,rfl,a⟩
    | succ j =>
      have g := ih pos
      simp only [List.append_assoc,List.singleton_append] at g
      exact g

-- spec: types.tuple.dependent types.struct.literal
theorem discharged (h : Builds p w id pre xs args vs) {i : Nat}
    (pos : xs[i]? = some x) (hole : args[i]? = some .hole) :
    x.kind = .proof ∧ ∃ t, vs[i]? = some (.proof t) ∧
      p.prove.valid ⟨pre ++ vs.take i,expected w (pre ++ vs.take i) x⟩ t := by
  obtain ⟨_,_,a,b,g⟩ := position p w h pos
  cases Option.some.inj (hole.symm.trans a)
  obtain ⟨k,t,f,rfl⟩ := (obligation ..).mp g
  exact ⟨k,t,b,f⟩

end Reference.Validity.TupleBuild
