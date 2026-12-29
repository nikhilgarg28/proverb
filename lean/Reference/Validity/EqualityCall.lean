import Reference.Validity.EqualityEntry

/-! Comparison after evaluating both operands to readable places.
The type identities come from the resolved program. Shared arguments
can alias. The method sees only the two values, and the return carries
the unchanged store, including any unobserved representation data. -/
namespace Reference.Validity.EqualityCall
open Reference.Validity.Structural Equality

-- spec: gen.std.equality values.modes.operators
inductive Mode where
  | shared | exclusive | owned

-- spec: gen.std.equality values.modes.operators
structure Call where
  ty : Nat
  left : Mode
  right : Mode

-- spec: gen.std.equality values.modes.operators
def prepare (types : Nat × Nat) : Except Unit Call :=
  if types.1 = types.2 then .ok ⟨types.1,.shared,.shared⟩ else .error ()

-- spec: gen.std.equality values.modes.operators
theorem prepared (types : Nat × Nat) (call : Call) :
    prepare types = .ok call ↔ types.1 = types.2 ∧
      call.ty = types.1 ∧ call.left = .shared ∧ call.right = .shared := by
  cases call
  simp [prepare,eq_comm]
  split <;> simp_all [eq_comm]

-- spec: gen.std.equality values.modes.operators
def prepareStage : Stage (Nat × Nat) Call Unit :=
  Stage.ofDecision prepare (fun types call => types.1 = types.2 ∧
    call.ty = types.1 ∧ call.left = .shared ∧ call.right = .shared) prepared

variable {R S M State : Type} (v : View R S M)

/-- The read projection supplies values for readable places at the
resolved common type. The store can also include unrelated types,
permissions, padding and backing storage. -/
-- spec: gen.std.equality values.modes.operators
structure Operands (R State : Type) where
  left : State → R
  right : State → R
  state : State

-- spec: gen.std.equality gen.std
def Equivalent (a : Operands R State) : Prop :=
  v.rel (v.model (v.snap (a.left a.state))) (v.model (v.snap (a.right a.state)))

-- spec: gen.std.equality gen.std values.modes.operators
def evaluate (a : Operands R State) : Bool × State :=
  (v.eq (a.left a.state) (a.right a.state),a.state)

-- spec: gen.std.equality gen.std values.modes.operators
theorem evaluated (a : Operands R State) (method : Needs v .partialEq) (out : Bool × State) :
    evaluate v a = out ↔ (out.1 = true ↔ Equivalent v a) ∧ out.2 = a.state := by
  rcases out with ⟨b,s⟩
  simp only [evaluate,Equivalent,Prod.mk.injEq,← method.2 _ _]
  cases b <;> cases v.eq (a.left a.state) (a.right a.state) <;> simp [eq_comm]

-- spec: gen.std.equality gen.std
theorem extensional (p : Needs v .partialEq) (a b : Operands R State)
    (left : v.model (v.snap (a.left a.state)) = v.model (v.snap (b.left b.state)))
    (right : v.model (v.snap (a.right a.state)) = v.model (v.snap (b.right b.state))) :
    (evaluate v a).1 = (evaluate v b).1 := by
  have h : Equivalent v a ↔ Equivalent v b := by simp only [Equivalent,left,right]
  have same := (((evaluated v a p _).mp rfl).1.trans h).trans
    ((evaluated v b p _).mp rfl).1.symm
  cases ha : (evaluate v a).1 <;> cases hb : (evaluate v b).1 <;> simp [ha,hb] at same ⊢

-- spec: gen.std.equality gen.std values.modes.operators
def execution (a : Operands R State) :
    Stage (PLift (Needs v .partialEq)) (Bool × State) Unit :=
  Stage.ofDecision (E := Unit) (fun _ => .ok (evaluate v a))
    (fun _ out => (out.1 = true ↔ Equivalent v a) ∧ out.2 = a.state)
    (fun h out => by rw [Except.ok.injEq]; exact evaluated v a h.down out)

-- spec: gen.std.equality gen.std.ordering values.modes.operators
def arguments (I : Type) : Stage ((Nat × Nat) × I) I Unit :=
  Stage.ofDecision
    (fun input => match prepare input.1 with
      | .error _ => .error ()
      | .ok _ => .ok input.2)
    (fun input result => (∃ call, prepareStage.valid input.1 call) ∧ result = input.2)
    (by
      intro input result
      simp only [← prepareStage.accepts]
      unfold prepareStage Stage.ofDecision
      simp only
      cases prepare input.1 <;> simp [Except.mapError,eq_comm])

variable {I : Type} (entry : Stage I (PLift (Needs v .partialEq)) Unit)

-- spec: gen.std.equality gen.std values.modes.operators
def pipeline (a : Operands R State) :
    Stage ((Nat × Nat) × I) (Bool × State) (Sum Unit (Sum Unit Unit)) :=
  (arguments I).thenDo (entry.thenDo (execution v a))

-- spec: gen.std.equality gen.std values.modes.operators
theorem run (a : Operands R State) (types : Nat × Nat) (i : I) (out : Bool × State) :
    (pipeline v entry a).check (types,i) = .ok out ↔
      types.1 = types.2 ∧ (∃ p, entry.valid i p) ∧
      (out.1 = true ↔ Equivalent v a) ∧ out.2 = a.state := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨j,⟨⟨_,same,_⟩,rfl⟩,p,ok,result⟩
    exact ⟨same,⟨p,ok⟩,result⟩
  · rintro ⟨same,⟨p,ok⟩,result⟩
    exact ⟨i,⟨⟨⟨types.1,.shared,.shared⟩,same,rfl,rfl,rfl⟩,rfl⟩,p,ok,result⟩

-- spec: gen.std.equality
theorem rejected (a : Operands R State) (types : Nat × Nat) (i : I) :
    (∃ e, (pipeline v entry a).check (types,i) = .error e) ↔
    types.1 ≠ types.2 ∨ ¬ ∃ p, entry.valid i p := by
  constructor
  · rintro ⟨e,h⟩
    by_cases same : types.1 = types.2
    · right
      rintro ⟨p,ok⟩
      have yes := (run v entry a types i (evaluate v a)).mpr
        ⟨same,⟨p,ok⟩,(evaluated v a p.down _).mp rfl⟩
      simp [h] at yes
    · exact .inl same
  · intro no
    cases h : (pipeline v entry a).check (types,i) with
    | error e => exact ⟨e,rfl⟩
    | ok out =>
      have yes := (run ..).mp h
      exact (no.elim (fun diff => diff yes.1) (fun absent => absent yes.2.1)).elim

end Reference.Validity.EqualityCall
