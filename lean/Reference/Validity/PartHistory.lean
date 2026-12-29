import Reference.Validity.PartState

/-! A historical predicate can be arbitrary, and its arguments can contain
projections and updates nested to any depth. Resolved index terms are
fixed. Extending an interpretation at fresh names never changes a prior
observation. Conversely the fresh name is not constrained by old facts. -/
namespace Reference.Validity.PartHistory
open PartState PartContent BundleIndex

-- spec: core.check.call.part
structure Model (A : Type) where
  get : A → Nat → A
  elems : A → A
  atIndex : A → Term → A
  sub : A → Term → Term → A
  put : A → Nat → A → A
  set : A → Term → A → A
  splice : A → Term → Term → A → A
  pred : Nat → List A → Prop

variable {A : Type} (M : Model A)

-- spec: core.check.call.part
def observe (env : Nat → A) : Expr → A
  | .var k => env k
  | .field p i => M.get (observe env p) i
  | .elements p => M.elems (observe env p)
  | .index p i => M.atIndex (observe env p) i
  | .interval p i j => M.sub (observe env p) i j
  | .put p i v => M.put (observe env p) i (observe env v)
  | .set p i v => M.set (observe env p) i (observe env v)
  | .splice p i j v => M.splice (observe env p) i j (observe env v)

-- spec: core.check.call.part
def holds (env : Nat → A) (f : Fact) : Prop :=
  M.pred f.predicate (f.args.map (observe M env))

-- spec: core.check.call.part
def Agrees (k : Nat) (x y : Nat → A) := ∀ i, i < k → x i = y i

variable {x y : Nat → A} {k : Nat}

-- spec: core.check.call.part
theorem same (agree : Agrees k x y) {p : Expr} (h : Earlier k p) :
    observe M x p = observe M y p := by
  induction p with
  | var i => exact agree i (h i (List.mem_singleton_self _))
  | field _ _ ih | elements _ ih | index _ _ ih | interval _ _ _ ih =>
    simp only [observe,ih h]
  | put _ _ _ left right | set _ _ _ left right | splice _ _ _ _ left right =>
    simp only [observe,left (fun i m => h i (List.mem_append_left _ m)),
      right (fun i m => h i (List.mem_append_right _ m))]

-- spec: core.check.call.part
theorem meaning (agree : Agrees k x y) {f : Fact} (h : ∀ a ∈ f.args, Earlier k a) :
    holds M x f ↔ holds M y f := by
  have e : f.args.map (observe M x) = f.args.map (observe M y) :=
    List.map_congr_left fun a ha => same M agree (h a ha)
  unfold holds
  rw [e]

-- spec: core.check.call.part
inductive Changes : State → List Request → State → Prop where
  | nil : Changes s [] s
  | cons : change s q = .ok o → Changes o.state qs t → Changes s (q :: qs) t

-- spec: core.check.call.part
theorem sequence {s t : State} {qs : List Request} (h : Scoped s)
    (steps : Changes s qs t) :
    Scoped t ∧ t.facts = s.facts ∧ t.fresh = s.fresh + qs.length ∧
    ∀ x y : Nat → A, Agrees s.fresh x y →
      ∀ f ∈ s.facts, f ∈ t.facts ∧ (holds M x f ↔ holds M y f) := by
  have structural : Scoped t ∧ t.facts = s.facts ∧ t.fresh = s.fresh + qs.length := by
    induction steps with
    | nil => exact ⟨h,rfl,rfl⟩
    | cons step _ ih =>
      obtain ⟨ok,fs,k⟩ := preserves step h
      obtain ⟨ok',fs',k'⟩ := ih ok
      exact ⟨ok',fs'.trans fs,by rw [k',k,List.length_cons]; omega⟩
  obtain ⟨ok,fs,k⟩ := structural
  exact ⟨ok,fs,k,fun _ _ agree f hf =>
    ⟨fs.symm ▸ hf,meaning M agree (h.2 f hf)⟩⟩

-- spec: core.check.call.part
theorem independent {s : State} {q : Request} {o : Output}
    (h : Scoped s) (ok : change s q = .ok o) (env : Nat → A) (v : A) :
    ∃ y, Agrees s.fresh env y ∧ observe M y (.var s.fresh) = v ∧
      ∀ f ∈ s.facts, f ∈ o.state.facts ∧ (holds M env f ↔ holds M y f) := by
  let y := fun i => if i = s.fresh then v else env i
  have eq : Agrees s.fresh env y := fun i lt => by simp [y,Nat.ne_of_lt lt]
  exact ⟨y,eq,by simp [observe,y],(sequence M h (.cons ok .nil)).2.2.2 env y eq⟩

end Reference.Validity.PartHistory
