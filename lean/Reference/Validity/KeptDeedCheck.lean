import Reference.Validity.KeptDeedTerms

/-! Assignment in a kept permission slot. The caller supplies
the ordinary equality-hole stage for a local table of captured terms.
The output stores the declared indices, without leaking local numbers
into the continuation. -/
namespace Reference.Validity.KeptDeedCheck
open KeptDeedTerms KeptDeedBind KeptDeedIndex VersionRead VersionPath

-- spec: logic.kept.deed
inductive Operand where
  | omitted
  | moved
  | present (value : Value)

-- spec: logic.kept.deed
structure Input where
  now : Versions
  arg : Operand
  equalities : Book → Solver

-- spec: logic.kept.deed
structure Output where
  source : Option Value
  held : Value

variable (t : Template)

-- spec: logic.kept.deed
def update (v : Versions) (id : Nat) : Value := ⟨id,t.head,t.indices.map (read v)⟩

-- spec: logic.kept.deed perm.value perm.index-eq
inductive Valid : Input → Output → Prop where
  | explicit :
      Proved (eqs (book t v a)) (owned t v a).shape
        (expected (site t v a (eqs (book t v a))) t) →
      Valid ⟨v,.present a,eqs⟩ ⟨none,update t v a.id⟩

-- spec: logic.kept.deed
def run (i : Input) : Except Failure Output :=
  match i.arg with
  | .omitted => .error .missing
  | .moved => .error .unavailable
  | .present a => do
    let s := site t i.now a (i.equalities (book t i.now a))
    let r ← assign s t (.explicit (some (owned t i.now a)))
    return ⟨none,update t i.now r.held.id⟩

-- spec: logic.kept.deed perm.value perm.index-eq
theorem ran (i : Input) (o : Output) : run t i = .ok o ↔ Valid t i o := by
  constructor
  · rcases i with ⟨v,arg,eqs⟩
    cases arg with
    | omitted | moved => intro h; cases h
    | present a =>
      simp only [run,bind_ok,assigned]
      rintro ⟨r,h,g⟩
      cases h with
      | move ok => cases g; exact .explicit ok
  · intro h
    cases h with
    | explicit ok =>
      simp only [run,bind_ok,assigned]
      exact ⟨_,.move ok,rfl⟩

-- spec: logic.kept.deed
def stage := Stage.ofDecision (run t) (Valid t) (ran t)

-- spec: logic.kept.deed
theorem holes (v : Versions) (eqs : Book → Solver) :
    run t ⟨v,.omitted,eqs⟩ = .error .missing ∧
    run t ⟨v,.moved,eqs⟩ = .error .unavailable := ⟨rfl,rfl⟩

-- spec: logic.kept.deed perm.value logic.kept
theorem preserves (i : Input) (h : run t i = .ok o) :
    ∃ a, i.arg = .present a ∧ o.source = none ∧ o.held.id = a.id ∧
      o.held.head = t.head ∧ o.held.indices = t.indices.map (read i.now) := by
  cases (ran ..).mp h
  exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.kept.deed perm.index-eq logic.kept
theorem difference (a : Value) (v : Versions) (eqs : Book → Solver)
    (h : run t ⟨v,.present a,eqs⟩ = .ok o) (n : Nat)
    (x : a.indices[n]? = some term) (y : t.indices[n]? = some p)
    (ne : term ≠ read v p) :
    let b := book t v a
    (eqs b).valid (number b term,number b (read v p)) () := by
  cases (ran ..).mp h with
  | explicit valid =>
    exact necessary _ _ _ _ n x y ne ((assigned ..).mpr (.move valid))

end Reference.Validity.KeptDeedCheck
