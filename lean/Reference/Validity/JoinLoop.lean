import Reference.Validity.JoinChecked

/-! Loop entry is itself an incoming edge. Continue and break
target distinct signatures. Edges directed to an enclosing loop
remain pending, including when the inner loop has no local exit. -/
namespace Reference.Validity.JoinLoop
open JoinJump JoinState JoinArguments JoinChecked

-- spec: core.check.loop
inductive Direction where
  | again | leave
  deriving DecidableEq

-- spec: core.check.loop
structure Transfer (S : Type) where
  label : Nat
  way : Direction
  edge : Edge S

variable {S : Type}

-- spec: core.check.loop
def addressed (label : Nat) (way : Direction) (xs : List (Transfer S)) :=
  (xs.filter fun t => decide (t.label = label) && decide (t.way = way)).map Transfer.edge

-- spec: core.check.loop
def pending (label : Nat) (xs : List (Transfer S)) :=
  xs.filter fun t => decide (t.label ≠ label)

-- spec: core.check.loop
theorem arrives (label : Nat) (way : Direction) (xs : List (Transfer S)) (e : Edge S) :
    e ∈ addressed label way xs ↔ Transfer.mk label way e ∈ xs := by
  rw [addressed,List.mem_map]
  constructor
  · rintro ⟨⟨l,w,q⟩,m,rfl⟩
    simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at m
    obtain ⟨m,rfl,rfl⟩ := m
    exact m
  · exact fun m => ⟨_,List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩

-- spec: core.check.loop
theorem outer (xs : List (Transfer S)) (different : a ≠ b) (w : Direction) :
    addressed a w (pending b xs) = addressed a w xs := by
  unfold addressed pending
  rw [List.filter_filter]
  apply congrArg (List.map Transfer.edge)
  apply List.filter_congr
  intro t _
  by_cases h : t.label = a
  · simp [h,different]
  · simp [h]

-- spec: core.check.loop
structure Control where
  label : Nat
  head : Decl
  exit : Decl

-- spec: core.check.loop
structure Input (S : Type) where
  entry : Edge S
  body : List (Transfer S)

-- spec: core.check.loop
structure Result (S : Type) where
  top : Output S
  after : Output S
  remaining : List (Transfer S)

variable (check : Checker S) (c : Control)

-- spec: core.check.loop
def loop (i : Input S) : Except Unit (Result S) := do
  let top ← run check .top c.head (i.entry :: addressed c.label .again i.body)
  let after ← run check .exit c.exit (addressed c.label .leave i.body)
  return ⟨top,after,pending c.label i.body⟩

-- spec: core.check.loop
def Valid (i : Input S) (r : Result S) :=
  JoinChecked.Valid check .top c.head (i.entry :: addressed c.label .again i.body) r.top ∧
  JoinChecked.Valid check .exit c.exit (addressed c.label .leave i.body) r.after ∧
  r.remaining = pending c.label i.body

-- spec: core.check.loop
theorem loop_iff (i : Input S) (r : Result S) :
    loop check c i = .ok r ↔ Valid check c i r := by
  simp only [loop,bind_ok,checked,pure,Except.pure,Except.ok.injEq,Valid]
  constructor
  · rintro ⟨_,a,_,b,rfl⟩; exact ⟨a,b,rfl⟩
  · rcases r with ⟨t,a,rem⟩
    rintro ⟨u,v,eq⟩
    change rem = _ at eq; subst rem
    exact ⟨_,u,_,v,rfl⟩

-- spec: core.check.loop
def stage : Stage (Input S) (Result S) Unit :=
  Stage.ofDecision (loop check c) (Valid check c) (loop_iff check c)

-- spec: core.check.loop
theorem entry (h : Valid check c i r) :
    ∃ out, Admits check (JoinRows.scope c.head.frame r.top.rows)
      c.head.sig i.entry.jump out :=
  JoinChecked.jump check _ _ h.1 List.mem_cons_self

-- spec: core.check.loop
theorem back (h : Valid check c i r) (m : Transfer.mk c.label .again e ∈ i.body) :
    ∃ out, Admits check (JoinRows.scope c.head.frame r.top.rows)
      c.head.sig e.jump out :=
  JoinChecked.jump check _ _ h.1 (.tail _ ((arrives ..).mpr m))

-- spec: core.check.loop
theorem leaving (h : Valid check c i r) (m : Transfer.mk c.label .leave e ∈ i.body) :
    ∃ out, Admits check (JoinRows.scope c.exit.frame r.after.rows)
      c.exit.sig e.jump out :=
  JoinChecked.jump check _ _ h.2.1 ((arrives ..).mpr m)

-- spec: core.check.loop
theorem through_inner (h : Valid check c i r) (different : a ≠ c.label) (w : Direction) :
    addressed a w r.remaining = addressed a w i.body := by
  rw [h.2.2,outer _ different]

-- spec: core.check.loop
theorem common (h : Valid check c i r) (m : Transfer.mk c.label .leave e ∈ i.body)
    {k : Nat} (fact : r.after.proof.context.parameters[k]? = some t) :
    ∃ vs ty x a b, Current e.jump.now c.exit.sig.listed vs ∧ e.jump.args[k]? = some x ∧
      JoinSubstitute.Reads ⟨vs,e.jump.args.take k⟩ t ty ∧ (check ty x).valid a b := by
  rw [(signature check _ _ h.2.1).2] at fact
  exact required check _ _ h.2.1 ((arrives ..).mpr m) fact

end Reference.Validity.JoinLoop
