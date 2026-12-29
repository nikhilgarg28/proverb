import Reference.Validity.JoinResume

/-! Check the body in the header formed on entry. Its actual transfers
are the inputs to the back-edge and break judgments. Adding all back
edges cannot alter the header already used for the body. -/
namespace Reference.Validity.JoinSynthesis
open JoinChecked JoinArguments JoinState JoinRows JoinResume JoinLoop

variable {S X Y : Type}

-- spec: core.check.loop
theorem fixed (es : List (Edge S)) (entry : Edge S) (locals : List Local)
    (ok : Each (Class .top (entry::es)) locals rs) :
    rs = locals.map (fun x => (x.home,some (atHome x.home entry))) := by
  induction ok with
  | nil => rfl
  | @cons x r _ _ c _ ih =>
    have eq := c.2
    rw [List.map_cons] at eq
    rw [List.map_cons,ih]
    exact congrArg (fun p => p :: _) (Prod.ext c.1.symm (at_entry eq).1)

-- spec: core.check.loop
theorem stable (check : Checker S) (d : Decl)
    (head : JoinChecked.Valid check .top d [e] start)
    (all : JoinChecked.Valid check .top d (e::rest) final) :
    view d start = view d final := by
  have rows : start.rows = final.rows :=
    (fixed [] e _ head.1.1).trans (fixed rest e _ all.1.1).symm
  exact independent d _ _ rows ((JoinHead.stage d.layout).unique head.2.1 all.2.1)

-- spec: core.check.loop
structure Output (S X Y : Type) where
  body : X
  after : Y
  remaining : List (Transfer S)

variable (check : Checker S) (c : Control)
    (body : Stage Interface (X × List (Transfer S)) Unit)
    (after : Stage Interface Y Unit)

-- spec: core.check.loop
def build (e : Edge S) : Except Unit (Output S X Y) := do
  let start ← run check .top c.head [e]
  let b ← body.check (view c.head start)
  let r ← loop check c ⟨e,b.2⟩
  let y ← after.check (view c.exit r.after)
  return ⟨b.1,y,r.remaining⟩

-- spec: core.check.loop
def Valid (e : Edge S) (o : Output S X Y) :=
  ∃ start xs r, JoinChecked.Valid check .top c.head [e] start ∧
    JoinLoop.Valid check c ⟨e,xs⟩ r ∧
    body.valid (view c.head r.top) (o.body,xs) ∧
    after.valid (view c.exit r.after) o.after ∧ o.remaining = r.remaining

-- spec: core.check.loop
theorem built (e : Edge S) (o : Output S X Y) :
    build check c body after e = .ok o ↔ Valid check c body after e o := by
  simp only [build,bind_ok,checked,Stage.accepts,loop_iff,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨start,h,⟨x,xs⟩,b,r,l,y,t,rfl⟩
    refine ⟨start,xs,r,h,l,?_,t,rfl⟩
    rw [← stable check c.head h l.1]
    exact b
  · rcases o with ⟨x,y,rem⟩
    rintro ⟨start,xs,r,h,l,b,t,eq⟩
    change rem = r.remaining at eq; subst rem
    refine ⟨start,h,(x,xs),?_,r,l,y,t,rfl⟩
    rw [stable check c.head h l.1]
    exact b

-- spec: core.check.loop
def stage : Stage (Edge S) (Output S X Y) Unit :=
  Stage.ofDecision (build check c body after) (Valid check c body after)
    (built check c body after)

-- spec: core.check.loop
theorem pending_exact (ok : Valid check c body after e o) :
    ∃ i xs, body.valid i (o.body,xs) ∧
      ∀ a, a ≠ c.label → ∀ w, addressed a w o.remaining = addressed a w xs := by
  obtain ⟨_,xs,r,_,h,b,_,eq⟩ := ok
  exact ⟨_,xs,b,fun _ m w => by rw [eq]; exact through_inner check c h m w⟩

end Reference.Validity.JoinSynthesis
