import Reference.Validity.YieldReturn

/-! The owned operand runs first, as required by RFC 0135.
Once the projections and effects are fixed, origin and separation
consume the same view. Visiting them in either order preserves
every successful output. A failure identifies the violated check. -/
namespace Reference.Validity.YieldOrder
open YieldReturn YieldColumns

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
inductive Test where
  | origin | apart

variable (ctx : Scope)

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
def Needs (v : View) : Test → Prop
  | .origin => YieldNames.Origins ctx.names v
  | .apart => YieldApart.Separate ctx.proofs ctx.live v

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
def unit (t : Test) := match t with
  | .origin => YieldNames.stage ctx.names
  | .apart => YieldApart.stage ctx.proofs ctx.live

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
theorem pass (t : Test) (v w : View) :
    (unit ctx t).check v = .ok w ↔ Needs ctx v t ∧ v = w := by
  cases t <;> exact Stage.accepts ..

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
theorem violation (t : Test) (v : View) :
    (unit ctx t).check v = .error () ↔ ¬ Needs ctx v t := by
  cases t <;> rw [Stage.errors] <;> simp [unit,YieldNames.stage,YieldApart.stage,
    Stage.ofDecision,Needs]

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
def run (v : View) : List Test → Except Test View
  | [] => .ok v
  | t :: ts => match (unit ctx t).check v with
    | .ok w => run w ts
    | .error _ => .error t

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
theorem visited (v w : View) (ts : List Test) :
    run ctx v ts = .ok w ↔ (∀ t ∈ ts, Needs ctx v t) ∧ v = w := by
  induction ts with
  | nil => simp [run]
  | cons t ts ih =>
    rw [run,List.forall_mem_cons]
    cases eq : (unit ctx t).check v with
    | ok x =>
      obtain ⟨ok,rfl⟩ := (pass ..).mp eq
      simp only [ih,ok,true_and]
    | error e =>
      cases e
      simp [(violation ..).mp eq]

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
theorem failed (v : View) (ts : List Test) (e : Test) :
    run ctx v ts = .error e ↔
      ∃ pre post, ts = pre ++ e :: post ∧ (∀ t ∈ pre, Needs ctx v t) ∧ ¬Needs ctx v e := by
  induction ts with
  | nil => simp [run]
  | cons t ts ih =>
    rw [run]
    cases eq : (unit ctx t).check v with
    | ok x =>
      obtain ⟨ok,rfl⟩ := (pass ..).mp eq
      constructor
      · intro h
        obtain ⟨pre,post,rfl,yes,no⟩ := ih.mp h
        exact ⟨t :: pre,post,rfl,List.forall_mem_cons.mpr ⟨ok,yes⟩,no⟩
      · rintro ⟨pre,post,h,yes,no⟩
        cases pre with
        | nil => cases h; contradiction
        | cons => cases h; exact ih.mpr ⟨_,_,rfl,(List.forall_mem_cons.mp yes).2,no⟩
    | error err =>
      cases err
      have bad := (violation ..).mp eq
      constructor
      · intro h; cases h; exact ⟨[],_,rfl,by simp,bad⟩
      · rintro ⟨pre,post,h,yes,no⟩
        cases pre with
        | nil => cases h; rfl
        | cons => cases h; exact (bad ((List.forall_mem_cons.mp yes).1)).elim

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
def checks (ts : List Test) : Stage View View Test where
  valid v w := (∀ t ∈ ts, Needs ctx v t) ∧ v = w
  rejects v e := ∃ pre post, ts = pre ++ e :: post ∧
    (∀ t ∈ pre, Needs ctx v t) ∧ ¬Needs ctx v e
  check v := run ctx v ts
  accepts v w := visited ctx v w ts
  errors v e := failed ctx v ts e

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
def schedule (ds : Layout) (ts : List Test) :=
  ((YieldColumns.stage ds).thenDo (YieldOwned.stage ctx.rights)).thenDo (checks ctx ts)

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
theorem agrees (ds : Layout) (ts : List Test) (all : ∀ t, t ∈ ts)
    (ps : List Piece) (v : View) :
    (schedule ctx ds ts).check ps = .ok v ↔ (YieldReturn.stage ctx ds).check ps = .ok v := by
  rw [accepted,Stage.accepts]
  constructor
  · rintro ⟨_,⟨_,a,b,rfl⟩,c,rfl⟩
    exact ⟨a,b,c _ (all .origin),c _ (all .apart)⟩
  · rintro ⟨a,b,c,d⟩
    refine ⟨_,⟨_,a,b,rfl⟩,?_,rfl⟩
    intro t _
    cases t
    · exact c
    · exact d

end Reference.Validity.YieldOrder
