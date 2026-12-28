import Reference.Validity.YieldBind

/-! The projection onto one result slot at handoff. The payload
can contain the entire parent hold, including the remaining views
and the obligation to restore them. Passing the place does not
consume it. Only a group restoration can end the live interval. -/
namespace Reference.Validity.YieldPass
open YieldBase YieldOrigin

-- spec: values.alias.result core.check.accessor.pass fn.accessor.final
structure Source (A : Type) where
  root : Expr
  hold : A
  content : Nat

-- spec: values.alias.result core.check.accessor.pass fn.accessor.final
structure Live (A : Type) where
  entry : Source A
  mode : Loan
  current : Nat

variable {A : Type}

-- spec: values.alias.result core.check.accessor.pass fn.accessor.final
def start (m : Loan) (s : Source A) : Live A := ⟨s,m,s.content⟩

-- spec: values.alias.result core.check.accessor.pass fn.accessor.final
def pass (m : Loan) (s : Source A) : Except Unit (Live A) :=
  if valid s.root m then .ok (start m s) else .error ()

-- spec: values.alias.result core.check.accessor.pass fn.accessor.final
def Passes (m : Loan) (s : Source A) (v : Live A) :=
  Rooted s.root m ∧ v.entry = s ∧ v.mode = m ∧ v.current = s.content

-- spec: values.alias.result core.check.accessor.pass fn.accessor.final
theorem passed (m : Loan) (s : Source A) (v : Live A) :
    pass m s = .ok v ↔ Passes m s v := by
  unfold pass
  constructor
  · split
    · rename_i ok; intro h; cases h; exact ⟨(permitted ..).mp ok,rfl,rfl,rfl⟩
    · intro h; cases h
  · cases v
    simp only [Passes]
    rintro ⟨ok,rfl,rfl,rfl⟩
    rw [ite_eq_left ((permitted ..).mpr ok)]; rfl

-- spec: values.alias.result core.check.accessor.pass fn.accessor.final
def stage (A : Type) (m : Loan) :=
  Stage.ofDecision (pass (A := A) m) (Passes m) (passed m)

-- spec: values.alias.result fn.accessor.origin core.check.accessor.pass
theorem alias (m a : Loan) (e : Expr) (payload : A) (n : Nat) :
    (stage A m).check ⟨.alias a e,payload,n⟩ =
      .ok (start m ⟨.alias a e,payload,n⟩) ↔ Provides a m ∧ Rooted e a := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨h,_⟩; cases h with | alias can ok => exact ⟨can,ok⟩
  · rintro ⟨can,ok⟩; exact ⟨.alias can ok,rfl,rfl,rfl⟩

-- spec: values.alias.result fn.accessor.origin fn.accessor.one core.check.accessor.pass core.check.accessor-def
theorem member (ctx : YieldReturn.Scope) (h : (YieldReturn.stage ctx ds).check ps = .ok v)
    (mem : (m,p) ∈ v.places) (payload : A) (n : Nat) :
    let s := Source.mk (YieldNames.origin ctx.names p) payload n
    (stage A m).check s = .ok (start m s) := by
  apply (Stage.accepts ..).mpr
  exact ⟨YieldNames.rooted _ (YieldReturn.same _ h) mem,rfl,rfl,rfl⟩

-- A surrounding accessor may return the place after writing it.
-- The new receipt records that later value. Its retained payload
-- still contains the original live view and its entry observation.
-- spec: values.alias.result core.check.accessor.pass fn.accessor.final
def forward (u : Live A) : Source (Live A) :=
  ⟨.alias u.mode u.entry.root,u,u.current⟩

-- spec: values.alias.result core.check.accessor.pass fn.accessor.final
theorem again {u : Live A} (ok : Rooted u.entry.root u.mode) (can : Provides u.mode m) :
    (stage (Live A) m).check (forward u) = .ok (start m (forward u)) ∧
    (start m (forward u)).entry.hold = u ∧
    (start m (forward u)).entry.content = u.current :=
  ⟨(alias ..).mpr ⟨can,ok⟩,rfl,rfl⟩

end Reference.Validity.YieldPass
