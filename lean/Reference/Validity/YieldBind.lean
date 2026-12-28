import Reference.Validity.YieldOrder

/-! Extend an existing resolution at a fresh name. The same
source path enters the derivation and the live reservations.
Call results have fresh names even if their declarations and
borrowed inputs coincide. -/
namespace Reference.Validity.YieldBind
open YieldBase YieldOrigin YieldColumns YieldReturn YieldNames

-- spec: fn.accessor.origin core.check.accessor-def core.check.hold values.alias.exclusive
def reserve (ctx : Scope) (name : Nat) (m : Loan) (p : SepPath.Place) : Scope :=
  {ctx with
    names := fun i => if i = name then .alias m (origin ctx.names p) else ctx.names i
    live := ⟨p,mode m⟩ :: ctx.live}

-- spec: fn.accessor.origin core.check.accessor-def core.check.hold values.alias.exclusive
theorem reserved (ctx : Scope) (name : Nat) (m : Loan) (p : SepPath.Place) :
    (reserve ctx name m p).names name = .alias m (origin ctx.names p) ∧
    (reserve ctx name m p).live = ⟨p,mode m⟩ :: ctx.live := by simp [reserve]

-- spec: fn.accessor.origin core.check.accessor-def core.check.hold values.alias.exclusive
theorem other (ne : i ≠ name) :
    (reserve ctx name m p).names i = ctx.names i := by simp [reserve,ne]

-- spec: fn.accessor.origin core.check.accessor-def core.check.hold values.alias.result
theorem through (ctx : Scope) (name : Nat) (m a : Loan) (p : SepPath.Place) (xs : SepPath.Path) :
    Rooted (origin (reserve ctx name m p).names ⟨name,xs⟩) a ↔
      Provides m a ∧ Rooted (origin ctx.names p) m := by
  rw [origin,projection]
  simp only [reserve,ite_true]
  constructor
  · intro h; cases h with | alias b ok => exact ⟨b,ok⟩
  · exact fun ⟨b,ok⟩ => .alias b ok

-- spec: fn.accessor.origin core.check.accessor-def core.check.accessor core.check.accessor.pass
def inputs (env : Env) (ps : List Port) := ps.map (fun p => (p.1,origin env p.2))

-- spec: fn.accessor.origin core.check.accessor-def core.check.accessor core.check.accessor.pass
def invoke (ctx : Scope) (outputs : Nat → Option Loan) (ps : List Port) : Scope :=
  {ctx with
    names := fun i => match outputs i with
      | some a => .call a (inputs ctx.names ps)
      | none => ctx.names i
    live := ps.map YieldApart.access ++ ctx.live}

-- spec: fn.accessor.origin core.check.accessor-def core.check.accessor core.check.accessor.pass
theorem nested (ctx : Scope) (outputs : Nat → Option Loan) (ps : List Port)
    (named : outputs i = some a) (h : Rooted ((invoke ctx outputs ps).names i) m)
    (mem : p ∈ ps) : Rooted (origin ctx.names p.2) p.1 := by
  simp only [invoke,named] at h
  cases h with
  | call _ _ all => exact all (p.1,origin ctx.names p.2) (List.mem_map.mpr ⟨p,mem,rfl⟩)

-- spec: fn.accessor.one core.check.accessor-def core.check.hold core.check.accessor
theorem held (ctx : Scope) (outputs : Nat → Option Loan) (ps : List Port)
    (mem : p ∈ ps) : YieldApart.access p ∈ (invoke ctx outputs ps).live :=
  List.mem_append_left _ (List.mem_map.mpr ⟨p,mem,rfl⟩)

end Reference.Validity.YieldBind
