import Reference.Validity.RestSlots

/-! The pre-release access environment agrees with the call reservations. An invalid tuple cannot reach the restoration check. A second forwarding preserves the original certification. -/
namespace Reference.Validity.RestConnect
open RestAccess RestTransfer RestFrame RestLaw RestTypes RestChecks YieldPass

-- spec: fn.accessor.restore
theorem invoked (ctx : YieldReturn.Scope) (outputs : Nat → Option YieldBase.Loan)
    (g : Held V) (prior : g.earlier = ctx.live) :
    live g = (YieldBind.invoke ctx outputs g.inputs).live ∧
    ∀ p ∈ g.inputs, YieldApart.access p ∈ live g := by
  have eq : live g = (YieldBind.invoke ctx outputs g.inputs).live := by
    rw [live,prior]; rfl
  exact ⟨eq,fun _ m => eq.symm ▸ YieldBind.held _ _ _ m⟩

-- spec: fn.accessor.restore
theorem overlap (proof : Decidable (Safe (any Nat) (RestCases.two 0 0))) :
    (RestDefinition.stage
      ⟨YieldExamples.parent,YieldAliases.both,whereAt,any Nat,RestCases.two 0 0⟩ proof).check
      (YieldAliases.pair YieldExamples.a YieldExamples.a) = .error (.inl (.inr ())) := rfl

-- spec: fn.accessor.restore
theorem again {u : Live Group} (ok : YieldOrigin.Rooted u.entry.root u.mode)
    (can : YieldBase.Provides u.mode m) :
    let w := start m (forward u)
    (YieldPass.stage (Live Group) m).check (forward u) = .ok w ∧
    w.entry.hold.entry.hold = u.entry.hold ∧
    Safe w.entry.hold.entry.hold.types w.entry.hold.entry.hold.cut :=
  ⟨(YieldPass.again ok can).1,rfl,u.entry.hold.proved⟩

end Reference.Validity.RestConnect
