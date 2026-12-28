import Reference.Validity.ScopeTupleProgram
import Reference.Validity.AuxRender

/-! Connect each expanded call to the auxiliary permission selection for its field path. The enclosing tuple can share a mutable argument across calls. Its Holds places remain unavailable until release. A projection of an auxiliary argument carries its original slot, type, path and place. -/
namespace Reference.Validity.ScopeTupleLoans
open ScopeTupleTree ScopeTupleCall ScopeTupleProgram

variable {ctx : Context}

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.needs
theorem attached (ok : Valid ctx t o) (slot : At t ns x) (sel : AuxLookup.Selection)
    (chosenHere : ctx.env.extras (receiver ctx (ns,x)) x.input.pin.instanceId = AuxPins.args sel) :
    x.input.pin.args = AuxPins.args sel ∧ x.stop.extras = AuxPins.args sel ∧
    EntryStep.pins (.active x.input.pin) = AuxPins.pins sel ∧
    EntryStep.pins (.exited x.input.pin) = AuxPins.pins sel := by
  obtain ⟨a,b⟩ := leaf ok slot
  obtain ⟨_,v⟩ := a.2
  have start := v.1.2.2.2.2.2.2
  have target : x.input.pin.args = AuxPins.args sel := start.trans chosenHere
  exact ⟨target,(ScopeTupleCall.paid a b).2.1.trans target,
    by simp [EntryStep.pins,EntryMethod.reserved,target,AuxPins.pins],
    by simp [EntryStep.pins,EntryMethod.reserved,target,AuxPins.pins]⟩

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.needs
theorem projected (ok : Valid ctx t o) (slot : At t ns x)
    (resolved : AuxLookup.Selected e i sel)
    (chosenHere : ctx.env.extras (receiver ctx (ns,x)) x.input.pin.instanceId = AuxPins.args sel) :
    x.stop.extras.map Prod.fst = AuxLookup.arguments (AuxLookup.demand e sel.types) ∧
    ∀ b ∈ sel.loans, (b.need,b.place) ∈ x.input.pin.args ∧ (b.need,b.place) ∈ x.stop.extras := by
  obtain ⟨before,after,_⟩ := attached ok slot sel chosenHere
  rw [before,after]
  constructor
  · simpa [AuxPins.args,Function.comp_def] using MergedLookup.in_order resolved.2.2
  · intro b m
    exact ⟨List.mem_map_of_mem m,List.mem_map_of_mem m⟩

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.needs
theorem disjoint (ok : AuxTuple.Valid t types frame bs) (m : x ∈ bs) (n : y ∈ bs)
    (a : x.need.path = .slot i :: p) (b : y.need.path = .slot j :: q)
    (k : x.need.kind = .exclusive) (different : i ≠ j) :
    x.place ≠ y.place ∧ (bs.map BorrowSearch.Binding.need).map BorrowParts.Need.key =
      PermissionParts.parts types.1 ++ PermissionParts.parts types.2 ++
        (AuxTuple.components t).flatMap (PermissionParts.parts ∘ AuxLookup.Demand.held) :=
  ⟨AuxTuple.distinct_places ok m n a b k different,AuxTuple.ordered ok⟩

end Reference.Validity.ScopeTupleLoans
