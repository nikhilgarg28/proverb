import Reference.Validity.BundleReaders
import Reference.Validity.BundleNamed

/-! At the close of each actual path the alias owns the current typed tree. A single bad exit invalidates the group, even if the fall-through path restores every field. -/
namespace Reference.Validity.BundleEdges
open BundleExtent BundleExit BundleWhole ScopeEnd

-- spec: values.alias.extent values.alias.whole
theorem one_bad {V : Type} (k b : Nat) (ps : List (Path V)) {p : Path V} (m : p ∈ ps)
    (ends : (ending k b p).outcome ≠ .pending) (lost : Inside .moved p.current) :
    (allPaths k b V).check ps = .error () := by
  rw [Stage.errors]
  rintro ⟨os,good⟩
  obtain ⟨o,_,h,_⟩ := every_exit k b ((Stage.accepts ..).mpr good) m ends
  have yes := (Stage.accepts (BundleWhole.stage k b V) p o).mpr h
  rw [(missing k b p lost).mpr ends] at yes
  cases yes

-- spec: values.alias.extent values.alias.whole
theorem replaced (x : Nat) :
    (BundleWhole.stage 1 2 Nat).check ⟨[.usePart 0,.usePart 0,.endOf (.block 2)],.whole .plain x⟩ =
      .ok ⟨⟨⟨[.usePart 0,.usePart 0],some (.endOf (.block 2)),[]⟩,.release⟩,.whole .plain x⟩ := by
  rw [Stage.accepts]
  exact ⟨(planned ..).mp rfl,⟨_,.intact,rfl⟩⟩

-- spec: values.alias.extent values.alias.whole
theorem missing_value :
    (BundleWhole.stage 1 2 Nat).check ⟨[.usePart 0,.returning []],.moved⟩ = .error () ∧
    (allPaths 1 2 Nat).check
      [⟨[.endOf (.block 2)],.whole .plain 4⟩,⟨[.jump .breakLoop [.block 2]],.moved⟩] =
      .error () := by
  refine ⟨(missing _ _ _ .here).mpr (by decide),?_⟩
  exact one_bad _ _ _ (p := ⟨[.jump .breakLoop [.block 2]],.moved⟩)
    (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) .here

-- spec: values.alias.extent values.alias.whole values.alias.tuple elab.accessor-extent
theorem deferred (x : Nat) :
    (BundleWhole.stage 5 2 Nat).check ⟨[.returning [5]],.moved⟩ = .error () ∧
    (BundleWhole.stage 5 2 Nat).check ⟨[.returning [5]],.whole .plain x⟩ =
      .ok ⟨⟨⟨[],some (.returning [5]),[]⟩,.transfer⟩,.whole .plain x⟩ ∧
    (BundleCall.stage BundleGroups.single (.block 2)).check [.returning [5]] =
      .ok (.passed BundleGroups.single) := by
  refine ⟨(missing _ _ _ .here).mpr (by decide),?_,rfl⟩
  rw [Stage.accepts]
  exact ⟨(planned ..).mp rfl,⟨_,.intact,rfl⟩⟩

-- spec: values.alias.extent
theorem iteration :
    (BundleExit.stage 1 (.block 2)).check [.usePart 0,.jump .continueLoop [.block 2],
      .usePart 0,.endOf (.block 2)] =
        .ok ⟨⟨[.usePart 0],some (.jump .continueLoop [.block 2]),[.usePart 0,.endOf (.block 2)]⟩,
          .release⟩ := rfl

-- spec: values.alias.extent
theorem shorter :
    (BundleCall.stage BundleGroups.single (.block 2)).check [.usePart 0,.endOf (.block 2),.other] =
      .ok (.ended (RestCases.pair 1 0) [] []) ∧
    (BundleCall.stage BundleGroups.single (.block 1)).check [.usePart 0,.endOf (.block 2),.other] =
      .ok (.live BundleGroups.single) ∧
    RestAccess.CanUse id [] ⟨YieldExamples.a,.write⟩ :=
  ⟨rfl,rfl,by intro _ h; cases h⟩

-- spec: values.alias.extent values.alias.whole
theorem stale :
    (BundleWhole.stage 1 2 Nat).check ⟨[.usePart 0,.usePart 0,.endOf (.block 2)],.whole .plain 42⟩ ≠
      .ok ⟨⟨⟨[.usePart 0,.usePart 0],some (.endOf (.block 2)),[]⟩,.release⟩,.whole .plain 7⟩ := by
  rw [replaced]; intro h; cases h

-- spec: values.alias.extent
theorem arm :
    (BundleCall.stage BundleGroups.single (.block 0)).check [.usePart 1,.other] =
      .ok (.live BundleGroups.single) ∧
    ¬RestAccess.CanUse id (RestAccess.live BundleGroups.single.parent) ⟨YieldExamples.a,.write⟩ :=
  BundleGroups.locked

-- spec: core.check.alias elab.accessor-extent
theorem reassigned :
    let s := BundleAlias.Source.elem ⟨2,[]⟩ 9
    let name := BundleNamed.create (fun _ => .literal 1) 1 2 .exclusive s
    name.target.held = .path 2 [.elem ⟨9,.literal 1⟩] ∧
    name.target.held ≠ (BundleAlias.resolve (fun _ => .literal 8) s).held :=
  ⟨rfl,by intro h; cases h⟩

end Reference.Validity.BundleEdges
