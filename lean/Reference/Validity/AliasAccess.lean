import Reference.Validity.AliasFrozen

/-! The reservations are live even if the alias is never used again. Both execution and proofs may use old observations. Neither may read the current value through a competing name. Address operations do not inspect that value. -/
namespace Reference.Validity.AliasAccess
open AliasCases AliasGuard AliasExecute AliasProgram
open SepCases (solve root item)
open YieldExamples (a b)

-- spec: values.alias.exclusive
theorem root_read :
    (AliasExecute.stage (scalar Nat .shared)).check
      (sample 4 [outside (.current .runtime ⟨root,.read⟩),use (.value true)]) =
      .ok (AliasNormal.output (scalar Nat .shared) (arg root 4)
        [outside (.current .runtime ⟨root,.read⟩),use (.value true)] [] ⟨some 4,[none,some 4]⟩ 4) := by
  rw [AliasCall.success]
  apply AliasNormal.done _ _ _ _ (some 4)
  · exact (AliasBind.entered ..).mp rfl
  · exact ⟨_,_,rfl⟩
  · simp [BundleExtent.Stays,stamp,outside,use,BundleExtent.Crosses]
  · exact (AliasBody.computed ..).mp rfl
  · rfl

-- spec: values.alias.exclusive
theorem current_read (t : Time) :
    (AliasExecute.stage (scalar Nat .exclusive)).check
      (sample 4 [use (.assign 7),outside (.current t ⟨root,.read⟩)]) = .error () := rfl

-- spec: values.alias.exclusive
theorem remembered (x y : Nat) :
    let c := scalar Nat .exclusive
    let pre := [use (.look .proof),use (.assign y),outside (.model 0),outside (.snapshot 0),
      use (.look .proof)]
    (AliasExecute.stage c).check (sample x pre) =
      .ok (AliasNormal.output c (arg root x) pre [] ⟨some y,[some x,none,none,none,some y]⟩ y) := by
  dsimp only
  rw [AliasCall.success]
  apply AliasNormal.done _ _ _ _ (some x)
  · exact (AliasBind.entered ..).mp rfl
  · exact ⟨_,_,rfl⟩
  · simp [BundleExtent.Stays,stamp,outside,use,BundleExtent.Crosses]
  · exact (AliasBody.computed ..).mp rfl
  · rfl

-- spec: values.alias.exclusive
theorem address :
    let g := AliasGuard.stage solve [⟨⟨0,[.range 0 4]⟩,.write⟩]
    g.check (.pointer root) = .ok () ∧ g.check (.pointer ⟨8,[]⟩) = .ok () ∧
    g.check (.current .logical ⟨root,.read⟩) = .error () := ⟨rfl,rfl,rfl⟩

-- spec: values.alias.exclusive
theorem jump :
    (BundleExit.stage 1 (.block 2)).check
      [.usePart 0,.jump .asm [.block 2],.other] =
      .ok ⟨⟨[.usePart 0],some (.jump .asm [.block 2]),[.other]⟩,.release⟩ ∧
    (AliasGuard.stage solve []).check (.current .runtime ⟨root,.read⟩) = .ok () := ⟨rfl,rfl⟩

-- spec: values.alias.exclusive core.check.hold
theorem slice :
    (AliasGuard.stage solve [⟨⟨0,[.range 1 2]⟩,.write⟩]).check
      (.current .runtime ⟨root,.write⟩) = .error () := rfl

-- spec: values.alias.exclusive values.alias core.check.hold
theorem field :
    let g := AliasGuard.stage solve [⟨a,.read⟩]
    g.check (.current .runtime ⟨b,.write⟩) = .ok () ∧
    g.check (.current .runtime ⟨a,.write⟩) = .error () ∧
    g.check (.current .logical ⟨a,.read⟩) = .ok () := ⟨rfl,rfl,rfl⟩

-- spec: values.alias.exclusive core.check.hold
theorem twice :
    (AliasBind.stage solve [⟨a,.write⟩] (fun _ => .literal 0) 2 3 .exclusive
      (Option Nat)).check (arg a 7) = .error () := rfl

-- spec: values.alias.exclusive core.check.hold
theorem reaccess :
    (AliasGuard.stage solve [item 0]).check (.current .runtime (item 0)) = .error () ∧
    (AliasGuard.stage solve [item 0]).check (.current .runtime (item 1)) = .ok () := ⟨rfl,rfl⟩

-- spec: values.alias core.check.hold values.alias.exclusive
theorem outer :
    let c := scalar Nat .exclusive
    let child : SepPair.Use := ⟨⟨1,[.field 0]⟩,.write⟩
    (AliasExecute.stage c).check (sample 2 [.instruction ⟨[child],.outside
      (.current .runtime ⟨⟨0,[.field 0]⟩,.read⟩)⟩]) = .error () ∧
    (AliasExecute.stage c).check (sample 2 [.instruction ⟨[child],.through [] (.value true)⟩]) = .error () :=
  ⟨rfl,rfl⟩

end Reference.Validity.AliasAccess
