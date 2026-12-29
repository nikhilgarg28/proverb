import Reference.Validity.EntryHistory
import Reference.Validity.PermissionPlanCases
import Reference.Validity.RootCases

/-! Decided entry and conservative-extern projections. The two new package cases use RFC 0187. In the checked-call example the argument planner is the ordinary implicit-permission lookup, specialized to bare root entries. -/
namespace Reference.Validity.EntryExamples
open EntryRequirements EntrySignature EntryRoute RootKind RootCases

-- spec: fn.entry.roots trust.abi.definition
def word : Parameter := ⟨.take,.data 32⟩

-- spec: fn.entry.roots trust.abi.definition
def unary : Decl := ⟨[],⟨none,[]⟩,[word],.data 32,[]⟩

-- spec: fn.entry.roots trust.abi.definition
def decode (m : Mode) : Decl := {unary with header := ⟨none,[.root m .abort]⟩}

-- spec: fn.entry.roots trust.abi.definition perm.root
theorem takes :
    (EntryIssue.stage owner launch).check (.defined false (decode .take)) =
      .ok [.root .abort] ∧
    (EntryIssue.stage owner launch).check (.defined true (decode .take)) =
      .ok [.root .abort] := ⟨rfl,rfl⟩

-- spec: fn.entry.roots trust.abi.definition
theorem borrows :
    EntrySignature.stage.check (decode .shared) = .error () ∧
    EntryRoute.stage.check (.defined true (decode .mutable)) = .error () := ⟨rfl,rfl⟩

-- spec: fn.entry.roots trust.abi.definition perm.root
theorem required :
    EntryIssue.Admitted (· = Item.root .take .abort) owner launch
      (.defined false (decode .take)) [.root .abort] ∧
    ¬ EntryIssue.Admitted (fun _ => False) owner launch
      (.defined false (decode .take)) [.root .abort] := by
  exact ⟨⟨fun _ h => List.mem_singleton.mp h,(Stage.accepts ..).mp takes.1⟩,
    EntryIssue.no_authority (k := .abort) id (List.mem_singleton_self _)⟩

-- spec: fn.entry.roots trust.abi.definition
theorem threaded :
    EntrySignature.stage.check {unary with header :=
      ⟨some 3,[.current .shared 3,.root .take .abort,.suspend .mutable]⟩} =
       .ok ⟨[.abort],[]⟩ ∧
    EntrySignature.stage.check {unary with header := ⟨some 3,[.current .shared 4]⟩} =
      .error () := ⟨rfl,rfl⟩

-- spec: fn.entry.roots
def mainAbort := Target.main [] ⟨none,[.root .take .abort]⟩

-- spec: fn.entry.roots
theorem launcher :
    EntryRoute.stage.check (.main [] ⟨none,
      [.root .take .abort,.root .take .heap,.root .take .globals]⟩) =
        .ok [.abort,.heap,.globals] ∧
    EntryRoute.stage.check (.test ⟨none,[.root .take .abort]⟩) = .ok [.abort] :=
  ⟨rfl,rfl⟩

-- spec: fn.entry.roots
theorem borrowed_main :
    EntryRoute.stage.check (.main [] ⟨none,[.root .shared .abort]⟩) = .error () := rfl

-- spec: fn.entry.roots
theorem proof_main :
    EntryRoute.stage.check (.main [] ⟨none,[.other]⟩) = .error () := rfl

-- spec: fn.entry.roots
theorem twice :
    EntryRoute.stage.check (.main [] ⟨none,[.root .take .abort,.root .take .abort]⟩) =
      .error () := rfl

-- spec: fn.entry.roots
def direct (c : PermissionPlan.Context) : Stage (List Item) (List PermissionPlan.Use) Unit :=
  let p := PermissionPlan.stage c []
  let project := fun xs : List Item =>
    (xs.filterMap extract).map (fun k => PermissionPlanCases.need .take (identity k))
  { valid := fun xs ys => p.valid (project xs) ys
    rejects := fun xs e => p.rejects (project xs) e
    check := fun xs => p.check (project xs)
    accepts := fun xs => p.accepts (project xs)
    errors := fun xs => p.errors (project xs) }

open PermissionPlanCases (ctx)

-- spec: fn.entry.roots trust.abi.definition
theorem again :
    (route (direct (ctx [])) mainAbort).check .checked = .error () ∧
    (route (direct (ctx [])) (.defined false (decode .take))).check .checked = .error () ∧
    (route (direct PermissionPlanCases.pair) mainAbort).check .checked = .ok (.supplied [⟨2,.take⟩]) ∧
    (route (direct (ctx [])) mainAbort).check .outside = .ok (.boundary [.abort]) :=
  by
    refine ⟨rfl,rfl,?_,rfl⟩
    change (((PermissionPlan.stage PermissionPlanCases.pair []).check
      [PermissionPlanCases.need .take]).map (Route.supplied (O := List PermissionPlan.Use))).mapError
      (fun _ => ()) = _
    rw [PermissionPlanCases.latest]
    rfl

-- spec: trust.abi.definition
theorem plain :
    EntrySignature.stage.check unary = .ok ⟨[],[]⟩ ∧
    EntryBody.prototype unary = ([.data 32],.data 32) := ⟨rfl,rfl⟩

-- spec: trust.abi.definition
def divide (a b : UInt32) (_ : b ≠ 0) := a / b

-- spec: trust.abi.definition
theorem explicit_guard :
    EntrySignature.stage.check {unary with inputs := [word,word]} = .ok ⟨[],[]⟩ ∧
    EntryBody.guarded 2 0 (divide 7 2) = 3 ∧
    EntryBody.guarded 0 0 (divide 7 0) = 0 := ⟨rfl,rfl,rfl⟩

-- spec: trust.abi.definition
theorem elided_gives :
    EntrySignature.stage.check {unary with gives := [.elision]} = .error () := rfl

-- spec: trust.abi.definition
theorem elided_needs :
    EntrySignature.stage.check {unary with header := ⟨none,[.elision]⟩} = .error () := rfl

-- spec: trust.abi.definition
theorem input_proof :
    EntrySignature.stage.check {unary with inputs := [word,⟨.take,.logical⟩]} =
      .error () := rfl

-- spec: trust.abi.definition
theorem needs_proof :
    EntrySignature.stage.check {unary with header := ⟨none,[.other]⟩} = .error () := rfl

-- spec: trust.abi.definition
theorem private_proof :
    EntrySignature.stage.check {unary with inputs :=
      [⟨.take,.field true (.pair (.data 32) (.field false .logical))⟩]} = .error () := rfl

-- spec: trust.abi.definition
theorem results :
    EntrySignature.stage.check {unary with gives := [.permission]} = .error () ∧
    EntrySignature.stage.check {unary with gives := [.proposition 7]} = .ok ⟨[],[7]⟩ ∧
    EntrySignature.stage.check {unary with result := .field true .logical} = .error () :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.EntryExamples
