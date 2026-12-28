import Reference.Validity.CaptureCombined
import Reference.Validity.CaptureFactCases
import Reference.Validity.ClosureNeedCases

/-! The permission projections of closure-lists. The leaf keys are
1 for Abort, 2 for Alive with a resolved key, 3 for an abstract
Fungible parameter and 4 for u32. The body resolves its own local
slot 0, never the original place 7. -/
namespace Reference.Validity.CaptureCases
open CaptureAcquire CaptureLive
open ClosureNeedCases (env localEnv)
open BorrowCases (journal cache)
open PermissionPlanCases (item)
open CaptureSearch (World)
open UnitOperand (Borrow)
open PermissionType (Request)

-- spec: fn.capture.by-type
def req (k : Nat) : Request := .atom (.rigid (.permission k))

-- spec: fn.capture.by-type
def scope (xs : List PermissionChoice.Candidate) : World :=
  ⟨⟨⟨xs,fun _ _ => true⟩,[]⟩,fun _ => true,fun n => decide (n = 2)⟩

-- spec: fn.capture.by-type
def outer (k : Nat) := scope [item 7 false k]

-- spec: fn.capture.by-type
def paths : CaptureRights.Paths := fun n => [.slot n]

-- spec: fn.capture.by-type
def saved (k : Nat) (mode : Borrow) : Saved :=
  ⟨[⟨.atom (.permission k),UnitOperand.mode mode⟩],[⟨⟨0,mode,[],k⟩,7⟩]⟩

-- spec: fn.capture.by-type
def twice : List Event := [.invoke [],.invoke []]

-- spec: fn.capture.by-type
def body (s : Saved) (k : Nat) (mode : Borrow) :=
  ((CaptureInside.stage localEnv s ⟨[],[]⟩).check
    [((mode,.atom (.permission k)),none)]).map fun o => o.found.map BorrowSearch.Binding.place

-- spec: fn.capture.by-type
theorem generic :
    (CaptureLive.pipeline paths env (outer 3) twice).check [(.read,req 3)] =
      .ok (saved 3 .shared) ∧ body (saved 3 .shared) 3 .shared = .ok [0] := by cbv

-- spec: fn.capture.by-type
theorem exclusive :
    (CaptureLive.pipeline paths env (outer 2) twice).check [(.write,req 2)] =
      .ok (saved 2 .exclusive) ∧ body (saved 2 .exclusive) 2 .exclusive = .ok [0] := by cbv

-- spec: fn.capture.by-type fn.capture.entry
def combined (w : World) : CaptureCombined.Context :=
  ⟨fun _ => ⟨.data,.rigid 10⟩,CaptureFactCases.branch,req,env,w⟩

-- spec: fn.capture.by-type fn.capture.entry
theorem using_key :
    (CaptureCombined.pipeline (combined (outer 2)) CaptureFactCases.env).check
      [⟨some .plain,some (.name 7)⟩,⟨some .shared,some (.compound 2)⟩] =
      .ok ([],saved 2 .shared) ∧ body (saved 2 .shared) 2 .shared = .ok [0] := by cbv

-- spec: fn.capture.by-type
theorem shared :
    (CaptureLive.pipeline paths env (outer 2) [.outside (.shared,paths 7),.invoke []]).check
      [(.read,req 2)] = .ok (saved 2 .shared) := by cbv

-- spec: fn.capture.by-type
theorem abort :
    (CaptureLive.pipeline paths env (outer 1) twice).check [(.read,req 1)] =
      .ok (saved 1 .shared) ∧ body (saved 1 .shared) 1 .shared = .ok [0] := by cbv

-- spec: fn.capture.by-type
theorem not_fungible :
    (CaptureAcquire.pipeline env (outer 4)).check [(.take,req 4)] = .error (.inl ()) := by cbv

-- spec: fn.capture.by-type
theorem callee :
    (CaptureLive.pipeline paths env (outer 2) [.outside (.exclusive,paths 7),.invoke []]).check
      [(.read,req 2)] = .error (.inr ()) := by cbv

-- spec: fn.capture.by-type
theorem between :
    (CaptureLive.pipeline paths env (outer 1)
      [.invoke [],.outside (.exclusive,paths 7),.invoke []]).check [(.read,req 1)] =
      .error (.inr ()) := by cbv

-- spec: fn.capture.by-type
theorem missing :
    (CaptureAcquire.pipeline env (scope [])).check [(.read,req 1)] = .error (.inr ()) := by cbv

-- spec: fn.capture.by-type
theorem read_only :
    (CaptureAcquire.pipeline env (outer 2)).check [(.read,req 2)] = .ok (saved 2 .shared) ∧
      body (saved 2 .shared) 2 .exclusive = .error () := by cbv

-- spec: fn.capture.by-type
theorem filter :
    (CaptureLive.pipeline paths env (outer 1) [.store]).check [(.write,req 1)] =
      .error (.inr ()) := by cbv

-- spec: fn.capture.by-type fn.contract.find.choice
def chosen (w : World) (xs : List CaptureData.Input) :=
  ((CaptureAcquire.pipeline env w).check xs).map fun s => s.providers.map BorrowSearch.Binding.place

-- spec: fn.capture.by-type fn.contract.find.choice
theorem order :
    chosen (scope [item 9 true 1,item 8 false 1,item 7 false 1])
      [(.write,req 1),(.read,req 1)] = .ok [8,7] ∧
    chosen (outer 1) [(.write,req 1),(.read,req 1)] = .error (.inr ()) := by cbv

-- spec: fn.capture.by-type fn.contract.find.choice
def remaining (live : Bool) (ds : List MergedFrame.Decl) :=
  MergedFrame.context (CaptureRights.protect paths (saved 1 .exclusive) live localEnv) ds

-- spec: fn.capture.by-type fn.contract.find.choice
theorem skipped :
    let ds : List MergedFrame.Decl :=
      [((.exclusive,journal),paths 6),((.exclusive,journal),paths 7)]
    ModeCases.places (remaining true ds) [(.exclusive,journal)] = .ok [6] ∧
    ModeCases.places (remaining false ds) [(.exclusive,journal)] = .ok [7] := by cbv

-- spec: fn.capture.by-type perm.merged perm.tuple.parts
theorem grouped :
    chosen (outer 1) [(.write,.merged (req 1) (req 1))] = .ok [7,7] ∧
    chosen (outer 1) [(.write,.tuple [req 1,req 1])] = .error (.inr ()) ∧
    chosen (outer 1) [(.take,.merged (req 1) (req 1))] = .error (.inl ()) := by cbv

-- spec: fn.capture.by-type fn.contract.unit
theorem empty :
    (CaptureAcquire.pipeline env (scope [])).check [(.write,.tuple [])] =
      .ok ⟨[⟨.tuple [],.write⟩],[]⟩ ∧
    (CaptureLive.pipeline paths env (scope []) [.store]).check [(.write,.tuple [])] =
      .error (.inr ()) := by cbv

-- spec: fn.capture.by-type
def after (k : Nat) :=
  ((CaptureAcquire.pipeline env (outer k)).check [(.take,req k)]).map fun s =>
    CaptureRights.free paths s false .exclusive (paths 7)

-- spec: fn.capture.by-type
theorem owned :
    after 2 = .ok true ∧ after 1 = .ok false ∧
    chosen (outer 2) [(.take,req 2),(.read,req 2)] = .ok [7,7] ∧
    chosen (outer 1) [(.take,req 1),(.read,req 1)] = .error (.inr ()) := by cbv

-- spec: fn.capture.by-type fn.capture.fact fn.capture.about
theorem mixed :
    let c := { combined (outer 1) with schema := fun b => match b with
      | .byType .read 1 => ⟨.data,.rigid 1⟩
      | _ => CaptureFactCases.schema b }
    (CaptureCombined.pipeline c CaptureFactCases.env).check
      (CaptureFactCases.inputs ++ [⟨some .plain,some (.compound 4)⟩,
        ⟨some .shared,some (.compound 1)⟩]) =
      .ok ([CaptureFactCases.known],saved 1 .shared) := by cbv

end Reference.Validity.CaptureCases
