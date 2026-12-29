import Reference.Validity.DropHelper
import Reference.Validity.DropSupply
import Reference.Validity.DropExamples

/-! The type identities here denote already checked permission types.
0 is Globals, 1 is Abort, 2 is Journal, 3 is Seal and 4 is Suspend.
The examples use distinct places and no aliased permissions. -/
namespace Reference.Validity.DropMethodCases
open PermissionType PermissionParts DropSignature DropExamples

-- spec: values.drop.contract
def unit : Ty := .tuple []

-- spec: values.drop.contract
def permission (n : Nat) : Ty := .atom (.permission n)

-- spec: values.drop.contract
def context : DropSignature.Context :=
  ⟨fun _ => true,fun t => match t with | .merged .. => false | _ => true⟩

-- spec: values.drop.contract
def owner := EquationPattern.Expr.leaf (.typeName 99)

-- spec: values.drop.contract gen.trait.perm.modes
def checkMethod (m : Members) (w : OverrideContract.Contract) :=
  (DropSignature.pipeline context owner w).check (slots m)

-- spec: values.drop.contract gen.trait.perm.modes
theorem written (a b g : Ty) (sized : context.byValue g = true) :
    let m : Members := ⟨a,b,g⟩
    checkMethod m (signature .mutable owner m) = .ok m := by
  dsimp only [checkMethod]
  rw [DropSignature.accepted]
  exact ⟨⟨rfl,rfl,rfl,rfl,sized⟩,rfl,rfl⟩

-- spec: values.drop.contract gen.trait.perm.modes
theorem all_entries :
    let m : Members := ⟨unit,unit,unit⟩
    checkMethod m (signature .mutable owner m) = .ok m ∧
    DropSignature.check context ⟨none,some unit,some unit⟩ = .error () ∧
    DropSignature.check context ⟨some unit,none,some unit⟩ = .error () ∧
    DropSignature.check context ⟨some unit,some unit,none⟩ = .error () :=
  ⟨written _ _ _ rfl,rfl,rfl,rfl⟩

-- spec: values.drop.contract gen.trait.contract gen.trait.perm.modes
theorem omitted_gives :
    let m : Members := ⟨unit,unit,permission 3⟩
    let full := signature .mutable owner m
    checkMethod m {full with fields := full.fields.take 3} = .error (.inr ()) := by
  dsimp only [checkMethod,DropSignature.pipeline,Stage.thenDo,DropSignature.stage,
    Stage.ofDecision,DropSignature.check,slots,context,permission,unit]
  simp [DropSignature.comparison,Stage.ofDecision,DropSignature.restate,signature,
    OverrideContract.agree,SignatureView.restate,SignatureView.view,types,Except.map,Except.mapError]

-- spec: values.drop.contract gen.trait.perm.modes
theorem exact_unit :
    let m : Members := ⟨.tuple [unit,unit],unit,unit⟩
    let n := {m with needs := unit}
    parts m.needs = [] ∧ ¬ ∃ out, checkMethod m (signature .mutable owner n) = .ok out := by
  refine ⟨by simp [parts,unit],?_⟩
  rintro ⟨o,ok⟩
  obtain ⟨⟨eq,_⟩,_,same⟩ := (DropSignature.accepted ..).mp ok
  have e := (same_types owner ⟨unit,unit,unit⟩ o).mp same
  rw [← e] at eq; cases eq

-- spec: values.drop.contract values.drop.call
theorem file_exit (id : Nat) :
    let m : Members := ⟨.tuple [permission 0,permission 1],unit,unit⟩
    checkMethod m (signature .mutable owner m) = .ok m ∧
    DropHelper.summary m = file ∧
    WrittenEnd.finish invoke [0,1] id [] (some file) .letGo =
      .ok (.called ⟨.written file,id,.moved,[0,1]⟩) := by
  refine ⟨written _ _ _ rfl,?_,rfl⟩
  simp [DropHelper.summary,contract,unit,permission,parts,file]

-- spec: values.drop.contract values.drop.call
theorem journal (id : Nat) :
    let m : Members := ⟨unit,permission 2,unit⟩
    checkMethod m (signature .mutable owner m) = .ok m ∧
    DropHelper.summary m = arena ∧
    DropHelper.call invoke [2] 0 id .helper (some m) =
      .ok ⟨m,⟨.dictionary 0 arena,id,.moved,[2]⟩,unit⟩ := by
  have h : DropHelper.summary ⟨unit,permission 2,unit⟩ = arena := by
    simp [DropHelper.summary,contract,unit,permission,parts,arena]
  refine ⟨written _ _ _ rfl,h,?_⟩
  rw [DropHelper.forwards,h]
  exact ⟨_,⟨fun _ m => m,rfl⟩,rfl⟩

-- spec: values.drop.contract drop.waits
theorem suspend (id : Nat) :
    let m : Members := ⟨unit,permission 4,unit⟩
    checkMethod m (signature .mutable owner m) = .ok m ∧
    (∃ o, DropHelper.call invoke [4] 0 id .helper (some m) = .ok o) ∧
    ¬ ∃ o, DropHelper.call invoke [] 0 id .helper (some m) = .ok o := by
  have h : DropHelper.summary ⟨unit,permission 4,unit⟩ = ⟨[],[4],true⟩ := by
    simp [DropHelper.summary,contract,unit,permission,parts]
  refine ⟨written _ _ _ rfl,?_,?_⟩
  · refine ⟨_,(DropHelper.forwards ..).mpr ⟨[4],?_,rfl⟩⟩
    rw [h]; exact ⟨fun _ m => m,rfl⟩
  · rintro ⟨o,ok⟩
    obtain ⟨_,yes,_⟩ := (DropHelper.forwards ..).mp ok
    rw [h] at yes
    cases yes.1 4 (List.mem_singleton.mpr rfl)

-- spec: values.drop.contract
theorem tmp (id : Nat) :
    DropHelper.call invoke [] 0 id .method (some ⟨unit,unit,unit⟩) = .error () := rfl

-- spec: values.drop.contract values.open.owned
theorem log (id : Nat) :
    WrittenEnd.finish invoke [2] id [id,7] (some arena) .takeApart = .error () ∧
    LinearHome.destruct (DropSupply.access .written (some arena) EmptyTicket.visible)
      (.whole (EmptyTicket.ticket id)) = .error () :=
  ⟨rfl,rfl⟩

end Reference.Validity.DropMethodCases
