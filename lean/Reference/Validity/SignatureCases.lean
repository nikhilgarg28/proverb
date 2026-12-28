import Reference.Validity.SignatureBatch
import Reference.Validity.SignatureView
import Reference.Validity.PrivacyCases

/-! Resolved judgments for the signature and package witnesses.
Keep the two identical calls in the equation distinct. Only the
one underneath the opening changes. -/
namespace Reference.Validity.SignatureCases
open SignatureCall SignatureEntry SignatureFields SignatureView SignatureProgram
open DependencyCases (ordered comparison ordering owner)
open PrivacyCases (publicGate hide)
open NameCases (root)
open EquationCases (x call)

-- spec: logic.unfold.signature
def member : Frame := ⟨root,.implementation owner,fun _ => publicGate,[]⟩

-- spec: logic.unfold.signature
def foreignClient : Frame := {member with owner := .free,home := ⟨1,[]⟩}

-- spec: logic.unfold.signature
def site : Site := ⟨15,7,true,some ⟨ordered.origin,ordered.supply,fun _ _ => true⟩⟩

-- spec: logic.unfold.signature
def equation : Field := ⟨.logicalResult,.app (.plain (.app (.leaf (.name 1)) ordering.equation.left))
  (.opening site (.plain ordering.equation.left))⟩

-- spec: logic.unfold.signature
def expanded : Entry :=
  ⟨⟨.logicalResult,call 1 ordering.equation.left comparison⟩,[ordering]⟩

-- spec: logic.unfold.signature logic.unfold.dependencies
theorem lemma : scan [.everywhere] member [equation] = .ok [expanded] ∧
    expanded.records = [ordering] ∧ expanded.binding.type = call 1 ordering.equation.left comparison :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.signature logic.unfold.open
theorem foreign_use :
    scan [.everywhere] foreignClient (SignatureView.imported (view [expanded])) =
      .ok [⟨⟨.logicalResult,call 1 ordering.equation.left comparison⟩,[]⟩] ∧
    openAt foreignClient site ordering.equation.left = none := ⟨rfl,rfl⟩

-- spec: logic.unfold.signature
theorem no_access :
    scan [.everywhere] foreignClient [equation] = .error (.opening 15) := rfl

-- spec: logic.unfold.signature logic.unfold.privacy
theorem private_field :
    scan [.everywhere] {member with policy := hide root} [equation] =
      .error (.exposure .logicalResult) := rfl

-- spec: logic.unfold.signature
theorem trait_member :
    let t := {member with owner := .traitMember}
    scan [.everywhere] t [⟨.logicalResult,.opening {site with supply := none}
      (.plain ordering.equation.left)⟩] = .error (.opening 15) ∧
    scan [.everywhere] t [equation] = .error (.opening 15) := ⟨rfl,rfl⟩

-- spec: logic.unfold.signature
def guard : List Binding := [⟨.parameter 0,x⟩,⟨.proofParameter 1,x⟩,⟨.need 2,comparison⟩]

-- spec: logic.unfold.signature
def guarded (pos : Position) : Field :=
  let restricted := {site with supply := some ⟨ordered.origin,ordered.supply,
    fun bs _ => decide (bs = guard)⟩}
  ⟨pos,.opening restricted (.plain ordering.equation.left)⟩

-- spec: logic.unfold.signature
theorem scope (pos : Position) :
    scan [.everywhere] member (SignatureView.imported guard ++ [guarded pos]) =
      .ok (guard.map (fun b => ⟨b,[]⟩) ++ [⟨⟨pos,comparison⟩,[ordering]⟩]) ∧
    scan [.everywhere] member ([guarded pos] ++ SignatureView.imported guard) =
      .error (.opening 15) := ⟨rfl,rfl⟩

-- spec: logic.unfold.signature
theorem facts :
    let f := next (next member ⟨.output 3,x⟩) ⟨.gives,comparison⟩
    (next f ⟨.logicalResult,x⟩).earlier = [⟨.output 3,x⟩] := rfl

-- spec: logic.unfold.signature
def law (recursive : Bool) : Program :=
  ⟨[.signature 2,.logical 1,.signature 1,.logical 2,.runtime 0],
   fun k => ⟨root,member.owner,member.policy,[.everywhere],
      if k = 2 then [⟨.logicalResult,.opening ⟨21,1,true,none⟩ (.plain (.leaf (.name 1)))⟩]
      else []⟩,
   fun i => match i with
      | .logical 1 => if recursive then [.call 2] else [.call 1]
      | .runtime 0 => [.call 2]
      | _ => []⟩

-- spec: logic.unfold.signature
theorem cycle : plan (law true) = .error (.opens (.signature 2) 21 1) := rfl

-- spec: logic.unfold.signature
theorem recursion :
    plan (law false) = .ok (law false) ∧
    SignatureSchedule.enabled (graph (law false)) [.logical 1,.signature 2] (.signature 2) = false ∧
    SignatureSchedule.enabled (graph (law false)) [.signature 2] (.signature 2) = true ∧
    SignatureSchedule.enabled (graph (law false)) [.runtime 0,.signature 2] (.runtime 0) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.signature logic.unfold.application
theorem body_cycle :
    let p := {law false with uses := fun
      | .logical 1 => [.opening 8 2]
      | .logical 2 => [.opening 9 1]
      | _ => []}
    plan p = .error (.opens (.signature 2) 21 1) ∧
    plan {p with jobs := [.logical 1,.logical 2]} = .error (.opens (.logical 1) 8 2) :=
  ⟨rfl,rfl⟩

end Reference.Validity.SignatureCases
