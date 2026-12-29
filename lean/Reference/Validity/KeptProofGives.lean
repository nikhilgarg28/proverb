import Reference.Validity.KeptProofArms
import Reference.Validity.LoopExitPromises

/-! The shared indexed template in gives-about-an-element is a postcondition.
Only its arriving exits carry the evidence. They can have different stores. -/
namespace Reference.Validity.KeptProofGives
open KeptProofJoin KeptProofSupply KeptProofCases LoopExitPromises
open LoopExitGuard
open LoopExitIterations (element)
open VersionRead VersionPath JoinFactFresh

-- spec: logic.kept
theorem projects (sub : Part p q) (a : Place) (h : a ∈ refs q) : a ∈ refs p := by
  induction sub with
  | whole => exact h
  | left _ ih => exact List.mem_append_left _ (List.mem_append_right _ (ih h))
  | right _ ih => exact List.mem_append_right _ (ih h)

-- spec: logic.kept logic.version
theorem agreement (sub : Part p q) (v u : Versions) (ok : read v p = read u p) :
    read v q = read u q :=
  (current ..).mpr (fun a h => (current ..).mp ok a (projects sub _ h))

-- spec: logic.kept ops.loop.gives
def exits (q : Guard) := [br [(true,q)],br [(true,q)],nextPass]

-- spec: logic.kept ops.loop.gives
def present (v : Versions) (p : Fact) : Evidence :=
  ⟨table [read v p],.term (read v p)⟩

-- spec: logic.kept ops.loop.gives
theorem given (a b : Versions) :
    test (.atom element) (exits (.atom element)) = .ok () ∧
    assign element a (present a element) = .ok (read a element) ∧
    assign element b (present b element) = .ok (read b element) ∧
    test (.atom element) [br [(true,.atom element)],br [],nextPass] = .error () := by
  have one (v : Versions) : assign element v (present v element) = .ok (read v element) :=
    (assigned ..).mpr ⟨List.Mem.head _,rfl,rfl⟩
  exact ⟨rfl,one a,one b,rfl⟩

end Reference.Validity.KeptProofGives
