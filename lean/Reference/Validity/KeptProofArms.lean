import Reference.Validity.KeptProofCases
import Reference.Validity.LoopExitIterations

/-! At a join, a conjunction can retain one component at current
versions even after losing another. The support tables describe the
local premises of each example, including the bounds on index reads. -/
namespace Reference.Validity.KeptProofArms
open KeptProofCases KeptProofWalk KeptProofSupply KeptProofJoin KeptProofProgram
open LoopExitEarlier JoinFactExamples VersionRead VersionPath
open LoopExitIterations (inside element le)

-- spec: logic.kept
def overwritten : Arm := ⟨[set 2,set 1,reset template [2,1],set 1],true⟩

-- spec: logic.kept
def query (q : JoinFactFresh.Fact) (h : Part template q) (xs : List Arm) :=
  join template ⟨zero,zero⟩ ⟨[],q,h⟩ xs

-- spec: logic.kept logic.version
theorem component :
    query num (.right .whole) [overwritten,overwritten] = .ok (some num) ∧
    query template .whole [overwritten,overwritten] = .error () ∧
    query num (.right .whole) [
      ⟨overwritten.actions ++ [set 2,set 1,reset template [2,1,1,2,1],set 1],true⟩,
      ⟨overwritten.actions ++ [set 2,set 1,reset template [2,1,1,2,1],set 1],true⟩] =
      .ok (some num) := ⟨rfl,rfl,rfl⟩

-- spec: logic.kept
theorem forgotten :
    let noCopy := Arm.mk [set 2,set 1,set 1] true
    query num (.right .whole) [noCopy,noCopy] = .error () ∧
    query num (.right .whole) [overwritten,noCopy] = .error () := ⟨rfl,rfl⟩

-- spec: logic.kept
theorem lost_flag :
    query flag (.left .whole) [overwritten,overwritten] = .error () := rfl

-- spec: logic.kept elab.join
theorem match_arms :
    useAt inside [next inside,stay,next inside,next inside] = .ok (some inside) ∧
    useAt inside [next inside,stay] = .ok (some inside) := ⟨rfl,rfl⟩

-- spec: logic.kept elab.join
theorem unmatched :
    useAt inside [stale,next inside] = .error () := rfl

-- spec: logic.kept elab.join
theorem repair :
    let renew := Action.refresh (available inside [[1],[1,1],[1,1,1]])
    useAt inside [⟨[set 1,reset inside [1],set 1],true⟩,stay,stale] [set 1,renew] =
      .ok (some inside) ∧
    useAt inside [⟨[set 1,set 1],true⟩,next inside] [set 1,renew] =
      .ok (some inside) := ⟨rfl,rfl⟩

-- spec: logic.kept
def single := both 53 (both 54 (name 2) (name 1)) (both 54 (name 2) (name 1))

-- spec: logic.kept elab.join
theorem indices :
    let pick := Arm.mk [set 1,set 3,reset element [1,3]] true
    let nested := both 53 (name 3) (both 54 (name 4) (both 54 (name 2) (name 1)))
    let q := seen single [1]
    let replace := Action.refresh ⟨table [q],.term q⟩
    let d := KeptProofInit.Decl.mk true false none ⟨table [seen single []],.term (seen single [])⟩
    useAt element [pick,stay] = .ok (some element) ∧
    useAt element [pick,pick,stay] = .ok (some element) ∧
    useAt nested [⟨[set 1,set 3,reset nested [1,3]],true⟩,stay] = .ok (some nested) ∧
    KeptProofProgram.run zero ⟨d,[⟨[set 1,replace],true⟩,stay],[]⟩ = .ok (some single) :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.kept
theorem need_bound :
    let e := Evidence.mk (table [seen single []]) (.hole (table [seen single [1]]))
    walk single ⟨zero,zero⟩ [set 1,.refresh e] = .error .unproved := rfl

-- spec: logic.kept elab.join
theorem after_index :
    useAt element [⟨[set 1,set 3,reset element [1,3],set 1],true⟩,stay] =
      .error () := rfl

-- spec: logic.kept
theorem under_assumption :
    let sub := both 55 (name 2) (name 1)
    let bothFacts := both 43 le (both 53 sub sub)
    let every := both 56 (name 1) (.rigid 57)
    let rem := both 58 (name 1) (name 3)
    useAt bothFacts [next bothFacts,stay] = .ok (some bothFacts) ∧
    useAt every [next every] = .ok (some every) ∧
    useAt rem [next rem] = .ok (some rem) ∧
    useAt (both 59 le rem) [next (both 59 le rem)] = .ok (some (both 59 le rem)) :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.kept
theorem missing_premise :
    let sub := both 55 (name 2) (name 1)
    let g := both 59 (both 50 (.rigid 0) (name 1)) (both 53 sub sub)
    let e := Evidence.mk (table []) (.hole (table [seen g [1]]))
    walk g ⟨zero,zero⟩ [set 1,.refresh e] = .error .unproved := rfl

end Reference.Validity.KeptProofArms
