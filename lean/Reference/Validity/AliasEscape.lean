import Reference.Validity.AliasBinder
import Reference.Validity.ClosureScopeCases
import Reference.Validity.AliasAccess

/-! Every channel transports the free keys of its type, including those retained by closures. Resolved bound indices in dependent tuples have no free occurrence. The availability of a held permission is a separate question. -/
namespace Reference.Validity.AliasEscape
open AliasBinder ClosureEscape ClosureMentions
open ClosureScopeCases (here alive)
open SepCases (root solve)

-- spec: ops.using.key
theorem local_only (seen : (AliasBinder.pipeline p).check xs = .ok result)
    (named : (owner,k) ∈ result.visible) (fresh : k ∉ outer)
    (ok : Includes scope captures types ks)
    (uses : k ∈ captures ∨ ∃ x ∈ types, Name.key k ∈ names x) :
    owner ∈ result.keys ∧
    (ClosureEscape.pipeline scope captures outer).check types = .error (.inr ()) := by
  constructor
  · have eq := (resolved ..).mp seen
    generalize AliasKeys.groups xs = ks at eq
    cases eq with
    | hidden => cases named
    | one => exact List.mem_singleton.mpr (congrArg Prod.fst (List.mem_singleton.mp named))
    | many _ => exact List.of_mem_zip named |>.1
  · rw [Stage.errors]
    exact ⟨ks,ok,fun ⟨_,fit,_⟩ => fresh (fit k ((carries ok k).mpr uses))⟩

-- spec: values.alias.fixed ops.using.key
theorem assign :
    (AliasBinder.pipeline .omitted).check [.during 0] = .ok ⟨[.period 0],[]⟩ ∧
    (boundary []).check [3] = .error () := ⟨rfl,rfl⟩

-- spec: values.alias.fixed ops.using.key
theorem escape :
    (ClosureEscape.pipeline here [] []).check [.both .closed alive] = .error (.inr ()) ∧
    (ClosureEscape.pipeline here [3] []).check [] = .error (.inr ()) ∧
    (ClosureEscape.pipeline here [] []).check [.both .closed .closed] = .ok [] :=
  ⟨rfl,rfl,rfl⟩

-- spec: values.alias.fixed ops.using.key
theorem blocked :
    (AliasGuard.stage solve [⟨root,.read⟩]).check (.current .runtime ⟨root,.write⟩) = .error () ∧
    (AliasGuard.stage solve [⟨root,.read⟩]).check (.current .runtime ⟨root,.read⟩) = .ok () ∧
    (ClosureEscape.pipeline here [] []).check [alive] = .error (.inr ()) :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.AliasEscape
