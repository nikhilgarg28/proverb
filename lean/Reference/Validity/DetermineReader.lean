import Reference.Validity.DetermineCases
import Reference.Validity.CharterReader

/-! Specialize the general agreement test to a Reader borrow.
The indices use the same normalized identities as CharterReader.
Separate receiver checking and the key occurring only on the ordinary
borrow from the stake occurring in the contract. -/
namespace Reference.Validity.DetermineReader
open CharterReader DetermineTree DetermineAgreement DetermineCases

-- spec: fn.contract.determined perm.charter
def project (c : Call) : DetermineInputs.Call :=
  { simple [.app (.app (.fixed c.held.carrier) (.generic (.logical 0,c.held.key)))
      (.generic (.logical 1,c.held.stake))]
      [.omitted (.hidden (.operator 0) (.generic (.logical 1)))] with
    written := fun
      | .logical 0 => c.named.map Prod.fst
      | .logical 1 => c.named.map Prod.snd
      | _ => none }

-- spec: fn.contract.determined perm.charter
def Agrees (c : Call) :=
  Chosen noHoles (project c) (.logical 0) c.held.key ∧
  Chosen noHoles (project c) (.logical 1) c.held.stake

-- spec: fn.contract.determined perm.charter
theorem exact_reading (c : Call) :
    CharterReader.Valid c c.held ↔ c.receiver = c.held.carrier ∧ Agrees c := by
  rcases c with ⟨tag,_|⟨k,v⟩,a⟩
  · have x : Agrees ⟨tag,none,a⟩ := ⟨(chosen ..).mp rfl,(chosen ..).mp rfl⟩
    simp [CharterReader.Valid,x]
  · let r : Call := ⟨tag,some (k,v),a⟩
    let q := project r
    have key : q.written (.logical 0) = some k := rfl
    have stake : q.written (.logical 1) = some v := rfl
    have x : DetermineInputs.ordinary q (.logical 0) ++ DetermineInputs.fromHash q (.logical 0) =
        [a.key] := rfl
    have y : DetermineInputs.ordinary q (.logical 1) ++ DetermineInputs.fromHash q (.logical 1) =
        [a.stake] := rfl
    change CharterReader.Valid r a ↔ tag = a.carrier ∧
      Chosen noHoles q (.logical 0) a.key ∧ Chosen noHoles q (.logical 1) a.stake
    rw [DetermineChoice.written noHoles key,DetermineChoice.written noHoles stake,x,y]
    simp [CharterReader.Valid,r,Met,noHoles,eq_comm]

-- spec: fn.contract.determined perm.charter
theorem contract (c : Call) (h : Agrees c) :
    (DetermineSignature.stage noHoles).check (project c) =
      .ok ⟨[.hidden (.operator 0) (.generic (.logical 1,c.held.stake))],[]⟩ := by
  rw [Stage.accepts]
  exact ⟨.cons (.hidden (.generic h.2)) .nil,.nil⟩

-- spec: fn.contract.determined perm.charter
theorem spare (a : Argument) :
    Agrees ⟨a.carrier,none,a⟩ ∧
    (DetermineSignature.stage noHoles).check (project ⟨a.carrier,none,a⟩) =
      .ok ⟨[.hidden (.operator 0) (.generic (.logical 1,a.stake))],[]⟩ := by
  have h := ((exact_reading _).mp ((Stage.accepts ..).mp (inferred a))).2
  exact ⟨h,contract _ h⟩

-- spec: fn.contract.determined perm.charter
theorem mismatch (a : Argument) (different : k ≠ a.key) (v : Nat) :
    ¬ Agrees ⟨a.carrier,some (k,v),a⟩ := by
  intro h
  have ok := (exact_reading _).mpr ⟨rfl,h⟩
  exact CharterReader.stage.exclusive ok
    ((Stage.errors ..).mp (CharterReader.mismatch a different))

end Reference.Validity.DetermineReader
