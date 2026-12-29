import Reference.Validity.RunCases
import Reference.Validity.StrategyStore

/-! A small kernel for the two arithmetic leaves in the storage cases.
The checked term explicitly references the lemma and its premise.
The checks compare resolved propositions at the current goal. -/
namespace Reference.Validity.StoreCases
open StrategyTerm StrategyGoal StrategyStore StoredProof StrategyRun
open StrategyCases (x y call)
open RunCases (compiler site due perms)
open SimplifyCases (weaker ltThree)

-- spec: logic.strategy.erase
def length : Source := .pair .call (.leaf (.name (.fn 21))) y
-- spec: logic.strategy.erase
def smaller : Goal := ⟨call 15 x length,[⟨1,call 15 (SplitCases.plusOne x) length⟩]⟩

-- spec: logic.strategy.erase logic.hole.store
def check : Check
  | ⟨p,[⟨1,h⟩]⟩,.join (.ordinary 8) (.ordinary 1) =>
    decide (p = weaker ∧ h = ltThree x)
  | ⟨p,[⟨1,h⟩]⟩,.join (.ordinary 9) (.ordinary 1) =>
    decide (p = smaller.proposition ∧ h = call 15 (SplitCases.plusOne x) length)
  | _,_ => false

-- spec: logic.strategy.erase logic.hole.store
def build : Builder Nat :=
  ⟨fun _ n => match n with
    | 0 => none
    | 1 => some (.join (.ordinary 8) (.strategy 3))
    | 2 => some (.join (.procedure 7) (.ordinary 1))
    | _ => some (.join (.ordinary n) (.ordinary 1)), check⟩

-- spec: logic.strategy.erase logic.strategy.run
def linear (key : Nat) : Code Nat Nat := fun g _ => RunCases.finish .linear g (some key)

-- spec: logic.strategy.erase logic.hole.store
def proof (key : Nat) : StoredProof.Term := .join (.ordinary key) (.ordinary 1)

-- spec: logic.strategy.erase logic.hole.store logic.strategy.run
theorem kept :
    (pipeline (compiler 4) site build .body).check (linear 8) = .ok ⟨.body,proof 8⟩ ∧
    replay check due (proof 8) = .ok (proof 8) ∧
    replay check smaller (proof 8) = .error () := ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.erase logic.hole.store logic.strategy.run
theorem in_signature :
    (pipeline (compiler 4) {site with goal := smaller} build .signature).check (linear 9) =
      .ok ⟨.signature,proof 9⟩ ∧
    replay check smaller (proof 9) = .ok (proof 9) := ⟨rfl,rfl⟩

-- spec: logic.strategy.erase
theorem leaves (a i len : Nat) : (a < 3 → a ≤ 3) ∧ (i+1 < len → i < len) :=
  ⟨Nat.le_of_lt,fun h => Nat.lt_trans (Nat.lt_succ_self i) h⟩

-- spec: logic.strategy.erase logic.hole.store logic.prove.strategy
theorem invalid :
    let attempt := (pipeline (compiler 4) site build .body).check
    attempt (linear 0) = .error (.inr ()) ∧
    attempt (linear 1) = .error (.inr ()) ∧
    attempt (linear 2) = .error (.inr ()) ∧
    attempt (linear 9) = .error (.inr ()) ∧
    attempt (fun _ _ => .done none) = .error (.inl (.atStrategy 7 (.noProof due))) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.strategy.erase logic.strategy.goal
theorem description :
    StrategyAccess.admit (n := 0) (kernel build) due (.directly (.proof 8)) = .error .description ∧
    write build due .body ⟨8,⟨perms,[]⟩⟩ = .ok ⟨.body,proof 8⟩ := ⟨rfl,rfl⟩

end Reference.Validity.StoreCases
