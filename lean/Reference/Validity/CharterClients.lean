import Reference.Validity.CharterCount
import Reference.Validity.StakeBoundary
import Reference.Validity.ScopeTupleCharter

/-! Compose implementing the charter, using the bound and constructing
shares. The assertion about all possible reports is semantic. Building
a report from arbitrary source proofs is a separate elaboration problem. -/
namespace Reference.Validity.CharterClients
open Proverb CharterLaws CharterSurface CharterAdmission StakeStore StakeCertificate

-- spec: perm.charter gen.trait.laws
theorem realizable (o : Ops R) (s : Surface) :
    (∃ r c, (decision o s).check r = .ok c) ↔
      Matches s ∧ LawUses.Charter o.join o.empty o.valid := by
  rw [← CharterInstall.possible]
  constructor
  · rintro ⟨r,c,h⟩
    have v : CharterAdmission.Valid o s r c := (Stage.accepts ..).mp h
    exact ⟨v.1,r,c,(Stage.accepts ..).mpr v.2⟩
  · rintro ⟨m,r,c,h⟩
    exact ⟨r,c,(Stage.accepts ..).mpr ⟨m,(Stage.accepts ..).mp h⟩⟩

-- spec: perm.charter
def surface : Surface := ⟨true,fun k => some (expected k)⟩

-- spec: perm.charter
def piece (n : Nat) : Ops Unit := ⟨fun a _ => a,fun _ => 0 = n,()⟩

-- spec: perm.charter gen.trait.laws
theorem lawful : ∃ r c, (decision (piece 0) surface).check r = .ok c :=
  (realizable ..).mpr ⟨⟨rfl,fun _ => rfl⟩,LawUses.piece⟩

-- spec: perm.charter gen.trait.laws perm.charter.empty
theorem invalid (r : CharterInstall.Report (piece 1)) :
    (decision (piece 1) surface).check r = .error () := by
  rw [Stage.errors]
  rintro ⟨c,h⟩
  exact LawUses.invalid_empty ((realizable ..).mp ⟨r,c,(Stage.accepts ..).mpr h⟩).2

-- spec: perm.charter perm.asset perm.invariant perm.rules
theorem created {o : Ops R} {s : Surface} {r : CharterInstall.Report o} {c : Charter R}
    (admit : (decision o s).check r = .ok c) (e : StakeAsset.Classes)
    (bound : StakeAsset.Eligible e tag) :
    letI := c
    let st : State R := initial
    (StakeAsset.stage e).check (.type tag) = .ok (.logical tag) ∧
    Permitted st (.create o.empty) ⟨issue st o.empty,.created st.next o.empty⟩ ∧
    Safe (issue st o.empty) := by
  letI := c
  have eq := (show CharterAdmission.Valid o s r c from (Stage.accepts ..).mp admit).2.2
  have empty : Charter.valid o.empty := by rw [← eq]; exact c.valid_empty
  have start := (CharterAdmission.safe _ _ admit).1
  have create := StakeBoundary.carrier e bound o.empty initial empty
  exact ⟨create.1,create.2,(StakeStore.created start _).mpr empty⟩

-- spec: perm.charter fn.contract.determined
theorem borrowed (a : CharterReader.Argument) :
    (CharterReader.stage.check ⟨a.carrier,none,a⟩ = .ok a) ∧
    (CharterReader.stage.check ⟨a.carrier,some (a.key,a.stake),a⟩ = .ok a) ∧
    DetermineReader.Agrees ⟨a.carrier,some (a.key,a.stake),a⟩ := by
  let call : CharterReader.Call := ⟨a.carrier,some (a.key,a.stake),a⟩
  have ok : CharterReader.Valid call a := ⟨rfl,rfl,by simp [call]⟩
  exact ⟨CharterReader.inferred a,(Stage.accepts ..).mpr ok,
    ((DetermineReader.exact_reading call).mp ok).2⟩

-- spec: perm.charter perm.asset fn.contract.determined
theorem relay (a : CharterReader.Argument) (fresh : a.key ≠ key) :
    CharterReader.stage.check ⟨a.carrier,some (key,a.stake),a⟩ = .error () ∧
    ¬ DetermineReader.Agrees ⟨a.carrier,some (key,a.stake),a⟩ :=
  ⟨CharterReader.mismatch a fresh.symm,DetermineReader.mismatch a fresh.symm _⟩

-- spec: perm.charter
theorem wrong_kind (env : List ContractOutputs.Local) (goal : Nat) :
    CharterResults.check env goal .value = .error () := rfl

end Reference.Validity.CharterClients
