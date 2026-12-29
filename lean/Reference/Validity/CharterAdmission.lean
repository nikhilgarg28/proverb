import Reference.Validity.CharterMeaning

/-! Compose header checking and law installation. The logical
operations come from resolved definitions of the three data members.
Any implementation that makes all five signatures true can provide the
evidence for this judgment. There is no implicit discharge of a missing law. -/
namespace Reference.Validity.CharterAdmission
open CharterSurface CharterLaws Proverb

variable {R : Type} (o : Ops R) (s : Surface)

-- spec: perm.charter
def admit (r : CharterInstall.Report o) : Except Unit (Charter R) := do
  let _ ← stage.check s
  (CharterInstall.stage o).check r

-- spec: perm.charter
def Valid (r : CharterInstall.Report o) (c : Charter R) :=
  Matches s ∧ CharterInstall.Complete o r ∧ CharterInstall.operations c = o

-- spec: perm.charter
theorem admitted (r : CharterInstall.Report o) (c : Charter R) :
    admit o s r = .ok c ↔ Valid o s r c := by
  simp only [admit,bind_ok,Stage.accepts]
  exact ⟨fun ⟨_,a,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨(),a,b⟩⟩

-- spec: perm.charter
def decision := Stage.ofDecision (admit o s) (Valid o s) (admitted o s)

-- spec: perm.charter gen.trait.laws
theorem possible :
    (∃ r c, (decision o s).check r = .ok c) ↔ Matches s ∧
      ∀ l h, s.member (.law l) = some h →
        LawMeaning.Proves LawTotalOrder.typed id (CharterMeaning.member o h) := by
  constructor
  · rintro ⟨r,c,h⟩
    have v : Valid o s r c := (Stage.accepts ..).mp h
    have surface : stage.check s = .ok () := (Stage.accepts ..).mpr v.1
    exact ⟨v.1,(CharterMeaning.complete o s surface).mpr ⟨r,c,(Stage.accepts ..).mpr v.2⟩⟩
  · rintro ⟨m,laws⟩
    have surface : stage.check s = .ok () := (Stage.accepts ..).mpr m
    obtain ⟨r,c,h⟩ := (CharterMeaning.complete o s surface).mp laws
    exact ⟨r,c,(Stage.accepts ..).mpr ⟨m,(Stage.accepts ..).mp h⟩⟩

-- spec: perm.charter
theorem unique {r t c d} (h : Valid o s r c) (k : Valid o s t d) : c = d := by
  rw [← CharterInstall.recover c,← CharterInstall.recover d]
  have eq := h.2.2.trans k.2.2.symm
  congr 1

-- spec: perm.charter perm.invariant
theorem safe (h : (decision o s).check r = .ok c) :
    letI : Charter R := c
    StakeStore.Safe (StakeStore.initial : StakeStore.State R) ∧
    ∀ cs rs, (StakeTrace.stage (StakeStore.initial : StakeStore.State R)).check cs = .ok rs →
      ∀ recd ∈ rs, StakeStore.Safe recd.store := by
  have v : Valid o s r c := (Stage.accepts ..).mp h
  exact (CharterInstall.history o r ((Stage.accepts ..).mpr v.2)).2

end Reference.Validity.CharterAdmission
