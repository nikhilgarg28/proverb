import Reference.Validity.StoredProof
import Reference.Validity.StrategyRun

/-! A declaration position receives only the reconstructed term.
The separate dependency record belongs to checking. Neither kernel
checking nor replay gets the strategy's names, reads or permissions. -/
namespace Reference.Validity.StrategyStore
open StrategyGoal StoredProof StrategyRun StrategyReport
variable {N P : Type}

-- spec: logic.strategy.erase logic.prove.strategy
structure Builder (P : Type) where
  reconstruct : Goal → P → Option Draft
  check : Check

-- spec: logic.strategy.erase
inductive Place where
  | signature | body

-- spec: logic.strategy.erase
structure Entry where
  place : Place
  term : Term

-- spec: logic.strategy.erase logic.prove.strategy logic.hole.store
def kernel (b : Builder P) : StrategyAccess.Kernel P Term :=
  ⟨fun g p => (b.reconstruct g p).bind extract,b.check⟩

-- spec: logic.strategy.erase logic.prove.strategy logic.hole.store
def write (b : Builder P) (g : Goal) (place : Place) (out : Output P) : Except Unit Entry :=
  match (kernel b).build g out.description with
  | none => .error ()
  | some term => (replay b.check g term).map (fun t => ⟨place,t⟩)

-- spec: logic.strategy.erase logic.prove.strategy logic.hole.store
def Valid (b : Builder P) (g : Goal) (place : Place) (out : Output P) (entry : Entry) :=
  b.reconstruct g out.description = some (expand entry.term) ∧
    b.check g entry.term = true ∧ place = entry.place

-- spec: logic.strategy.erase logic.prove.strategy logic.hole.store
theorem written (b : Builder P) (g : Goal) (place : Place) (out : Output P) (entry : Entry) :
    write b g place out = .ok entry ↔ Valid b g place out entry := by
  constructor
  · unfold write
    split
    · intro bad; contradiction
    · rename_i term eq
      obtain ⟨d,found,ok⟩ := Option.bind_eq_some_iff.mp eq
      rw [← (recovered ..).mp ok] at found
      cases h : b.check g term with
      | false => simp [replay,h,Except.map]
      | true =>
        simp only [replay,h,ite_true,Except.map,Except.ok.injEq]
        rintro rfl
        exact ⟨found,h,rfl⟩
  · rcases entry with ⟨whereAt,t⟩
    rintro ⟨found,yes,rfl⟩
    simp only [write,kernel,found,Option.bind_some,roundtrip,replay,yes,ite_true,Except.map]

-- spec: logic.strategy.erase logic.prove.strategy
def stage (b : Builder P) (g : Goal) (place : Place) : Stage (Output P) Entry Unit :=
  Stage.ofDecision (write b g place) (Valid b g place) (written b g place)

-- spec: logic.strategy.erase logic.prove.strategy logic.strategy.run
def pipeline (c : StrategyEvent.Compiler) (site : Site N) (b : Builder P) (place : Place) :=
  (StrategyRun.stage P c site).thenDo (stage b site.goal place)

-- spec: logic.strategy.erase logic.prove.strategy logic.strategy.run
theorem completed (c : StrategyEvent.Compiler) (site : Site N) (b : Builder P) (place : Place)
    (code : Code N P) (entry : Entry) :
    (pipeline c site b place).check code = .ok entry ↔
      ∃ out, StrategyRun.Valid c site code out ∧ Valid b site.goal place out entry :=
  (pipeline c site b place).accepts code entry

-- spec: logic.strategy.erase logic.prove.strategy logic.strategy.goal
theorem admitted (b : Builder P) (g : Goal) (place : Place) (out : Output P) (t : Term) :
    write b g place out = .ok ⟨place,t⟩ ↔
      StrategyAccess.admit (n := 0) (kernel b) g (.proveBy (some out.description)) =
        .ok (.proof t) := by
  rw [written,StrategyAccess.accepted]
  simp [Valid,StrategyAccess.Valid,kernel,Option.bind_eq_some_iff,recovered]

-- spec: logic.strategy.erase logic.prove.strategy logic.strategy.goal
theorem sound (b : Builder P) (g : Goal) (place : Place) (out : Output P) (t : Term)
    (ok : write b g place out = .ok ⟨place,t⟩)
    (holds : Goal → Prop) (safe : ∀ g t, b.check g t = true → holds g) :
    holds g :=
  StrategyAccess.sound (kernel b) g _ _ ((admitted ..).mp ok) holds safe

-- spec: logic.strategy.erase logic.hole.store
theorem later (b : Builder P) (g : Goal) (place : Place) (out : Output P) (entry : Entry)
    (ok : write b g place out = .ok entry) :
    clean (expand entry.term) ∧ replay b.check g entry.term = .ok entry.term := by
  have yes := (written ..).mp ok
  exact ⟨(storable ..).mp ⟨_,roundtrip _⟩,(replayed ..).mpr ⟨yes.2.1,rfl⟩⟩

-- spec: logic.strategy.erase logic.strategy.crate
theorem separate (b : Builder P) (g : Goal) (place : Place) (p : P)
    (x y : StrategyBody.Context) :
    write b g place ⟨p,x⟩ = write b g place ⟨p,y⟩ := rfl

-- spec: logic.strategy.erase logic.hole.store
theorem signature (b : Builder P) (g : Goal) (out : Output P) (t : Term) :
    write b g .signature out = .ok ⟨.signature,t⟩ ↔
    write b g .body out = .ok ⟨.body,t⟩ := by simp [written,Valid]

end Reference.Validity.StrategyStore
