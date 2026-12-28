import Reference.Validity.StrategyAccess

/-! A proof stored after reconstruction is ordinary syntax. Resolved
nodes distinguish ordinary references and rules from invocations of
a strategy or proof procedure. A node's payload is its resolved key.
A binary spine represents any number of children. -/
namespace Reference.Validity.StoredProof
open StrategyGoal

-- spec: logic.hole.store logic.strategy.erase
inductive Draft where
  | ordinary (key : Nat)
  | procedure (key : Nat)
  | strategy (key : Nat)
  | join (left right : Draft)

-- spec: logic.hole.store logic.strategy.erase
inductive Term where
  | ordinary (key : Nat)
  | join (left right : Term)

-- spec: logic.hole.store logic.strategy.erase
def expand : Term → Draft
  | .ordinary k => .ordinary k
  | .join l r => .join (expand l) (expand r)

-- spec: logic.hole.store logic.strategy.erase
def clean : Draft → Prop
  | .ordinary _ => True
  | .procedure _ | .strategy _ => False
  | .join l r => clean l ∧ clean r

-- spec: logic.hole.store logic.strategy.erase
def extract : Draft → Option Term
  | .ordinary k => some (.ordinary k)
  | .procedure _ | .strategy _ => none
  | .join l r => (extract l).bind fun a => (extract r).map (Term.join a)

-- spec: logic.hole.store logic.strategy.erase
theorem roundtrip (t : Term) : extract (expand t) = some t := by
  induction t <;> simp_all [extract,expand]

-- spec: logic.hole.store logic.strategy.erase
theorem recovered (d : Draft) (t : Term) : extract d = some t ↔ expand t = d := by
  constructor
  · induction d generalizing t with
    | ordinary k => intro h; cases Option.some.inj h; rfl
    | procedure | strategy => intro bad; contradiction
    | join l r left right =>
      simp only [extract,Option.bind_eq_some_iff,Option.map_eq_some_iff]
      rintro ⟨a,h,b,g,rfl⟩
      rw [expand,left _ h,right _ g]
  · rintro rfl
    exact roundtrip t

-- spec: logic.hole.store logic.strategy.erase
theorem storable (d : Draft) : (∃ t, extract d = some t) ↔ clean d := by
  induction d with
  | join a b l r =>
    simp only [extract,clean,← l,← r,Option.bind_eq_some_iff,Option.map_eq_some_iff]
    constructor
    · rintro ⟨_,x,h,y,g,_⟩; exact ⟨⟨x,h⟩,⟨y,g⟩⟩
    · rintro ⟨⟨x,h⟩,⟨y,g⟩⟩; exact ⟨_,x,h,y,g,rfl⟩
  | _ => simp [extract,clean]

-- spec: logic.hole.store logic.strategy.erase
def stage : Stage Draft Term Unit :=
  ⟨fun d t => expand t = d,fun d _ => ¬ clean d,
    fun d => match extract d with | none => .error () | some t => .ok t,
    fun d t => by rw [← recovered]; cases extract d <;> simp,
    fun d _ => by rw [← storable]; cases extract d <;> simp⟩

-- spec: logic.hole.store logic.strategy.erase
abbrev Check := Goal → Term → Bool

-- spec: logic.hole.store logic.strategy.erase
def replay (check : Check) (g : Goal) (t : Term) : Except Unit Term :=
  if check g t then .ok t else .error ()

-- spec: logic.hole.store logic.strategy.erase
theorem replayed (check : Check) (g : Goal) (t u : Term) :
    replay check g t = .ok u ↔ check g t = true ∧ t = u := by
  cases h : check g t <;> simp [replay,h]

-- spec: logic.hole.store logic.strategy.erase
theorem rejected (check : Check) (g : Goal) (t : Term) :
    replay check g t = .error () ↔ check g t = false := by
  cases h : check g t <;> simp [replay,h]

-- spec: logic.hole.store logic.strategy.erase
def replayStage (check : Check) (g : Goal) : Stage Term Term Unit :=
  ⟨fun t u => check g t = true ∧ t = u,fun t _ => check g t = false,replay check g,
    replayed check g,fun t _ => rejected check g t⟩

-- spec: logic.hole.store logic.strategy.erase
theorem checked (check : Check) (g : Goal) (t u : Term) (ok : replay check g t = .ok u) :
    clean (expand u) ∧ check g u = true := by
  obtain ⟨yes,rfl⟩ := (replayed ..).mp ok
  exact ⟨(storable ..).mp ⟨_,roundtrip _⟩,yes⟩

end Reference.Validity.StoredProof
