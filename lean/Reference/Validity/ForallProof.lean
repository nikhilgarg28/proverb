import Reference.Validity.ForallIntro
import Reference.Validity.ForallUse

/-! An application is checked at the arguments actually supplied.
An expected proposition can compare the result but cannot contribute
another argument. A closure supplies the same proof interface as
a named fact or a result of a call. -/
namespace Reference.Validity.ForallProof
open StrategyTerm StrategyParts ForallUse StrategySpecialize

-- spec: logic.prop.forall
structure Request where
  written : List Argument
  expected : Source

-- spec: logic.prop.forall
def check (s : Site) (p : Source) (req : Request) :=
  match applyArgs s p req.written with
  | none => false
  | some q => decide (q = req.expected)

-- spec: logic.prop.forall
theorem checked (s : Site) (p : Source) (req : Request) :
    check s p req = true ↔ Uses s p req.written req.expected := by
  rw [← applied,check]
  cases applyArgs s p req.written <;> simp

-- spec: logic.prop.forall
theorem no_inference (s : Site) (p expected : Source) :
    check s p ⟨[],expected⟩ = true ↔ p = expected := by
  simp [check,applyArgs]

-- spec: logic.prop.forall
theorem requires_value (s : Site) (i : Nat) (d p : Source) (req : Request)
    (different : .pair (.bind (some i)) d p ≠ req.expected)
    (yes : check s (.pair (.bind (some i)) d p) req = true) :
    ∃ t a rest, req.written = .value t :: rest ∧ s.reader.typed d t a ∧
      Uses s (SpecializeTerm.applyAt i a p) rest req.expected :=
  ((explicit ..).mp ((checked ..).mp yes)).resolve_left fun h => different h.2.symm

-- spec: logic.prop.forall
theorem premise (s : Site) (i : Nat) (d p q out : Source) (t : Term) (h : Option Nat) :
    check s (.pair (.bind (some i)) d (.pair (.bind none) p q))
        ⟨[.value t,.evidence h],out⟩ = true ↔
      ∃ a, s.reader.typed d t a ∧
        s.premise (SpecializeTerm.applyAt i a p) h = true ∧
        SpecializeTerm.applyAt i a q = out := by
  rw [checked,← applied]
  cases eq : s.reader.read d t with
  | none => simp [applyArgs,eq,← s.reader.checked]
  | some a =>
    simp only [applyArgs,eq,Option.bind_some,SpecializeTerm.applyAt,StrategySwap.replace,
      reduceCtorEq,ite_false,← s.reader.checked]
    split <;> simp_all

-- spec: logic.prop.forall
def close (site : BranchGoals.Site) (f : Frame) (bs : List ForallIntro.Parameter)
    (body : Frame → Bool) : Bool :=
  match ForallIntro.prepare site f bs with
  | none => false
  | some due => body due

-- spec: logic.prop.forall
theorem closed (site : BranchGoals.Site) (f : Frame) (bs : List ForallIntro.Parameter)
    (body : Frame → Bool) :
    close site f bs body = true ↔ ∃ due, ForallIntro.Body site f bs due ∧ body due = true := by
  simp only [close,← ForallIntro.prepared]
  cases ForallIntro.prepare site f bs <;> simp

-- spec: logic.prop.forall logic.strategy.steps
theorem binders (s : BranchGoals.Site) (x h : Nat) (d p q : Source)
    (facts : List StrategyGoal.Fact) (locals : List (Nat × Source)) (body : Frame → Bool) :
    close s ⟨⟨.pair (.bind (some x)) d (.pair (.bind none) p q),facts⟩,locals⟩
      [⟨x,none⟩,⟨h,none⟩] body =
    body ⟨⟨q,⟨h,p⟩ :: facts⟩,(x,d) :: locals⟩ := by
  simp [close,ForallIntro.prepare,ForallIntro.enter,extend]

-- spec: logic.prop.forall logic.strategy.steps
theorem semantic {V : Type} (m : Meaning V) (i : Nat) (d p : Source)
    (x : V) (member : m.member (value m d) x)
    (closure : ∀ v, m.member (value m d) v →
      m.holds (BoundValue.eval m.toModel (BoundValue.push (fun _ => m.base) v)
        (describe [some i] p))) :
    m.holds (value m (.pair (.bind (some i)) d p)) ∧
      m.holds (BoundValue.eval m.toModel (BoundValue.push (fun _ => m.base) x)
        (describe [some i] p)) := by
  have forms := m.universal (value m d) (fun v =>
    BoundValue.eval m.toModel (BoundValue.push (fun _ => m.base) v) (describe [some i] p))
  have all := forms.mpr closure
  exact ⟨all,forms.mp all x member⟩

-- spec: logic.prop.forall logic.strategy.steps
theorem closure_application {site : BranchGoals.Site} {W V : Type}
    (intro : PartSound.Interpretation site W) (elim : W → Meaning V)
    (s : Site) (f body : Frame) (bs : List ForallIntro.Parameter)
    (args : List Argument) (out : Source)
    (prepared : ForallIntro.Body site f bs body) (fresh : ForallIntro.Hygienic intro f bs)
    (proved : PartSound.Proves intro body)
    (used : Uses s f.goal.proposition args out) (safe : ForallUse.Fresh s f.goal.proposition args)
    (agree : ∀ w p, p = f.goal.proposition ∨ p = out →
      ((intro.model w).holds p ↔ (elim w).holds (value (elim w) p)))
    (typed : ∀ w d t a, s.reader.typed d t a → (elim w).member (value (elim w) d) (value (elim w) a))
    (premises : ∀ w, PartSound.Locals intro w f → PartSound.Facts intro w f →
      ∀ pre h, s.premise pre h = true → (elim w).holds (value (elim w) pre))
    (mp : ∀ w p q, (elim w).holds (value (elim w) (.pair (.bind none) p q)) →
      (elim w).holds (value (elim w) p) → (elim w).holds (value (elim w) q)) :
    PartSound.Proves intro (focus f out) := by
  intro w locals facts
  have proof := ForallIntro.sound intro f bs body prepared fresh proved w locals facts
  exact (agree w out (.inr rfl)).mpr (ForallUse.sound s (elim w) (typed w) (premises w locals facts)
    (mp w) _ _ _ used safe ((agree w _ (.inl rfl)).mp proof))

end Reference.Validity.ForallProof
