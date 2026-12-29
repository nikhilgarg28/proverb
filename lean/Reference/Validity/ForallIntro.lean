import Reference.Validity.PartSound

/-! Contextual checking of a proof closure. Work after binder
identities are resolved and written annotations normalized. The output
is the exact obligation for the body, with its lexical context. -/
namespace Reference.Validity.ForallIntro
open StrategyTerm StrategyParts

-- spec: logic.prop.forall
inductive Domain where
  | data (type : Source)
  | proof (proposition : Source)
  deriving DecidableEq

-- spec: logic.prop.forall
structure Parameter where
  key : Nat
  written : Option Domain

-- spec: logic.prop.forall
def domain (i : Option Nat) (a : Source) : Domain :=
  match i with
  | some _ => .data a
  | none => .proof a

-- spec: logic.prop.forall
def Fits (b : Parameter) (i : Option Nat) (a : Source) :=
  b.written = none ∨ b.written = some (domain i a)

-- spec: logic.prop.forall logic.strategy.steps
def enter (s : BranchGoals.Site) (f : Frame) (b : Parameter) (i : Option Nat)
    (a p : Source) : Frame :=
  extend {s with fresh := b.key} f i a p

-- spec: logic.prop.forall
def prepare (s : BranchGoals.Site) (f : Frame) : List Parameter → Option Frame
  | [] => some f
  | b :: bs =>
    match f.goal.proposition with
    | .pair (.bind i) a p =>
      if b.written.getD (domain i a) = domain i a then prepare s (enter s f b i a p) bs
      else none
    | _ => none

-- spec: logic.prop.forall logic.strategy.steps
inductive Body (s : BranchGoals.Site) : Frame → List Parameter → Frame → Prop where
  | done : Body s f [] f
  | step {f : Frame} {b : Parameter} :
    f.goal.proposition = .pair (.bind i) a p → Fits b i a →
    Extended {s with fresh := b.key} f i a p u →
    Body s u bs out → Body s f (b :: bs) out

-- spec: logic.prop.forall
theorem fits (b : Parameter) (i : Option Nat) (a : Source) :
    b.written.getD (domain i a) = domain i a ↔ Fits b i a := by
  cases h : b.written <;> simp [Fits,h]

-- spec: logic.prop.forall logic.strategy.steps
theorem prepared (s : BranchGoals.Site) (f : Frame) (bs : List Parameter) (out : Frame) :
    prepare s f bs = some out ↔ Body s f bs out := by
  constructor
  · induction bs generalizing f with
    | nil => intro eq; cases Option.some.inj eq; exact .done
    | cons b bs ih =>
      unfold prepare
      split
      · split
        · exact fun h => .step ‹_› ((fits ..).mp ‹_›) ((extended ..).mp rfl) (ih _ h)
        · intro h; contradiction
      · intro h; contradiction
  · intro h
    induction h with
    | done => rfl
    | step eq typed ext _ ih =>
      obtain rfl := (extended ..).mpr ext
      simp only [prepare,eq,(fits ..).mpr typed,ite_true,enter,ih]

-- spec: logic.prop.forall
theorem rejected (s : BranchGoals.Site) (f : Frame) (bs : List Parameter) :
    prepare s f bs = none ↔ ¬ ∃ out, Body s f bs out := by
  simp only [← prepared]
  cases prepare s f bs <;> simp

-- spec: logic.prop.forall
def stage (s : BranchGoals.Site) (f : Frame) : Stage (List Parameter) Frame Unit :=
  ⟨Body s f,fun bs _ => ¬ ∃ out, Body s f bs out,
    fun bs => match prepare s f bs with | some out => .ok out | none => .error (),
    fun bs out => by rw [← prepared]; cases prepare s f bs <;> simp,
    fun bs _ => by rw [← rejected]; cases prepare s f bs <;> simp⟩

-- spec: logic.prop.forall logic.strategy.steps
def Hygienic {s : BranchGoals.Site} {W : Type} (m : PartSound.Interpretation s W)
    (f : Frame) : List Parameter → Prop
  | [] => True
  | b :: bs => PartSound.Fresh m f ∧ ∀ i a p u,
      f.goal.proposition = .pair (.bind i) a p →
      Extended {s with fresh := b.key} f i a p u → Hygienic m u bs

-- spec: logic.prop.forall logic.strategy.steps
theorem sound {s : BranchGoals.Site} {W : Type} (m : PartSound.Interpretation s W)
    (f : Frame) (bs : List Parameter) (out : Frame)
    (path : Body s f bs out)
    (fresh : Hygienic m f bs)
    (body : PartSound.Proves m out) : PartSound.Proves m f := by
  induction path with
  | done => exact body
  | @step i a p u bs out f b eq typed ext next ih =>
    apply PartSound.introduction m _ _ _ _ eq fresh.1
    have yes := ih (fresh.2 _ _ _ _ eq ext) body
    cases ext with
    | «variable» => exact yes
    | premise =>
      intro w locals facts
      apply yes w locals
      intro x mem
      rcases List.mem_cons.mp mem with rfl|old
      · exact facts ⟨s.fresh,a⟩ (.head _)
      · exact facts x (.tail _ old)

end Reference.Validity.ForallIntro
