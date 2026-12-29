import Reference.Validity.StakePlan

/-! A proof report describes the supplied derivation for a particular
application. A successful report carries its semantic proof. This
interface handles even undecidable charter predicates. Absent evidence
rejects that application and says nothing about whether a proof exists. -/
namespace Reference.Validity.StakeCheck
open Proverb StakePlan StakeStore
variable {R : Type} [Charter R]

-- spec: perm.rules
theorem prepared (s : State R) (call : Call R) (p : Plan R) :
    prepare s call = .ok p ↔ Rule s call p := by
  constructor
  · rcases call with v|⟨⟨k,i⟩,a,b⟩|⟨⟨k,i⟩,⟨l,j⟩⟩|⟨k,i⟩|⟨⟨k,i⟩,v⟩|⟨⟨k,i⟩,⟨l,j⟩⟩ <;>
      simp only [prepare,bind_ok,found,guard_success,Except.ok.injEq]
    · rintro rfl; exact .create
    · rintro ⟨x,h,rfl⟩; exact .split h
    · rintro ⟨⟨rfl,diff⟩,x,a,y,b,rfl⟩; exact .join a b diff
    · rintro ⟨x,h,rfl⟩; exact .validate h
    · rintro ⟨x,h,rfl⟩; exact .update h
    · rintro ⟨rfl,x,a,y,b,rfl⟩; exact .oneOrTwo a b
  · intro h
    cases h with
    | create => rfl
    | split a | validate a | update a =>
      rw [prepare,bind_ok]
      exact ⟨_,(found ..).mpr a,rfl⟩
    | join a b d =>
      rw [prepare,guard_success]
      exact ⟨⟨rfl,d⟩,(bind_ok ..).mpr ⟨_,(found ..).mpr a,
        (bind_ok ..).mpr ⟨_,(found ..).mpr b,rfl⟩⟩⟩
    | oneOrTwo a b =>
      rw [prepare,guard_success]
      exact ⟨rfl,(bind_ok ..).mpr ⟨_,(found ..).mpr a,
        (bind_ok ..).mpr ⟨_,(found ..).mpr b,rfl⟩⟩⟩

-- spec: perm.rules
def planStage (s : State R) := Stage.ofDecision (prepare s) (Rule s) (prepared s)

-- spec: perm.rules
abbrev Evidence (R : Type) [Charter R] := (g : Need R) → Option (PLift (Holds g))

-- spec: perm.rules
inductive Paid (ev : Evidence R) : Need R → Prop where
  | trivial : Paid ev .free
  | proof : ev goal = some witness → Paid ev goal

-- spec: perm.rules
def paid (ev : Evidence R) (goal : Need R) : Bool :=
  match goal with
  | .free => true
  | _ => (ev goal).isSome

-- spec: perm.rules
theorem paid_iff (ev : Evidence R) (goal : Need R) : paid ev goal = true ↔ Paid ev goal := by
  constructor
  · cases goal
    · exact fun _ => .trivial
    all_goals
      intro h
      obtain ⟨_,got⟩ := Option.isSome_iff_exists.mp h
      exact .proof got
  · intro h
    cases h with
    | trivial => rfl
    | proof h =>
      unfold paid; split
      · rfl
      · rw [h]; rfl

-- spec: perm.charter.empty perm.rules
theorem sound {ev : Evidence R} (p : Paid ev goal) : Holds goal := by
  cases p with
  | trivial => exact True.intro
  | @proof g w _ => exact w.down

variable (s : State R) (ev : Evidence R)

-- spec: perm.rules
def Legal (call : Call R) (out : Outcome R) :=
  ∃ need, Rule s call ⟨need,out⟩ ∧ Paid ev need

-- spec: perm.rules
def run (call : Call R) : Except Unit (Outcome R) := do
  let candidate ← prepare s call
  if paid ev candidate.need then .ok candidate.out else .error ()

-- spec: perm.rules
theorem ran (call : Call R) (out : Outcome R) : run s ev call = .ok out ↔ Legal s ev call out := by
  simp only [run,bind_ok,prepared,guard_success,paid_iff,Except.ok.injEq]
  constructor
  · rintro ⟨⟨n,o⟩,h,ok,rfl⟩; exact ⟨n,h,ok⟩
  · rintro ⟨n,h,ok⟩; exact ⟨⟨n,out⟩,h,ok,rfl⟩

-- spec: perm.rules
def stage := Stage.ofDecision (run s ev) (Legal s ev) (ran s ev)

-- spec: perm.rules
theorem progress (call : Call R) :
    (∃ out, Legal s ev call out) ∨
    (¬ ∃ p, Rule s call p) ∨ ∃ p, Rule s call p ∧ ¬ Paid ev p.need := by
  cases h : prepare s call with
  | error e =>
    right; left
    rintro ⟨p,ok⟩; rw [← prepared,h] at ok; cases ok
  | ok p =>
    have rule := (prepared ..).mp h
    cases g : paid ev p.need with
    | true => exact .inl ⟨p.out,p.need,rule,(paid_iff ..).mp g⟩
    | false => exact .inr (.inr ⟨p,rule,fun ok => by rw [← paid_iff,g] at ok; cases ok⟩)

end Reference.Validity.StakeCheck
