import Reference.Validity.PartUse
import Reference.Validity.Equivalence

/-! Interpret the arm at its actual witnesses. The type of a later
proposition can use earlier proofs. Only the proof judgment for a single
submitted term is a parameter. Nothing here searches for a proof. -/
namespace Reference.Validity.PartEvidence
open ArmParts PartUse Reference.Validity.Equivalence

-- spec: logic.prop.build.parts logic.prop.match.parts
inductive Family : List Part → Type where
  | done : Family []
  | step {p : Part} {ps : List Part} (claim : Prop) (test : Nat → Body claim)
      (next : claim → Family ps) :
      Family (p :: ps)

variable {ps : List Part}

-- spec: logic.prop.build.parts logic.prop.match.parts
def Holds : {xs : List Part} → Family xs → Prop
  | _, .done => True
  | _, .step q _ rest => ∃ h : q, Holds (rest h)

-- spec: logic.prop.build.parts
abbrev Evidence (t : Family ps) := Nat → Body (Holds t)

-- spec: logic.prop.build.parts
inductive Provides : {xs : List Part} → Family xs → List Nat → Prop where
  | done : Provides .done []
  | step {p : Part} {ps : List Part} {q : Prop} {test : Nat → Body q} {rest : q → Family ps} {h : q} :
      test x = .proved h → Provides (rest h) xs →
      Provides (.step (p := p) q test rest) (x :: xs)

-- spec: logic.prop.build.parts
def supply : {xs : List Part} → Family xs → List Nat → Bool
  | _, .done, [] => true
  | _, .step _ test rest, x :: xs =>
    match test x with
    | .proved h => supply (rest h) xs
    | _ => false
  | _, _, _ => false

-- spec: logic.prop.build.parts
theorem supplied (t : Family ps) (xs : List Nat) :
    supply t xs = true ↔ Provides t xs := by
  constructor
  · induction t generalizing xs with
    | done =>
      cases xs
      · exact fun _ => .done
      · simp [supply]
    | step q test rest ih =>
      cases xs with
      | nil => simp [supply]
      | cons x xs =>
        rw [supply]
        cases eq : test x with
        | proved h => exact fun ok => .step eq (ih h xs ok)
        | _ => simp
  · intro h
    induction h with
    | done => rfl
    | step e _ ih => rw [supply,e]; exact ih

-- spec: logic.prop.build.parts
def Justified (t : Family ps) (ev : Evidence t) : Packet Nat → Prop
  | .one x => Supplies (ev x)
  | .many x y xs => Provides t (x :: y :: xs)

-- spec: logic.prop.build.parts
def verify (t : Family ps) (ev : Evidence t) : Packet Nat → Bool
  | .one x => match ev x with
              | .proved _ => true
              | _ => false
  | .many x y xs => supply t (x :: y :: xs)

-- spec: logic.prop.build.parts
theorem verified (t : Family ps) (ev : Evidence t) (args : Packet Nat) :
    verify t ev args = true ↔ Justified t ev args := by
  cases args with
  | many => exact supplied ..
  | one x =>
    rw [verify,Justified]
    cases ev x <;> constructor <;> intro h <;> first | constructor | cases h

-- spec: logic.prop.build.parts
inductive Problem where
  | count (error : PartUse.Error)
  | unproved
  deriving DecidableEq, Repr

-- spec: logic.prop.build.parts
def build (t : Family ps) (ev : Evidence t) (args : Packet Nat) : Except Problem (Plan Nat) :=
  match assign ps args with
  | .error e => .error (.count e)
  | .ok out => if verify t ev args then .ok out else .error .unproved

-- spec: logic.prop.build.parts
def Refused (t : Family ps) (ev : Evidence t) (args : Packet Nat) : Problem → Prop
  | .count e => WrongCount ps args e
  | .unproved => (∃ out, Aligned ps args out) ∧ ¬ Justified t ev args

-- spec: logic.prop.build.parts
theorem built (t : Family ps) (ev : Evidence t) (args : Packet Nat) (out : Plan Nat) :
    build t ev args = .ok out ↔ Aligned ps args out ∧ Justified t ev args := by
  rw [build,← assigned,← verified]
  cases assign ps args with
  | error => simp
  | ok => cases verify t ev args <;> simp

-- spec: logic.prop.build.parts
theorem refused (t : Family ps) (ev : Evidence t) (args : Packet Nat) (e : Problem) :
    build t ev args = .error e ↔ Refused t ev args e := by
  cases e <;> simp only [Refused,← assigned,← verified,← wrong,build]
  all_goals cases assign ps args <;> cases verify t ev args <;> simp

-- spec: logic.prop.build.parts
def stage (t : Family ps) (ev : Evidence t) : Stage (Packet Nat) (Plan Nat) Problem :=
  ⟨fun args out => Aligned ps args out ∧ Justified t ev args,
   Refused t ev,build t ev,built t ev,refused t ev⟩

-- spec: logic.prop.build.parts
theorem condition (t : Family ps) (ev : Evidence t) (args : Packet Nat) (out : Plan Nat)
    (h : build t ev args = .ok out) : Holds t := by
  have proof := ((built ..).mp h).2
  cases args with
  | one x =>
    rw [Justified] at proof
    cases eq : ev x with
    | proved hy => exact hy
    | _ => rw [eq] at proof; cases proof
  | many x y xs =>
    suffices ∀ ts, Provides t ts → Holds t from this _ proof
    clear h proof ev
    intro ts given
    induction given with
    | done => exact True.intro
    | step e _ ih => exact ⟨_,ih⟩

/-- The binding for each slot (named or anonymous) has a proof of its
own proposition. Later slots see precisely that proof. A single slot
instead receives all of Holds. -/
-- spec: logic.prop.match.parts
inductive PerSlot : {xs : List Part} → Family xs → Plan (Option Nat) → Prop where
  | done : PerSlot .done []
  | step {p : Part} {ps : List Part} {q : Prop} {test : Nat → Body q} {rest : q → Family ps} (h : q) :
      PerSlot (rest h) tail → PerSlot (.step (p := p) q test rest) ((name,[p]) :: tail)

-- spec: logic.prop.match.parts
theorem slots (t : Family ps) (out : Plan (Option Nat)) (proof : Holds t)
    (aligned : out.map Prod.snd = targets ps) : PerSlot t out := by
  induction t generalizing out with
  | done =>
    cases out
    · constructor
    · simp [targets] at aligned
  | step q test rest ih =>
    obtain ⟨h,hrest⟩ := proof
    rcases out with _|⟨⟨name,parts⟩,tail⟩
    · simp [targets] at aligned
    · simp [targets] at aligned
      rw [aligned.1]
      exact .step h (ih h tail hrest aligned.2)

-- spec: logic.prop.match.parts logic.prop.build.parts
theorem eliminate (t : Family ps) (ev : Evidence t) (args : Packet Nat) (terms : Plan Nat)
    (made : build t ev args = .ok terms) (pat : Pattern) (out : Plan (Option Nat))
    (take : assign ps pat = .ok out) :
    match pat with
    | .one x => out = [(x,ps)] ∧ Holds t
    | .many a b ns => out.map Prod.fst = a :: b :: ns ∧ PerSlot t out := by
  have h := condition t ev args terms made
  have align := (assigned ..).mp take
  cases pat with
  | one => exact ⟨align,h⟩
  | many => exact ⟨align.1,slots t out h align.2⟩

end Reference.Validity.PartEvidence
