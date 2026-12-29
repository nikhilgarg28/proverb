import Reference.Validity.DecidableMember

/-! One identity comparison after type resolution. Both constructor
tags and the aligned field comparisons are inputs. The key of an
opaque call identifies its two operands at their captured versions.
Proof fields have already been omitted by the ordinary derive rule.
Only this evaluation rule is considered here. A separate explicit
opening can later provide equations for a handwritten method. -/
namespace Reference.Validity.KnownIdentity
open DecidableMember

-- spec: logic.decide.known
inductive Origin where
  | library | derived | written

-- spec: logic.decide.known
inductive Query where
  | number (x y : Int)
  | boolean (x y : Bool)
  | constructor (origin : Origin) (key left right : Nat) (fields : Query)
  | pair (left right : Query)
  | empty
  | unknown (key : Nat)

-- spec: logic.decide.known
inductive Residual where
  | bit (b : Bool)
  | call (key : Nat)
  | pair (a b : Residual)

-- spec: logic.decide.known
def combine : Residual → Residual → Residual
  | .bit a,.bit b => .bit (a && b)
  | a,b => .pair a b

-- spec: logic.decide.known
def reduce : Query → Residual
  | .number x y => .bit (decide (x = y))
  | .boolean x y => .bit (x == y)
  | .constructor .written key .. | .unknown key => .call key
  | .constructor _ _ l r fields => if l = r then reduce fields else .bit false
  | .pair a b => combine (reduce a) (reduce b)
  | .empty => .bit true

-- spec: logic.decide.known
def Merged (a b : Residual) (result : Residual) : Prop :=
  match a,b with
  | .bit x,.bit y => ∃ z, result = Residual.bit z ∧ (z = true ↔ x = true ∧ y = true)
  | _,_ => result = Residual.pair a b

-- spec: logic.decide.known
theorem merged (a b out : Residual) : combine a b = out ↔ Merged a b out := by
  cases a <;> cases b <;> simp only [combine,Merged] <;> try exact eq_comm
  constructor
  · rintro rfl; exact ⟨_,rfl,iff_of_eq (Bool.and_eq_true ..)⟩
  · rintro ⟨z,rfl,h⟩
    exact congrArg Residual.bit (Bool.eq_iff_iff.mpr ((iff_of_eq (Bool.and_eq_true ..)).trans h.symm))

-- spec: logic.decide.known
inductive Reduction : Query → Residual → Prop where
  | number : (b = true ↔ x = y) → Reduction (.number x y) (.bit b)
  | boolean : (b = true ↔ x = y) → Reduction (.boolean x y) (.bit b)
  | written : Reduction (.constructor .written key l r fields) (.call key)
  | hidden : Reduction (.unknown key) (.call key)
  | matched : src ≠ Origin.written → Reduction fields out →
      Reduction (.constructor src key tag tag fields) out
  | different : src ≠ Origin.written → l ≠ r →
      Reduction (.constructor src key l r fields) (.bit false)
  | pair : Reduction x a → Reduction y b → Merged a b out → Reduction (.pair x y) out
  | empty : Reduction .empty (.bit true)

-- spec: logic.decide.known
theorem reduced (q : Query) (out : Residual) : reduce q = out ↔ Reduction q out := by
  constructor
  · rintro rfl
    induction q with
    | number => exact .number decide_eq_true_iff
    | boolean => exact .boolean beq_iff_eq
    | constructor src key l r fields ih =>
      cases src with
      | written => exact .written
      | _ =>
        by_cases h : l = r
        · subst r; simp [reduce]; exact .matched (by intro bad; contradiction) ih
        · simp [reduce,h]; exact .different (by intro bad; contradiction) h
    | pair _ _ l r => exact .pair l r ((merged ..).mp rfl)
    | empty => exact .empty
    | unknown => exact .hidden
  · intro valid
    induction valid with
    | number h =>
      exact congrArg Residual.bit (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans h.symm))
    | boolean h =>
      exact congrArg Residual.bit (Bool.eq_iff_iff.mpr (beq_iff_eq.trans h.symm))
    | matched ok _ ih => rename_i src _ _ _ _; cases src <;> simp_all [reduce]
    | different ok _ => rename_i src _ _ _ _; cases src <;> simp_all [reduce]
    | pair _ _ eq l r => rw [reduce,l,r]; exact (merged ..).mpr eq
    | _ => rfl

-- spec: logic.decide.known
def stage : Stage Query Residual Empty :=
  ⟨Reduction,fun _ _ => False,fun q => .ok (reduce q),
    fun q out => by simp only [Except.ok.injEq,reduced],fun _ e => nomatch e⟩

-- spec: logic.decide.known
def Holds (facts : Nat → Prop) : Query → Prop
  | .number x y => x = y
  | .boolean x y => x = y
  | .constructor .written key .. | .unknown key => facts key
  | .constructor _ _ l r fields => l = r ∧ Holds facts fields
  | .pair a b => Holds facts a ∧ Holds facts b
  | .empty => True

-- spec: logic.decide.known
def Meaning (facts : Nat → Prop) : Residual → Prop
  | .bit b => b = true
  | .call key => facts key
  | .pair a b => Meaning facts a ∧ Meaning facts b

-- spec: logic.decide.known
theorem combined (facts : Nat → Prop) (a b : Residual) :
    Meaning facts (combine a b) ↔ Meaning facts a ∧ Meaning facts b := by
  cases a <;> cases b <;> simp [combine,Meaning]

-- spec: logic.decide.known
theorem sound (facts : Nat → Prop) (q : Query) :
    Meaning facts (reduce q) ↔ Holds facts q := by
  induction q with
  | constructor src key l r fields ih =>
    cases src <;> by_cases h : l = r <;> simp [reduce,Holds,Meaning,h,ih]
  | pair _ _ l r => rw [reduce,combined,Holds,l,r]
  | _ => simp [reduce,Holds,Meaning]

-- spec: logic.decide.known gen.std.decidable-eq
theorem agreement {A : Type} (e : Entry A) (x y : A) (facts : Nat → Prop)
    (q : Query) (represents : Holds facts q ↔ x = y) (b : Bool) (known : reduce q = .bit b) :
    b = e.same x y := by
  have law := sound facts q
  rw [known] at law
  exact Bool.eq_iff_iff.mpr (law.trans (represents.trans (e.decides x y).symm))

-- spec: logic.decide.known
def Ground : Query → Prop
  | .unknown _ | .constructor .written .. => False
  | .pair a b => Ground a ∧ Ground b
  | .constructor _ _ l r fields => l = r → Ground fields
  | _ => True

-- spec: logic.decide.known
theorem computes (q : Query) : (∃ b, reduce q = .bit b) ↔ Ground q := by
  induction q with
  | constructor src key l r fields ih =>
    cases src <;> by_cases eq : l = r <;> simp [reduce,Ground,eq,ih]
  | pair a b l r =>
    rw [reduce,Ground,← l,← r]
    cases reduce a <;> cases reduce b <;> simp [combine]
  | _ => simp [reduce,Ground]

end Reference.Validity.KnownIdentity
