import Reference.Validity.AliasKeys
import Reference.Validity.AliasReach

/-! Resolve the four scope traits at the definition site. Two available members of one family can have different associated key types. A written mutable borrow needs authority even if the selected implementation holds the place shared. -/
namespace Reference.Validity.PeriodChoice
open YieldBase AliasKeys

-- spec: ops.using.exclusive ops.using.period ops.using.head
inductive Family where
  | ordinary
  | period (type : Nat)
  deriving DecidableEq

-- spec: ops.using.exclusive ops.using.period ops.using.head
structure Candidates where
  shared : Option Family
  exclusive : Option Family

-- spec: ops.using.exclusive ops.using.period ops.using.head
inductive Mark where
  | plain | amp | mutable
  deriving DecidableEq

-- spec: ops.using.exclusive ops.using.period ops.using.head
def Same : Family → Family → Prop
  | .ordinary,.ordinary | .period _,.period _ => True
  | _,_ => False

-- spec: ops.using.exclusive ops.using.period ops.using.head
def Coherent (c : Candidates) := ∀ s m, c.shared = some s → c.exclusive = some m → Same s m

-- spec: ops.using.exclusive ops.using.period ops.using.head
def compatible : Candidates → Bool
  | ⟨some .ordinary,some (.period _)⟩ | ⟨some (.period _),some .ordinary⟩ => false
  | _ => true

-- spec: ops.using.exclusive ops.using.period ops.using.head
theorem coherent (c : Candidates) : compatible c = true ↔ Coherent c := by
  rcases c with ⟨_|(_|_),_|(_|_)⟩ <;> simp [compatible,Coherent,Same]

-- spec: ops.using.exclusive ops.using.period ops.using.head
def component : Loan → Family → Component
  | .shared,.ordinary => .scope
  | .exclusive,.ordinary => .scopeMut
  | .shared,.period k => .during k
  | .exclusive,.period k => .duringMut k

-- spec: ops.using.exclusive ops.using.period ops.using.head
def receiver : Component → Loan
  | .scope | .during _ => .shared
  | .scopeMut | .duringMut _ => .exclusive

-- spec: ops.using.exclusive ops.using.period ops.using.head
theorem used (m : Loan) (f : Family) : receiver (component m f) = m := by
  cases m <;> cases f <;> rfl

variable (c : Candidates) (a : Loan) (m : Mark)

-- spec: ops.using.exclusive ops.using.period ops.using.head
inductive Selected : Component → Prop where
  | shared : Coherent c → c.shared = some f →
      (m = .mutable → a = .exclusive ∧ c.exclusive = none) →
      Selected (component .shared f)
  | exclusive : Coherent c → c.exclusive = some f → a = .exclusive →
      m ≠ .amp → (c.shared = none ∨ m = .mutable) →
      Selected (component .exclusive f)

-- spec: ops.using.exclusive ops.using.period ops.using.head
def choose : Except Unit Component :=
  if compatible c && (m != .mutable || a == .exclusive) then
    match c.shared,c.exclusive with
    | some f,none => .ok (component .shared f)
    | some f,some g =>
      if m = .mutable then .ok (component .exclusive g) else .ok (component .shared f)
    | none,some g =>
      if a = .exclusive ∧ m ≠ .amp then .ok (component .exclusive g) else .error ()
    | none,none => .error ()
  else .error ()

-- spec: ops.using.exclusive ops.using.period ops.using.head
theorem chosen (x : Component) : choose c a m = .ok x ↔ Selected c a m x := by
  unfold choose
  have ready : (compatible c && (m != .mutable || a == .exclusive)) = true ↔
      Coherent c ∧ (m ≠ .mutable ∨ a = .exclusive) := by
    simp only [Bool.and_eq_true,coherent,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · split
    next b =>
      have h := ready.mp b
      split
      · rintro ⟨⟩
        exact .shared h.1 (by assumption) (fun eq => ⟨h.2.resolve_left (fun ne => ne eq),by assumption⟩)
      · split
        · rintro ⟨⟩
          rename_i eq
          exact .exclusive h.1 (by assumption) (h.2.resolve_left (fun ne => ne eq))
            (by rw [eq]; decide) (.inr eq)
        · rintro ⟨⟩
          exact .shared h.1 (by assumption) (fun eq => False.elim (by contradiction))
      · split
        next e => rintro ⟨⟩; exact .exclusive h.1 (by assumption) e.1 e.2 (.inl (by assumption))
        · intro e; cases e
      · intro e; cases e
    · intro e; cases e
  · intro h
    cases h with
    | shared ok found cond =>
      rw [ite_eq_left (ready.mpr ⟨ok,(by
        by_cases h : m = .mutable
        · exact .inr (cond h).1
        · exact .inl h)⟩)]
      by_cases eq : m = .mutable
      · simp [found,(cond eq).2]
      · cases c.exclusive <;> simp [found,eq]
    | exclusive ok found auth amp priority =>
      rw [ite_eq_left (ready.mpr ⟨ok,.inr auth⟩)]
      rcases priority with s|s
      · simp [found,auth,amp,s]
      · cases c.shared <;> simp [found,auth,s]

-- spec: ops.using.exclusive ops.using.period ops.using.head
def stage (c : Candidates) (a : Loan) :=
  Stage.ofDecision (choose c a) (Selected c a) (chosen c a)

-- spec: ops.using.exclusive ops.using.head
theorem rights (h : Selected c a m x) :
    Provides a (receiver x) ∧ (m = .mutable → a = .exclusive) ∧
      (m = .amp → receiver x = .shared) := by
  cases h with
  | shared _ _ need => rw [used]; exact ⟨.inl rfl,fun eq => (need eq).1,fun _ => rfl⟩
  | exclusive _ _ eq ne _ => exact ⟨.inr eq,fun _ => eq,fun bad => (ne bad).elim⟩

end Reference.Validity.PeriodChoice
