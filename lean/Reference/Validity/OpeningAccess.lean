import Reference.Validity.Stage

/-! Access retained by accepted RFC 0046 and required for names by
RFC 0101. Module segments are resolved child identities. A unit is
a compilation tree, even when its source files are shared. Receiver
aliases have already been resolved to their canonical constructor.
Ordinary resolution supplies a single visible, applicable declaration
in the abstract checking environment before this decision. -/
namespace Reference.Validity.OpeningAccess

-- spec: logic.strategy.names logic.unfold.dependencies
structure Home where
  unitId : Nat
  path : List Nat

-- spec: logic.strategy.names
inductive Receiver where
  | declared (unitId constructor : Nat)
  | primitive (id : Nat)
  | tuple (arity : Nat)
  | builtin (id : Nat)
  deriving DecidableEq

-- spec: logic.strategy.names
inductive Owner where
  | free
  | member (receiver : Receiver)
  | inherited
  | abstractOnly
  | indirect

-- spec: logic.strategy.names logic.unfold.privacy
structure Caller where
  home : Home
  memberOf : Option Receiver

-- spec: logic.strategy.names logic.unfold.privacy
structure Target where
  home : Home
  owner : Owner

-- spec: logic.strategy.names logic.unfold.dependencies
def Descendant (parent child : Home) :=
  parent.unitId = child.unitId ∧ ∃ rest, parent.path ++ rest = child.path

-- spec: logic.strategy.names logic.unfold.dependencies
def prefixOf : List Nat → List Nat → Bool
  | [],_ => true
  | _::_,[] => false
  | x::xs,y::ys => decide (x = y) && prefixOf xs ys

-- spec: logic.strategy.names logic.unfold.dependencies
theorem prefix_iff (a b : List Nat) : prefixOf a b = true ↔ ∃ rest, a ++ rest = b := by
  induction a generalizing b with
  | nil => simp [prefixOf]
  | cons x xs ih =>
    cases b <;> simp [prefixOf,ih,exists_and_left]

-- spec: logic.strategy.names logic.unfold.dependencies
def within (parent child : Home) :=
  decide (parent.unitId = child.unitId) && prefixOf parent.path child.path

-- spec: logic.strategy.names logic.unfold.dependencies
theorem ancestry (parent child : Home) :
    within parent child = true ↔ Descendant parent child := by
  simp only [within,Descendant,Bool.and_eq_true,decide_eq_true_eq,prefix_iff]

-- spec: logic.strategy.names
def matchesOwner (c : Caller) : Owner → Bool
  | .free => true
  | .member r => decide (c.memberOf = some r)
  | _ => false

-- spec: logic.strategy.names logic.unfold.privacy
def permits (c : Caller) (t : Target) :=
  within t.home c.home && matchesOwner c t.owner

-- spec: logic.strategy.names logic.unfold.privacy
def Allowed (c : Caller) (t : Target) :=
  Descendant t.home c.home ∧
    (t.owner = .free ∨ ∃ r, t.owner = .member r ∧ c.memberOf = some r)

-- spec: logic.strategy.names logic.unfold.privacy
theorem allowed (c : Caller) (t : Target) : permits c t = true ↔ Allowed c t := by
  rcases t with ⟨h,o⟩
  cases o <;> simp [permits,ancestry,matchesOwner,Allowed]

-- spec: logic.strategy.names logic.unfold.privacy
def stage (c : Caller) : Stage Target Target Unit where
  valid t u := Allowed c t ∧ t = u
  rejects t _ := ¬ Allowed c t
  check t := if permits c t then .ok t else .error ()
  accepts t u := by rw [← allowed]; cases permits c t <;> simp
  errors t e := by cases e; simp [← allowed]

-- spec: logic.strategy.names logic.unfold.dependencies
theorem cross_unit (c : Caller) (t : Target) (foreign : t.home.unitId ≠ c.home.unitId) :
    permits c t = false := by simp [permits,within,foreign]

-- spec: logic.strategy.names
theorem local_member (h : Home) (a b : Receiver) :
    permits ⟨h,some a⟩ ⟨h,.member b⟩ = true ↔ a = b := by
  simp [allowed,Allowed,Descendant]

-- spec: logic.strategy.names
theorem free_helper (c : Caller) (h : Home) :
    permits c ⟨h,.free⟩ = true ↔ Descendant h c.home := by simp [allowed,Allowed]

-- spec: logic.strategy.names
theorem no_context (h : Home) (t : Target) (r : Receiver) (member : t.owner = .member r) :
    permits ⟨h,none⟩ t = false := by simp [permits,member,matchesOwner]

-- spec: logic.strategy.names
theorem no_supply (c : Caller) (h : Home) :
    permits c ⟨h,.inherited⟩ = false ∧ permits c ⟨h,.abstractOnly⟩ = false ∧
    permits c ⟨h,.indirect⟩ = false := by simp [permits,matchesOwner]

-- spec: logic.strategy.names logic.unfold.dependencies
theorem descend (a b c : Home) (first : Descendant a b) (second : Descendant b c) :
    Descendant a c := by
  obtain ⟨u,ys,hy⟩ := first
  obtain ⟨v,zs,hz⟩ := second
  exact ⟨u.trans v,ys ++ zs,by rw [← List.append_assoc,hy,hz]⟩

end Reference.Validity.OpeningAccess
