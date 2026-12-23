import Machine

namespace Companies

namespace Partial
abbrev Pair := Option Payload × Option Payload

def finish : Pair → Option (Payload × Payload)
  | (some x, some y) => some (x,y)
  | _ => none

theorem complete (p : Pair) (x y : Payload) :
    finish p = some (x,y) ↔ p = (some x,some y) := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> simp [finish]

/-- The slot's payload can carry another cell's ownership. Taking it
    preserves those holdings and leaves the sibling untouched. -/
theorem takeFirst (x : Payload) (y : Option Payload) :
    move (some x) none = some (none,some x) ∧ finish (none,y) = none ∧
    holdings (some x) + holdings y = holdings none + holdings y + holdings (some x) := by
  refine ⟨rfl,rfl,?_⟩
  funext j
  simp [holdings,Nat.add_comm]

/-- Disjoint whole-cell ownership cannot be duplicated even with a
    different value or a different owner name. -/
theorem duplicate (i : Cell) (outside : Assets) :
    ¬ (∀ j, (single i 1 + single i 1 + outside) j ≤ 1) := by
  intro ok
  have := ok i
  simp [single] at this
  omega

end Partial

namespace Arena
/-- A fixed slot with a generation. The copyable Handle is checked against
    the unique active Share. The public operations seal the choice of successor. -/
inductive Phase where | vacant | stored | onLoan
  deriving DecidableEq, Repr
open Phase
abbrev Tag := Nat × Phase
structure Handle where
  cell : Cell
  generation : Nat
  deriving DecidableEq, Repr

def units : Phase → Nat
  | stored => 1
  | _ => 0

def balanced (p : Stakes Tag) (s : Nat) :=
  ∃ g k, p = issue (g,k) ∧ s = units k

def access (i : Cell) (g : Nat) (k : Phase) (h : Handle) :=
  decide (h = ⟨i,g⟩ ∧ k = stored)

theorem stale (i : Cell) (g : Nat) : access i (g+1) stored ⟨i,g⟩ = false := by
  simp [access]

theorem unavailable (i : Cell) (g : Nat) (h : Handle) :
    access i g onLoan h = false := by simp [access]

private theorem sole (a b : Tag) (f : Stakes Tag) (e : issue a + f = issue b) :
    a = b ∧ f = fun _ => 0 := by
  have eq : a = b := by
    by_cases ne : a = b
    · exact ne
    have := congrFun e a
    simp [issue,ne] at this
  subst b
  refine ⟨rfl, funext fun i => ?_⟩
  have := congrFun e i
  simp at this
  exact this

private theorem transition (i : Cell) (g h : Nat) (a b : Phase) (x y : Nat)
    (qty : units a + x = units b + y) (bound : units a + x ≤ 1) :
    Exchange (At i balanced) (issue (g,a)) (single i x) (issue (h,b)) (single i y) := by
  apply exactCell
  rintro f n ⟨j,k,hf,rfl⟩
  obtain ⟨e,rfl⟩ := sole _ _ _ hf
  cases e
  refine ⟨units b, ⟨h,b,?_,rfl⟩,bound,qty⟩
  funext l; simp

theorem insert (i : Cell) (g : Nat) :
    Exchange (At i balanced) (issue (g,vacant)) (single i 1)
      (issue (g,stored)) (single i 0) := transition _ _ _ _ _ _ _ rfl (by decide)

theorem lend (i : Cell) (g : Nat) :
    Exchange (At i balanced) (issue (g,stored)) (single i 0)
      (issue (g,onLoan)) (single i 1) := transition _ _ _ _ _ _ _ rfl (by decide)

theorem giveBack (i : Cell) (g : Nat) :
    Exchange (At i balanced) (issue (g,onLoan)) (single i 1)
      (issue (g,stored)) (single i 0) := transition _ _ _ _ _ _ _ rfl (by decide)

theorem remove (i : Cell) (g : Nat) :
    Exchange (At i balanced) (issue (g,stored)) (single i 0)
      (issue (g+1,vacant)) (single i 1) := transition _ _ _ _ _ _ _ rfl (by decide)

/-- Negative control. The bare balance rule admits rewinding a generation
    and making an old handle current. The library must restrict transitions. -/
theorem rawRewind (i : Cell) (g : Nat) :
    Exchange (At i balanced) (issue (g+1,stored)) (single i 0)
        (issue (g,stored)) (single i 0) ∧ access i g stored ⟨i,g⟩ = true :=
  ⟨transition _ _ _ _ _ _ _ rfl (by decide),by simp [access]⟩

theorem noRemoveDuringLoan (i : Cell) (g : Nat) :
    ¬ Exchange (At i balanced) (issue (g,onLoan)) (single i 0)
        (issue (g+1,vacant)) (single i 1) := by
  intro h
  let z : Stakes Tag := fun _ => 0
  have ok : At i balanced (issue (g,onLoan) + z) (single i 0) := by
    refine ⟨0,⟨g,onLoan,?_,rfl⟩,rfl⟩
    funext l; simp [z]
  obtain ⟨t,_,_,e⟩ := h z _ ok
  have := congrFun e i
  simp [single] at this

/-- A different origin cannot be returned even at the correct generation.
    This check needs no information about physical addresses. -/
theorem wrongOrigin (i j : Cell) (ne : i ≠ j) (g : Nat) :
    ¬ Exchange (At i balanced) (issue (g,onLoan)) (single j 1)
        (issue (g,stored)) (single i 0) := by
  intro h
  let z : Stakes Tag := fun _ => 0
  have ok : At i balanced (issue (g,onLoan) + z) (single i 0) := by
    refine ⟨0,⟨g,onLoan,?_,rfl⟩,rfl⟩
    funext l; simp [z]
  obtain ⟨_,⟨_,_,rfl⟩,_,e⟩ := h z _ ok
  have := congrFun e j
  simp [single,Ne.symm ne] at this

end Arena
end Companies
