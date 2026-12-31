/-
Trial: a right that is given up for good, so that its cell can be read forever.

`FrozenRight<i, T>` of RFC 0217. It is made from a whole right, may be copied, and never turns back. A load may bring
one back from what lies at a word, because having it twice says no more than having it once.
-/
import Proverb.Machine.CellRights

namespace Proverb.Machine.CellFrozen
open Race

/-- What one side has of one cell. `S` is what the content can be. -/
inductive Right (S : Type) where
  | none
  | plain (f : PFrac) (s : S)
  | claim (f : PFrac)
  | frozen (s : S)
  | bad

open Classical in
noncomputable def Right.join {S : Type} : Right S → Right S → Right S
  | .none, x | x, .none => x
  | .plain f s, .plain g s' => if s = s' then .plain (f + g) s else .bad
  | .claim f, .claim g => .claim (f + g)
  | .frozen s, .frozen s' => if s = s' then .frozen s else .bad
  | _, _ => .bad

def Right.valid {S : Type} : Right S → Prop
  | .none | .frozen _ => True
  | .plain f _ | .claim f => f.q ≤ 1
  | .bad => False

variable {S : Type}

def allows : Right S → Access → Prop
  | .plain _ _, .read | .frozen _, .read | .claim _, .atomic => True
  | .plain f _, .write => f = .one
  | _, _ => False

/-- Whatever two threads have of one cell at once, their accesses don't clash. -/
theorem apart {x y : Right S} (h : (x.join y).valid) {a a' : Access} (hx : allows x a) (hy : allows y a') :
    ¬ a.clash a' := by
  intro cl
  cases x <;> cases y <;> cases a <;> cases a' <;> simp only [allows, Access.clash] at hx hy cl <;>
    simp only [Right.join] at h <;>
    first
    | exact h
    | (split at h
       · first
         | (subst hx; exact CellRights.one_alone _ h)
         | (subst hy; rw [PFrac.add_comm] at h; exact CellRights.one_alone _ h)
       · exact h)

/-- Freezing: whatever others have beside the whole right, they may have beside the frozen one. -/
theorem freeze {s : S} {z : Right S} (h : ((Right.plain .one s).join z).valid) : ((Right.frozen s).join z).valid := by
  cases z <;> simp only [Right.join] at h ⊢
  · trivial
  · split at h
    · exact (CellRights.one_alone _ h).elim
    · exact h
  all_goals exact h.elim

/-- Two frozen rights agree on the content. -/
theorem agree {s s' : S} (h : ((Right.frozen s).join (.frozen s')).valid) : s = s' := by
  simp only [Right.join] at h; split at h
  · assumption
  · exact h.elim

/-- It may be copied, also out of what lies at a word. -/
theorem copy (s : S) : (Right.frozen s).join (.frozen s) = .frozen s := by simp [Right.join]

/-- There is no way back: beside a copy, neither the whole right nor a claim would be allowed. -/
theorem no_way_back (s s' : S) (f : PFrac) :
    ((Right.frozen s).join (.frozen s)).valid ∧ ¬ ((Right.plain f s').join (.frozen s)).valid ∧
      ¬ ((Right.claim f).join (.frozen s)).valid := by
  refine ⟨by simp [Right.join, Right.valid], ?_, ?_⟩ <;> exact id

/-! ### The way back from a claim -/

/-- By value: the whole claim becomes the whole right, whatever the others have. -/
theorem claim_back {s : S} {z : Right S} (h : ((Right.claim .one).join z).valid) :
    ((Right.plain .one s).join z).valid := by
  cases z <;> simp only [Right.join] at h ⊢
  · exact h
  · exact h.elim
  · exact (CellRights.one_alone _ h).elim
  all_goals exact h

/-- From a loan the claim would still be there, and the two together are never allowed. -/
theorem claim_kept (s : S) : ¬ ((Right.claim .one).join (.plain .one s)).valid := id

end Proverb.Machine.CellFrozen
