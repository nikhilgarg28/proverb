/- External allocation and free at the boundary of the adoption ledger.
   The machine keeps retired block identities even after C reuses an address. -/
import Proverb.Machine.Adoption

namespace Proverb.Machine.Adoption

variable {S : Setting} {w w' : World S} {l l' : Ledger} {d : Receipt}

/-- Every outstanding direct receipt names an allocated identity. Only
    an untagged receipt can be handed to an external deallocator. -/
def Tracks (w : World S) (l : Ledger) : Prop :=
  ∀ i r p, l i = some (r, p) → r.base = i ∧ i < w.mem.next ∧
    (p = .fresh → w.mem.blocks i = some (hidden S.Vs r))

theorem Transition.tracks (step : Transition S w l w' l') (h : Tracks w l) :
    Tracks w' l' := by
  intro i r p entry
  cases step with
  | takeIn a tag fresh reserved =>
    by_cases e : i = a.base
    · subst i
      simp [mark] at entry
      obtain ⟨rfl, rfl⟩ := entry
      exact ⟨rfl, (h _ _ _ fresh).2.1, by simp⟩
    · have old := h i r p (by simpa [mark, e] using entry)
      exact ⟨old.1, old.2.1, fun f => by simp [adopt, Mem.set_blocks, e, old.2.2 f]⟩
  | giveBack a tag rest active clean whole =>
    by_cases e : i = a.base
    · subst i
      simp [mark] at entry
      obtain ⟨rfl, rfl⟩ := entry
      exact ⟨rfl, (h _ _ _ active).2.1, by simp [release, Mem.set_blocks]⟩
    · have old := h i r p (by simpa [mark, e] using entry)
      exact ⟨old.1, old.2.1, fun f => by simp [release, Mem.set_blocks, e, old.2.2 f]⟩

theorem allocate (hw : Inv S w) (h : Tracks w l) (id : d.base = w.mem.next) :
    l d.base = none ∧ Inv S (reserve w d) ∧ Tracks (reserve w d) (mark l d .fresh) := by
  obtain ⟨safe, reserved⟩ := reserve_ok hw id
  refine ⟨?_, safe, ?_⟩
  · cases eq : l d.base with
    | none => rfl
    | some pair =>
      obtain ⟨r,p⟩ := pair
      have := (h _ _ _ eq).2.1
      omega
  · intro i r p entry
    by_cases e : i = d.base
    · subst i
      simp [mark] at entry
      obtain ⟨rfl, rfl⟩ := entry
      exact ⟨rfl, by simp [reserve, Mem.grow, id], fun _ => reserved⟩
    · have old := h i r p (by simpa [mark, e] using entry)
      have ne : i ≠ w.mem.next := by omega
      exact ⟨old.1, Nat.lt_succ_of_lt old.2.1, fun f => by
        simp [reserve, Mem.grow, ne, old.2.2 f]⟩

def CanFree (l : Ledger) (issuer : Nat) (ptr : Addr) (r : Receipt) : Prop :=
  ptr = ⟨r.base, 0⟩ ∧ issuer = r.origin ∧ l r.base = some (r, .fresh)

def consume (l : Ledger) (r : Receipt) : Ledger :=
  fun i => if i = r.base then none else l i

theorem free {issuer : Nat} {ptr : Addr} (h : Tracks w l) (ok : CanFree l issuer ptr d) :
    w.mem.blocks d.base = some (hidden S.Vs d) ∧ Tracks w (consume l d) ∧
    (∀ i, i ≠ d.base → consume l d i = l i) ∧
    (∀ a p r, r.base = d.base → ¬ CanFree (consume l d) a p r) := by
  refine ⟨(h _ _ _ ok.2.2).2.2 rfl, ?_, fun i e => by simp [consume, e], ?_⟩
  · intro i r p entry
    by_cases e : i = d.base
    · simp [consume, e] at entry
    exact h i r p (by simpa [consume, e] using entry)
  · intro a p r e again
    have := again.2.2
    simp [consume, e] at this

theorem tagged_no_free (c : Nat) (issuer : Nat) (p : Addr) (r : Receipt)
    (same : r.base = d.base) : ¬ CanFree (mark l d (.tagged c)) issuer p r := by
  intro ok
  have := ok.2.2
  simp [mark, same] at this

/-- Successful direct allocation, adoption, release and free restore the
    original ledger. The retired identity stays below the high-water mark. -/
theorem direct_cycle {c : Nat} (hw : Inv S w) (h : Tracks w l)
    (id : d.base = w.mem.next) (clean : Clean S d c) :
    let before := reserve w d
    let fresh := mark l d .fresh
    let active := mark fresh d (.tagged c)
    Transition S before fresh (adopt before d c) active ∧
    Transition S (adopt before d c) active before fresh ∧
    CanFree fresh d.origin ⟨d.base, 0⟩ d ∧ consume fresh d = l ∧
    Inv S before ∧ Tracks before l ∧ d.base < before.mem.next := by
  obtain ⟨unused, safe, tracked⟩ := allocate hw h id
  have registered : mark l d .fresh d.base = some (d, .fresh) := by simp [mark]
  obtain ⟨admission, back⟩ := ledger_cycle hw id clean _ registered
  have ok : CanFree (mark l d .fresh) d.origin ⟨d.base, 0⟩ d := ⟨rfl, rfl, registered⟩
  have restore : consume (mark l d .fresh) d = l := by
    funext i
    by_cases e : i = d.base <;> simp [consume, mark, e, unused]
  have after := (free (back.tracks (admission.tracks tracked)) ok).2.1
  rw [restore] at after
  exact ⟨admission, back, ok, restore, safe, after, (tracked _ _ _ registered).2.1⟩

end Proverb.Machine.Adoption
