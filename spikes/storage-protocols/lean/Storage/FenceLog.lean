/-
seq_cst fences as a local proof rule.

Stakes never move along the seq_cst fence order: they move only along
happens-before, as in `Graph`. What a seq_cst fence gives a proof is
knowledge about which store a later load can return. This file states
that knowledge once, generically, so a Corp's proof uses it as a rule
instead of arguing about the fence order itself.

The memory-model facts (`SCFences`) are C++20's and RC11's:
* the seq_cst fences are totally ordered (`total`);
* the fence rule (`rule`): if store `W` precedes fence `F1` in program
  order, `F1` precedes `F2` in the fence order, and `F2` precedes load `R`
  of the same cell in program order, then `R` reads `W` or a store after
  `W` in modification order.

The log of a fence is every store that precedes, in program order, a
fence at or before it in the fence order. The read rule says a load after
a fence returns, for each store in the log, that store or a later one.

`dekker` is the one cross-thread step a fence-based protocol needs. Two
threads each store, fence, then load the other's cell: at least one of
the loads sees the other thread's store. It follows from totality and the
fence rule alone. Everything else in a protocol's proof is about one
thread's own events, or about the stores of a cell that one thread alone
writes (`single_writer`, `cert_hb`).
-/
import Storage.Graph

namespace Storage.FenceLog
open Storage.Graph

section
variable (X : Exec) (rf : Nat → Option Nat) (mo : Nat → Nat → Prop)

/-- Load `r` sees store `w`: it reads `w` or a store after `w` in modification order. -/
def sees (r w : Nat) : Prop := ∃ w', rf r = some w' ∧ (w' = w ∨ mo w w')

/-- `w` is an atomic store and `r` an atomic load of the same cell. -/
def storeLoad (w r : Nat) : Prop :=
  ∃ x y, X.acc w = some x ∧ x.write = true ∧ x.atomic = true ∧
    X.acc r = some y ∧ y.write = false ∧ y.atomic = true ∧ x.blk = y.blk ∧ x.off = y.off

/-- The seq_cst fence facts of C++20 and RC11. -/
structure SCFences (sc : Nat → Nat → Prop) (isF : Nat → Prop) : Prop where
  total : ∀ f g, f < X.N → g < X.N → isF f → isF g → f ≠ g → sc f g ∨ sc g f
  rule : ∀ w f g r, w < X.N → f < X.N → g < X.N → r < X.N → storeLoad X w r →
    isF f → isF g → X.po w f → sc f g → X.po g r → sees rf mo r w

/-- The log of fence `g`: the stores before (in program order) some fence
    at or before `g` in the fence order. -/
def inLog (sc : Nat → Nat → Prop) (isF : Nat → Prop) (g w : Nat) : Prop :=
  ∃ f, f < X.N ∧ isF f ∧ X.po w f ∧ (f = g ∨ sc f g)
end

variable {X : Exec} {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {isF : Nat → Prop}

/-- The read rule: a load after a fence sees every store in the fence's
    log. (A store before the same fence is seen by program order and
    coherence, which the memory model gives separately; the log rule is
    stated for the fences strictly before.) -/
theorem read_rule (H : SCFences X rf mo sc isF) {g w r f : Nat}
    (wN : w < X.N) (gN : g < X.N) (rN : r < X.N) (hf : f < X.N) (fF : isF f) (gF : isF g)
    (hwf : X.po w f) (hfg : sc f g) (hgr : X.po g r) (hwr : storeLoad X w r) :
    sees rf mo r w :=
  H.rule w f g r wN hf gN rN hwr fF gF hwf hfg hgr

/-- Two threads each store, fence, and load the other's cell: one of the
    two loads sees the other thread's store. The only cross-thread fact
    a hazard-pointer proof needs. -/
theorem dekker (H : SCFences X rf mo sc isF) {wa fa ra wb fb rb : Nat}
    (waN : wa < X.N) (faN : fa < X.N) (raN : ra < X.N)
    (wbN : wb < X.N) (fbN : fb < X.N) (rbN : rb < X.N)
    (faF : isF fa) (fbF : isF fb) (hne : fa ≠ fb)
    (pa1 : X.po wa fa) (pa2 : X.po fa ra) (pb1 : X.po wb fb) (pb2 : X.po fb rb)
    (ca : storeLoad X wa rb) (cb : storeLoad X wb ra) :
    sees rf mo rb wa ∨ sees rf mo ra wb := by
  rcases H.total fa fb faN fbN faF fbF hne with h | h
  · exact Or.inl (H.rule wa fa fb rb waN faN fbN rbN ca faF fbF pa1 h pb2)
  · exact Or.inr (H.rule wb fb fa ra wbN fbN faN raN cb fbF faF pb1 h pa2)

/-- A cell one thread alone writes: if a load sees that thread's store
    `w` but reads a different store `w'` of the same thread, then `w'`
    comes after `w` in program order (modification order agrees with
    program order for one thread's stores of a cell, `hord`). -/
theorem single_writer (mo_asym : ∀ a b, mo a b → ¬ mo b a)
    {r w w' : Nat} (hs : sees rf mo r w) (hrf : rf r = some w') (hne : w' ≠ w)
    (hord : X.ix w' < X.ix w → mo w' w) (hix : X.ix w' ≠ X.ix w) : X.ix w < X.ix w' := by
  obtain ⟨v, hv, hvw⟩ := hs
  rw [hrf] at hv; cases hv
  rcases hvw with h | hmo
  · exact absurd h hne
  rcases Nat.lt_or_ge (X.ix w') (X.ix w) with h | h
  · exact absurd hmo (mo_asym _ _ (hord h))
  · omega

/-- Cumulativity: whatever precedes, in program order, the store a load
    reads from happens before the load (release/acquire). -/
theorem cert_hb (sw : ∀ e w, e < X.N → rf e = some w → X.sw w e)
    {r w e : Nat} (rN : r < X.N) (wN : w < X.N) (hrf : rf r = some w)
    (he : e = w ∨ (e < X.N ∧ X.po e w)) : X.hb e r := by
  have s : X.hb w r := Relation.TransGen.single ⟨wN, rN, Or.inr (sw r w rN hrf)⟩
  rcases he with h | ⟨eN, h⟩
  · rw [h]; exact s
  · exact tg_head ⟨eN, wN, Or.inl h⟩ s

end Storage.FenceLog
