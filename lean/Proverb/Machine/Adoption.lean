/-
A live allocation outside all Corp views projects to a reserved slot in
typed memory. Only an external allocation ledger distinguishes this state
from a retired slot. These lemmas check the memory transitions. A caller
must also thread a unique ledger entry, never inferred from invisibility.
-/
import Proverb.Machine.Heap

namespace Proverb.Machine.Adoption
open Charter

structure Receipt where
  base : Nat
  size : Nat
  align : Nat
  origin : Nat
  positive : 0 < size

variable {S : Setting} {V : Values} {w : World S} {d : Receipt} {c : Nat}

def hidden (V : Values) (d : Receipt) : Block V :=
  { Block.fresh 0 d.size d.align with live := false }

def stake (S : Setting) (d : Receipt) (c : Nat) : Holding S.F :=
  Holding.single c ((S.C c).born ⟨d.base, 0⟩ d.size d.align)

private theorem change {m : Mem S.Vs} {i : Nat} {b b' : Block S.Vs}
    (wf : m.wf) (at_i : m.blocks i = some b) (old : b.recs = []) (new : b'.recs = []) :
    (m.set i b').wf ∧ ∀ t, recTotal S (m.set i b') t = recTotal S m t := by
  have lt := lt_next (S := S) wf at_i
  refine ⟨⟨fun j hj => ?_, fun j z hz => ?_⟩, fun t => ?_⟩
  · change m.next ≤ j at hj
    have ne : j ≠ i := by omega
    simp [Mem.set_blocks, ne, wf.1 j hj]
  · rw [Mem.set_blocks] at hz
    split at hz
    · cases hz
      simp [new]
    · exact wf.2 j z hz
  · obtain ⟨e, before, after⟩ := recTotal_split (S := S) wf at_i t
    rw [after, before]
    simp [blockRec, old, new]

def adopt (w : World S) (d : Receipt) (c : Nat) : World S :=
  ⟨w.mem.set d.base (Block.fresh c d.size d.align), join w.own (stake S d c)⟩

theorem adopt_ok (hw : Inv S w) (reserved : w.mem.blocks d.base = some (hidden S.Vs d)) :
    Inv S (adopt w d c) := by
  let b : Block S.Vs := Block.fresh c d.size d.align
  obtain ⟨wf, eq⟩ := change (S := S) (b' := b) hw.1 reserved rfl rfl
  have unseen (t : Nat) : w.mem.view t d.base = none := by
    simp [Mem.view, Mem.live, reserved, hidden]
  refine ⟨wf, fun t => ?_⟩
  have view : (w.mem.set d.base b).view t =
      if c = t then View.put (w.mem.view t) d.base b else w.mem.view t := by
    funext j
    by_cases h : j = d.base
    · subst j
      by_cases e : c = t <;> simp [e, Mem.view, Mem.live, Mem.set_blocks, View.put,
        b, Block.fresh, reserved, hidden]
    · by_cases e : c = t <;> simp [e, Mem.view, Mem.live, Mem.set_blocks, View.put, h]
  change (S.C t).books ((w.mem.set d.base b).view t)
    (join (join w.own (stake S d c) t) (recTotal S (w.mem.set d.base b) t))
  rw [view, eq]
  by_cases e : c = t
  · subst t
    simp only [ite_true, Holding.join_apply, stake, Holding.single_same]
    have h := (S.C c).born_ok _ _ d.base d.size d.align (hw.2 c) (unseen c)
    rw [show join (join (w.own c) ((S.C c).born ⟨d.base, 0⟩ d.size d.align)) (recTotal S w.mem c) =
      join (join (w.own c) (recTotal S w.mem c)) ((S.C c).born ⟨d.base, 0⟩ d.size d.align) by ac_rfl]
    exact h
  · simp only [e, ite_false, Holding.join_apply, stake, Holding.single_ne _ e, unit]
    exact hw.2 t

/-- The extra condition on a releasing Corp. A live block alone is insufficient. -/
def CleanOnReturn (S : Setting) (c i : Nat) (x : S.F.S c) : Prop :=
  ∀ v rest, (S.C c).books v (join rest x) → ∀ b, v i = some b → b.recs = []

theorem heap_clean_on_return {i n al : Nat} (v : View V) (rest : HStake V)
    (h : hbooks v (join rest (hborn ⟨i, 0⟩ n al))) (b : Block V) (e : v i = some b) :
    b.recs = [] := by
  obtain ⟨_, seen, _, _, clean⟩ := (hborn_parts h).2.2
  rw [e] at seen
  cases seen
  exact clean

def Clean (S : Setting) (d : Receipt) (c : Nat) : Prop :=
  CleanOnReturn S c d.base ((S.C c).born ⟨d.base, 0⟩ d.size d.align)

def release (w : World S) (d : Receipt) (rest : Holding S.F) : World S :=
  ⟨w.mem.set d.base (hidden S.Vs d), rest⟩

theorem release_ok {rest : Holding S.F} (hw : Inv S w) (clean : Clean S d c)
    (whole : w.own = join rest (stake S d c)) :
    Inv S (release w d rest) ∧ (release w d rest).mem.blocks d.base = some (hidden S.Vs d) ∧
    ∀ t, recTotal S (release w d rest).mem t = recTotal S w.mem t := by
  have joined := hw.2 c
  simp only [whole, Holding.join_apply, stake, Holding.single_same] at joined
  rw [show join (join (rest c) ((S.C c).born ⟨d.base, 0⟩ d.size d.align)) (recTotal S w.mem c) =
    join (join (rest c) (recTotal S w.mem c)) ((S.C c).born ⟨d.base, 0⟩ d.size d.align) by ac_rfl] at joined
  obtain ⟨b, seen⟩ := (S.C c).born_live _ _ d.base d.size d.align joined
  have empty := clean _ _ joined b seen
  have live : w.mem.live d.base = some b ∧ b.tag = c := by
    unfold Mem.view at seen
    split at seen
    · split at seen <;> cases seen
      exact ⟨by assumption, by assumption⟩
    · cases seen
  obtain ⟨wf, eq⟩ := change (S := S) (b' := hidden S.Vs d) hw.1
    (Mem.live_some live.1).1 empty rfl
  refine ⟨⟨wf, fun t => ?_⟩, by simp [release, Mem.set_blocks], eq⟩
  have view : (release w d rest).mem.view t =
      if c = t then View.drop (w.mem.view t) d.base else w.mem.view t := by
    funext j
    by_cases h : j = d.base
    · subst j
      by_cases e : c = t <;> simp [release, Mem.view, Mem.live, Mem.set_blocks, hidden,
        View.drop, e, (Mem.live_some live.1).1, (Mem.live_some live.1).2, live.2]
    · by_cases e : c = t <;> simp [release, Mem.view, Mem.live, Mem.set_blocks, View.drop, e, h]
  rw [view]
  change (S.C t).books _ (join (rest t) (recTotal S (w.mem.set d.base (hidden S.Vs d)) t))
  rw [eq]
  by_cases e : c = t
  · subst t
    simp only [ite_true]
    exact (S.C c).retire_ok _ _ d.base d.size d.align joined
  · simp only [e, ite_false]
    have h := hw.2 t
    simp only [whole, Holding.join_apply, stake, Holding.single_ne _ e, unit] at h
    exact h

theorem heap_clean (v : View V) (rest : HStake V)
    (h : hbooks v (join rest (hborn ⟨d.base, 0⟩ d.size d.align))) :
    ∃ b, v d.base = some b ∧ b.size = d.size ∧ b.align = d.align ∧ b.recs = [] :=
  (hborn_parts h).2.2

/-- Reserve the next identity for an external allocation. It is invisible to
    all Corp views until adoption. No global authority is minted here. -/
def reserve (w : World S) (d : Receipt) : World S :=
  ⟨w.mem.grow (hidden S.Vs d), w.own⟩

theorem reserve_ok (hw : Inv S w) (id : d.base = w.mem.next) :
    Inv S (reserve w d) ∧ (reserve w d).mem.blocks d.base = some (hidden S.Vs d) := by
  refine ⟨⟨⟨fun i hi => ?_, fun i b h => ?_⟩, fun t => ?_⟩, by simp [reserve, Mem.grow, id]⟩
  · change w.mem.next + 1 ≤ i at hi
    have ne : i ≠ w.mem.next := by omega
    simp [reserve, Mem.grow, ne, hw.1.1 i (by omega)]
  · simp only [reserve, Mem.grow] at h
    split at h
    · cases h
      simp [hidden, Block.fresh]
    · exact hw.1.2 i b h
  · have view : (reserve w d).mem.view t = w.mem.view t := by
      funext j
      by_cases e : j = w.mem.next
      · simp [reserve, Mem.grow, Mem.view, Mem.live, e, hidden, hw.1.1 _ (Nat.le_refl _)]
      · simp [reserve, Mem.grow, Mem.view, Mem.live, e]
    have totals : recTotal S (reserve w d).mem t = recTotal S w.mem t := by
      unfold recTotal
      simp only [reserve, Mem.grow, List.range_succ, big_append, big_cons, big_nil, ite_true]
      rw [show blockRec S (hidden S.Vs d) t = empty from rfl, unit, unit]
      apply big_congr
      intro j hj
      have : j ≠ w.mem.next := Nat.ne_of_lt (List.mem_range.mp hj)
      simp [this]
    rw [view, totals]
    exact hw.2 t

/-- A reachable round trip, for any Corp proving cleanliness. The
    location and external allocator stay fixed while records and holdings
    in all other allocations are preserved. -/
theorem cycle (hw : Inv S w) (id : d.base = w.mem.next) (clean : Clean S d c) :
    let before := reserve w d
    let active := adopt before d c
    let after := release active d w.own
    Inv S active ∧ Inv S after ∧ after = before := by
  obtain ⟨inv, at_i⟩ := reserve_ok hw id
  have active := adopt_ok (c := c) inv at_i
  have released := release_ok (rest := w.own) active clean rfl
  refine ⟨active, released.1, ?_⟩
  simp only [release, adopt, reserve, Mem.set, Mem.grow, id]
  congr 2
  funext j
  by_cases e : j = w.mem.next <;> simp [e]

/-- A direct allocation is either outside the machine or under exactly
    one tag. The ledger records the receipt independently of the bytes. -/
inductive Phase where
  | fresh
  | tagged (corp : Nat)

abbrev Ledger := Nat → Option (Receipt × Phase)

def mark (l : Ledger) (r : Receipt) (p : Phase) : Ledger :=
  fun i => if i = r.base then some (r, p) else l i

inductive Transition (S : Setting) : World S → Ledger → World S → Ledger → Prop where
  | takeIn {w : World S} {l : Ledger} (r : Receipt) (tag : Nat)
      (fresh : l r.base = some (r, .fresh))
      (reserved : w.mem.blocks r.base = some (hidden S.Vs r)) :
      Transition S w l (adopt w r tag) (mark l r (.tagged tag))
  | giveBack {w : World S} {l : Ledger} (r : Receipt) (tag : Nat) (rest : Holding S.F)
      (active : l r.base = some (r, .tagged tag))
      (clean : Clean S r tag) (whole : w.own = join rest (stake S r tag)) :
      Transition S w l (release w r rest) (mark l r .fresh)

theorem Transition.safe {l l' : Ledger} {w' : World S} (hw : Inv S w)
    (step : Transition S w l w' l') :
    Inv S w' ∧ ∀ i, (l' i).map Prod.fst = (l i).map Prod.fst := by
  cases step with
  | takeIn r tag fresh reserved =>
    refine ⟨adopt_ok hw reserved, fun i => ?_⟩
    by_cases e : i = r.base <;> simp [mark, e, fresh]
  | giveBack r tag rest active clean whole =>
    refine ⟨(release_ok hw clean whole).1, fun i => ?_⟩
    by_cases e : i = r.base <;> simp [mark, e, active]

/-- Matching the base alone cannot recover a shorter prefix, a different
    allocator's receipt or a second fresh token. -/
theorem exact_ticket {l : Ledger} {r : Receipt} {phase : Phase}
    (base : r.base = d.base)
    (ticket : mark l d (.tagged c) r.base = some (r, phase)) :
    r = d ∧ phase = .tagged c := by
  simp only [mark, base, ite_true, Option.some.injEq, Prod.mk.injEq] at ticket
  exact ⟨ticket.1.symm, ticket.2.symm⟩

theorem ledger_cycle (hw : Inv S w) (id : d.base = w.mem.next) (clean : Clean S d c)
    (l : Ledger) (fresh : l d.base = some (d, .fresh)) :
    let before := reserve w d
    let active := adopt before d c
    let registered := mark l d (.tagged c)
    Transition S before l active registered ∧ Transition S active registered before l := by
  obtain ⟨_, at_i⟩ := reserve_ok hw id
  refine ⟨.takeIn d c fresh at_i, ?_⟩
  have back := Transition.giveBack (w := adopt (reserve w d) d c)
    (l := mark l d (.tagged c)) d c w.own (by simp [mark]) clean rfl
  have restore : mark (mark l d (.tagged c)) d .fresh = l := by
    funext i
    by_cases e : i = d.base <;> simp [mark, e, fresh]
  rw [(cycle hw id clean).2.2, restore] at back
  exact back

end Proverb.Machine.Adoption
