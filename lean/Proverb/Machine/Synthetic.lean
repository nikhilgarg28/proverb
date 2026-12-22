/-
A zero-byte allocation has a fresh logical identity even if the allocator
never runs. It cannot be confused with a direct receipt. Forgetting it
requires an empty record table, including at zero-width cell locations.
-/
import Proverb.Machine.Adoption

namespace Proverb.Machine.Adoption.Synthetic
open Charter

structure Ticket where
  base : Nat
  align : Nat
  origin : Nat
  aligned : 0 < align

variable {S : Setting} {w : World S} {c : Nat} {d : Ticket}

def stake (S : Setting) (d : Ticket) (c : Nat) : Holding S.F :=
  Holding.single c ((S.C c).born ⟨d.base, 0⟩ 0 d.align)

def create (w : World S) (d : Ticket) (c : Nat) : World S :=
  ⟨w.mem.grow (Block.fresh c 0 d.align), join w.own (stake S d c)⟩

theorem create_ok (hw : Inv S w) (id : d.base = w.mem.next) :
    Inv S (create w d c) ∧ w.mem.blocks d.base = none ∧
    (create w d c).mem.live d.base = some (Block.fresh c 0 d.align) ∧
    (create w d c).mem.next = d.base + 1 := by
  have born := birth_step hw (Step.birth w.mem c 0 d.align d.aligned)
  refine ⟨by simpa [create, stake, id, birthOwn] using born, hw.1.1 _ (Nat.le_of_eq id.symm), ?_, ?_⟩
  · simp [create, Mem.grow, Mem.live, id, Block.fresh]
  · simp [create, Mem.grow, id]

/-- The observed block must be clean for every frame, even if its byte
    array is empty. The Heap provides this through hborn_parts. -/
def Clean (S : Setting) (d : Ticket) (c : Nat) : Prop :=
  ∀ v rest, (S.C c).books v (join rest ((S.C c).born ⟨d.base, 0⟩ 0 d.align)) →
    ∃ b, v d.base = some b ∧ b.size = 0 ∧ b.align = d.align ∧ b.recs = []

theorem heap_clean {V : Values} (v : View V) (rest : HStake V)
    (h : hbooks v (join rest (hborn ⟨d.base, 0⟩ 0 d.align))) :
    ∃ b, v d.base = some b ∧ b.size = 0 ∧ b.align = d.align ∧ b.recs = [] :=
  (hborn_parts h).2.2

theorem forget_ok {rest : Holding S.F} (hw : Inv S w) (clean : Clean S d c)
    (whole : w.own = join rest (stake S d c)) :
    ∃ m, Step w.mem (.retire c d.base) .unit m ∧ Inv S ⟨m, rest⟩ ∧
      m.live d.base = none ∧ m.next = w.mem.next ∧
      ∀ t, recTotal S m t = recTotal S w.mem t := by
  have joined := hw.2 c
  simp only [whole, Holding.join_apply, stake, Holding.single_same] at joined
  rw [show join (join (rest c) ((S.C c).born ⟨d.base, 0⟩ 0 d.align)) (recTotal S w.mem c) =
    join (join (rest c) (recTotal S w.mem c)) ((S.C c).born ⟨d.base, 0⟩ 0 d.align) by ac_rfl] at joined
  obtain ⟨b, seen, _, _, empty⟩ := clean _ _ joined
  have live : w.mem.live d.base = some b ∧ b.tag = c := by
    unfold Mem.view at seen
    split at seen
    · split at seen
      · cases seen
        exact ⟨by assumption, by assumption⟩
      · cases seen
    · cases seen
  have step := Step.retire w.mem c d.base b live.1 live.2
  have back := (retire_step (c := c) (i := d.base) (n := 0) (al := d.align) (o := rest) hw
    (by rw [whole]; unfold stake; ac_rfl)).2 _ _ step
  refine ⟨_, step, back, by simp [Mem.live, Mem.set_blocks], rfl, fun t => ?_⟩
  obtain ⟨_, before, after⟩ := recTotal_split (S := S) hw.1 (Mem.live_some live.1).1 t
  rw [after, before]
  simp [blockRec, empty]

theorem cannot_repeat {V : Values} {m : Mem V} (dead : m.live d.base = none) :
    Faults m (.retire c d.base) := by
  rintro ⟨_, _, step⟩
  cases step with
  | retire _ _ _ live _ => simp [dead] at live

/-- The empty allocation round trip returns the original holdings and
    consumes exactly one identity. Nothing can retire that identity again. -/
theorem cycle (hw : Inv S w) (id : d.base = w.mem.next) (clean : Clean S d c) :
    let active := create w d c
    Inv S active ∧ ∃ m, Step active.mem (.retire c d.base) .unit m ∧
      Inv S ⟨m, w.own⟩ ∧ m.next = d.base + 1 ∧ Faults m (.retire c d.base) ∧
      ∀ t, recTotal S m t = recTotal S active.mem t := by
  obtain ⟨valid, _, _, next⟩ := create_ok (c := c) hw id
  obtain ⟨m, step, back, dead, same, totals⟩ := forget_ok (rest := w.own) valid clean rfl
  exact ⟨valid, m, step, back, same.trans next, cannot_repeat dead, totals⟩

theorem no_direct (r : Receipt) : r.size ≠ 0 := Nat.ne_of_gt r.positive

end Proverb.Machine.Adoption.Synthetic
