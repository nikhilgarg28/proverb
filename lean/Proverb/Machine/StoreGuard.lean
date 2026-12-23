import Proverb.Machine.Mem

/- Foundation indexes records by location. The machine keeps a list in
each block. A single-cell store can check and update the records using
only lookup, provided the block has at most one record per location. -/
namespace Proverb.Machine

variable {Vs : Values} {b : Block Vs} {a : Loc} {t : Vs.Ty}

/-- In the destination block a store hits its own cell even at size zero.
A positive-width write also hits records whose byte ranges intersect it,
counting a zero-sized old record as one byte for this test. -/
def storeHits (a : Loc) (size : Nat) (r : Rec Vs) : Prop :=
  (r.off = a.addr.off ∧ r.cell = a.cell) ∨
    (0 < size ∧ r.off < a.addr.off + size ∧ a.addr.off < r.off + max (Vs.size r.ty) 1)

theorem storeHits_iff (r : Rec Vs) (size : Nat) :
    storeHits a size r ↔ Block.hit a size 1 r = true := by
  simp [storeHits, Block.hit, Block.atRun, Block.over, List.range_succ, or_comm]

/-- The arithmetic guard is exactly the one already used for raw bytes. -/
theorem typed_fits_iff :
    fits b t a.addr.off ↔ b.toBlock.fits a.addr.off (Vs.size t) (Vs.align t) := Iff.rfl

/-- Foundation expresses divisibility using a negated universal, so the
caller can provide a factor without evaluating a symbolic remainder. -/
def multiple (n a : Nat) : Prop := ¬ ∀ k, n ≠ k * a

theorem multiple_iff {n a : Nat} : multiple n a ↔ a ∣ n := by
  change (¬ ∀ k, n ≠ k * a) ↔ ∃ k, n = a * k
  simp [Nat.mul_comm a]

theorem fits_by_multiples {off : Nat} :
    fits b t off ↔ off + Vs.size t ≤ b.size ∧
      multiple off (Vs.align t) ∧ multiple b.align (Vs.align t) := by
  rw [fits, multiple_iff, multiple_iff, Nat.dvd_iff_mod_eq_zero (n := off)]

/-- Heap can use the power-of-two facts it gets from the allocator and
the element layout. Other Corps can supply a factor directly. -/
def blockAligned (actual required : Nat) : Prop :=
  ((¬ ∀ i : Nat, actual ≠ 2 ^ i) ∧ (¬ ∀ j : Nat, required ≠ 2 ^ j) ∧ required ≤ actual) ∨
  multiple actual required

theorem blockAligned_iff {actual required : Nat} :
    blockAligned actual required ↔ required ∣ actual := by
  rw [blockAligned, multiple_iff]
  refine ⟨?_, Or.inr⟩
  rintro (⟨ha, hr, le⟩ | h)
  · simp only [Classical.not_forall, ne_eq] at ha hr
    obtain ⟨a, ha⟩ := ha
    obtain ⟨r, hr⟩ := hr
    rw [Classical.byContradiction ha, Classical.byContradiction hr] at le ⊢
    exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)
  · exact h

theorem fits_by_alignment {off : Nat} :
    fits b t off ↔ off + Vs.size t ≤ b.size ∧
      multiple off (Vs.align t) ∧ blockAligned b.align (Vs.align t) := by
  rw [fits_by_multiples, blockAligned_iff, multiple_iff (n := b.align)]

def storeGuard (b : Block Vs) (t : Vs.Ty) (a : Loc) : Prop :=
  b.toBlock.fits a.addr.off (Vs.size t) (Vs.align t) ∧
    ∀ off cell r, b.find off cell = some r → storeHits a (Vs.size t) r → Vs.copyable r.g

theorem storeGuard_iff (nd : (b.recs.map Rec.key).Nodup) :
    storeGuard b t a ↔ fits b t a.addr.off ∧ b.clearable a (Vs.size t) 1 := by
  refine and_congr typed_fits_iff.symm ⟨?_, ?_⟩
  · intro h r hr hit
    exact h r.off r.cell r (find_of_mem nd hr (by simp [Block.isAt]))
      ((storeHits_iff _ _).mpr hit)
  · intro h off cell r found hit
    exact h r (List.mem_of_find?_eq_some found) ((storeHits_iff _ _).mp hit)

/-- The old records surviving the write are precisely the lookups that
miss its footprint. This includes other zero-sized cells at the same address. -/
theorem kept_find_iff (nd : (b.recs.map Rec.key).Nodup) (size off cell : Nat) (r : Rec Vs) :
    (b.kept a size 1).find? (Block.isAt off cell) = some r ↔
      b.find off cell = some r ∧ ¬ storeHits a size r := by
  constructor
  · intro found
    obtain ⟨hr, miss⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some found)
    refine ⟨find_of_mem nd hr (List.find?_some found), ?_⟩
    simpa [storeHits_iff] using miss
  · rintro ⟨found, miss⟩
    apply find_of_mem (nodup_filter_keys _ nd) _ (List.find?_some found)
    exact List.mem_filter.mpr ⟨List.mem_of_find?_eq_some found, by simpa [storeHits_iff] using miss⟩

/-- For a live block and a well-typed value, the lookup guard is necessary
and sufficient for a single store to have a machine step. -/
theorem storeGuard_step_iff {m : Mem Vs} {v : Vs.V} (wf : m.wf)
    (live : m.live a.addr.blk = some b) (typed : Vs.hasTy v t) :
    storeGuard b t a ↔ ∃ m', Step m (.store t a v) .unit m' := by
  rw [storeGuard_iff (wf.2 _ _ (Mem.live_some live).1).1]
  constructor
  · rintro ⟨fit, clear⟩
    exact ⟨_, Step.store m t a v b typed live fit clear⟩
  · rintro ⟨_, step⟩
    cases step with
    | store _ _ _ other _ h fit clear =>
      have : other = b := Option.some.inj (h.symm.trans live)
      subst other
      exact ⟨fit, clear⟩

/-- No distinct location can keep a record touched by the write. -/
theorem store_find_other {m m' : Mem Vs} {v : Vs.V} (wf : m.wf)
    (live : m.live a.addr.blk = some b) (step : Step m (.store t a v) .unit m')
    (off cell : Nat) (other : (off, cell) ≠ (a.addr.off, a.cell)) (r : Rec Vs) :
    ((m'.blocks a.addr.blk).bind fun b' => b'.find off cell) = some r ↔
      b.find off cell = some r ∧ ¬ storeHits a (Vs.size t) r := by
  cases step with
  | store _ _ _ old _ h _ _ =>
    have : old = b := Option.some.inj (h.symm.trans live)
    subst old
    have miss : Block.isAt off cell (⟨a.addr.off, a.cell, t, Vs.ghost v⟩ : Rec Vs) = false := by
      simp [Block.isAt]
      exact fun e f => other (Prod.ext e.symm f.symm)
    simpa [Mem.set_blocks, Block.find, List.find?_cons, miss] using
      kept_find_iff (a := a) (wf.2 _ _ (Mem.live_some live).1).1 (Vs.size t) off cell r

/-- A store cannot discard a noncopyable record, even when it starts at
another offset or has a different cell identity. -/
theorem store_faults_on_linear_hit {m : Mem Vs} {r : Rec Vs} {off cell : Nat}
    (live : m.live a.addr.blk = some b) (found : b.find off cell = some r)
    (hit : storeHits a (Vs.size t) r) (linear : ¬ Vs.copyable r.g) (v : Vs.V) :
    Faults m (.store t a v) := by
  rintro ⟨_, _, step⟩
  cases step with
  | store _ _ _ old _ h _ clear =>
    have : old = b := Option.some.inj (h.symm.trans live)
    subst old
    exact linear (clear r (List.mem_of_find?_eq_some found) ((storeHits_iff _ _).mp hit))

theorem zero_store_hits_iff (r : Rec Vs) :
    storeHits a 0 r ↔ r.off = a.addr.off ∧ r.cell = a.cell := by
  simp [storeHits]

end Proverb.Machine
