/-
A lock whose books hold OTHER Corps' Stakes: while unlocked, its vault
holds whatever its invariant says (here: Heap cells), and acquiring hands
them to the winner; releasing puts them back. The invariant is any
predicate on the vault, so it may mention Stakes of any Corp, the lock's
own included. No step-indexing is involved (see Corp.lean's header).

The Family has two Corps: tag 0 is the Heap (Heap.lean), tag 1 is the lock
over block `i`. Both are library code; everything is proved.
-/
import Storage.HeapOps

namespace Storage
open Charter

/-- Guard count: at most one holder may have the guard. -/
structure Guards where
  n : Nat

instance : Charter Guards where
  join a b := ⟨a.n + b.n⟩
  valid a := a.n ≤ 1
  empty := ⟨0⟩
  comm a b := by simp [Nat.add_comm]
  assoc a b c := by simp [Nat.add_assoc]
  unit a := rfl
  valid_part a b h := by simp at h; omega
  valid_empty := by decide

@[reducible] def LS : Nat → Type
  | 0 => HeapStake
  | 1 => Guards
  | _ + 2 => Unit

instance unitCharter : Charter Unit where
  join _ _ := ()
  valid _ := True
  empty := ()
  comm _ _ := rfl
  assoc _ _ _ := rfl
  unit _ := rfl
  valid_part _ _ _ := trivial
  valid_empty := trivial

@[reducible] def LCh : (t : Nat) → Charter (LS t)
  | 0 => (inferInstance : Charter HeapStake)
  | 1 => (inferInstance : Charter Guards)
  | _ + 2 => unitCharter

instance (t : Nat) : Charter (LS t) := LCh t

abbrev LFam : Family := { S := LS, ch := LCh }

section
variable (i : Nat) (inv : Holding LFam → Prop)

/-- The lock's books. One live block (`i`, one byte). Unlocked: nobody
    holds the guard and the vault satisfies `inv`. Locked: exactly one
    guard is out and the vault is empty. -/
def lockBal (v : Nat → Option Block) (x : Guards) (vault : Holding LFam) : Prop :=
  ∃ b, v i = some b ∧ (∀ j, j ≠ i → v j = none) ∧ b.size = 1 ∧ b.kind = .normal ∧
    ((b.bytes 0 = .data 0 ∧ x.n = 0 ∧ inv vault) ∨
     (b.bytes 0 = .data 1 ∧ x.n = 1 ∧ vault = (empty : Holding LFam)))

def LC : (t : Nat) → Corp LFam t
  | 0 => ⟨fun v x _ => heapBal v x⟩
  | 1 => ⟨lockBal i inv⟩
  | _ + 2 => ⟨fun _ _ _ => True⟩

/-- Heap triples are Corp triples in this family. -/
theorem heap_in_LFam (x : HeapStake) (op : Op) (post : Reply → Prop) (nx : Reply → HeapStake)
    (T : HTriple 0 x op post nx) : Triple (LC i inv) 0 x op post nx :=
  heap_triple (LC i inv) 0 rfl (fun _ _ => rfl) (fun _ _ _ => Iff.rfl) x op post nx T

def won : Reply → Bool
  | .cas _ ok => ok
  | _ => false

/-- Acquire: CAS 0 → 1. The winner takes the guard AND everything in the
    vault, and learns `inv` of it. -/
def acqNx (x : Holding LFam) (r : Reply) (vc : Holding LFam) : Holding LFam :=
  if won r then (join x vc).set 1 (⟨(x 1 : Guards).n + (vc 1 : Guards).n + 1⟩ : Guards) else x

def acqNv (r : Reply) (vc : Holding LFam) : Holding LFam :=
  if won r then empty else vc

theorem lock_view {m : Mem} {x : Guards} {vc : Holding LFam}
    (h : lockBal i inv (view m 1) x vc) :
    ∃ b, m.live i = some b ∧ b.tag = 1 ∧ b.size = 1 ∧ b.kind = .normal ∧ view m 1 i = some b ∧
      (∀ j, j ≠ i → view m 1 j = none) ∧
      ((b.bytes 0 = .data 0 ∧ x.n = 0 ∧ inv vc) ∨ (b.bytes 0 = .data 1 ∧ x.n = 1 ∧ vc = empty)) := by
  obtain ⟨b, hv, hothers, hs, hk, hst⟩ := h
  obtain ⟨hl, ht⟩ := view_some hv
  exact ⟨b, hl, ht, hs, hk, hv, hothers, hst⟩

theorem lockBal_after {m : Mem} {b : Block} (hl : m.live i = some b) (ht : b.tag = 1)
    (hs : b.size = 1) (hk : b.kind = .normal) (hothers : ∀ j, j ≠ i → view m 1 j = none)
    (byte : AByte) {x : Guards} {vc : Holding LFam}
    (hst : (byte = .data 0 ∧ x.n = 0 ∧ inv vc) ∨ (byte = .data 1 ∧ x.n = 1 ∧ vc = empty)) :
    lockBal i inv (view (m.set i (b.write 0 [byte])) 1) x vc := by
  have hw : (b.write 0 [byte]).live = true := (Mem.live_some hl).2
  refine ⟨b.write 0 [byte], ?_, fun j hj => ?_, by simp [Block.write, hs], by simp [Block.write, hk], ?_⟩
  · rw [view_set_same hw]; simp [Block.write, ht]
  · rw [view_set_ne hj]; exact hothers j hj
  · simpa [Block.write] using hst

theorem gn (a b : LFam.S 1) : ((join a b : LFam.S 1) : Guards).n = (a : Guards).n + (b : Guards).n := rfl
theorem ge1 : ((empty : LFam.S 1) : Guards).n = 0 := rfl

theorem acqNx_won {x vc : Holding LFam} {r : Reply} (h : won r = true) :
    acqNx x r vc = (join x vc).set 1 (⟨(x 1 : Guards).n + (vc 1 : Guards).n + 1⟩ : Guards) := by
  simp [acqNx, h]
theorem acqNv_won {vc : Holding LFam} {r : Reply} (h : won r = true) : acqNv r vc = empty := by
  simp [acqNv, h]
theorem acqNx_lost {x vc : Holding LFam} {r : Reply} (h : won r = false) : acqNx x r vc = x := by
  simp [acqNx, h]
theorem acqNv_lost {vc : Holding LFam} {r : Reply} (h : won r = false) : acqNv r vc = vc := by
  simp [acqNv, h]

theorem acquire_ok (x : Holding LFam) :
    VTriple (LC i inv) 1 x (.cas ⟨i, 0⟩ [.data 0] [.data 1])
      (fun r vc => won r = true → inv vc) (acqNx x) acqNv := by
  intro m rest vc hm hbal
  obtain ⟨b, hl, ht, hs, hk, _, hothers, hst⟩ := lock_view i inv hbal
  rw [gn, gn] at hst
  have byte_data : ∃ v, b.bytes 0 = .data v := by
    rcases hst with ⟨h, _⟩ | ⟨h, _⟩ <;> exact ⟨_, h⟩
  obtain ⟨v, hv⟩ := byte_data
  refine ⟨?_, fun r m' s => ?_⟩
  · simp only [Faults, not_or]
    refine ⟨fun h => h ⟨b, hl, hk, by simp [hs]⟩, ?_⟩
    rintro ⟨b', hl', hu⟩
    rw [Mem.live_det hl' hl] at hu
    simp [Block.read, hv] at hu
  · cases s with
    | casOk _ _ _ b' hb' heq =>
      have hb'' := Mem.live_det hb' hl
      subst hb''
      have hw : won (.cas (b'.read 0 1) true) = true := rfl
      simp only [List.length] at hw ⊢
      rw [acqNx_won hw, acqNv_won hw]
      -- the flag was 0: unlocked
      have h0 : b'.bytes 0 = .data 0 := by
        simp [Block.read, physEq, hv] at heq; rw [hv, heq]
      have hu : (x 1 : Guards).n + (vc 1 : Guards).n + (rest : Guards).n = 0 ∧ inv vc := by
        rcases hst with ⟨_, hn, hi⟩ | ⟨h1, _, _⟩
        · exact ⟨hn, hi⟩
        · rw [h0] at h1; cases h1
      refine ⟨only_set hl ht (by simp [Block.write, ht]), fun _ => hu.2, fun d hd => ?_, ?_⟩
      · simp only [Holding.set_ne _ _ _ _ (Ne.symm hd)]
        exact (unit _).symm
      · apply lockBal_after i inv hl ht hs hk hothers
        right
        refine ⟨rfl, ?_, rfl⟩
        rw [gn, gn]
        simp only [Holding.set_same]
        show (x 1 : Guards).n + (vc 1 : Guards).n + 1 + 0 + (rest : Guards).n = 1
        omega
    | casFail _ _ _ b' hb' _ =>
      have hl2 : won (.cas (b'.read 0 1) false) = false := rfl
      simp only [List.length] at hl2 ⊢
      rw [acqNx_lost hl2, acqNv_lost hl2]
      exact ⟨fun _ _ => rfl, fun h => by simp [won] at h, fun d _ => rfl, hbal⟩

/-- Release: store 0, putting back a deposit `D` that satisfies `inv`.
    The holder's holding is `D` joined with the rest `y`, and `y` carries
    the guard. -/
theorem release_ok (D y : Holding LFam) (hD : inv D) (hD1 : (D 1 : Guards).n = 0)
    (hy : (y 1 : Guards).n = 1) :
    VTriple (LC i inv) 1 (join D y) (.store ⟨i, 0⟩ 1 [.data 0]) (fun _ _ => True)
      (fun _ _ => y.set 1 (⟨0⟩ : Guards)) (fun _ _ => D) := by
  intro m rest vc hm hbal
  obtain ⟨b, hl, ht, hs, hk, _, hothers, hst⟩ := lock_view i inv hbal
  have hx1 : ((join D y : Holding LFam) 1 : Guards).n = 1 := by
    show (D 1 : Guards).n + (y 1 : Guards).n = 1
    rw [hD1, hy]
  rw [gn, gn, hx1] at hst
  -- the holder has the guard, so the lock is locked and the vault empty
  have locked : vc = empty ∧ (rest : Guards).n = 0 := by
    rcases hst with ⟨_, hn, _⟩ | ⟨_, hn, hv⟩
    · omega
    · refine ⟨hv, ?_⟩
      subst hv; change 1 + 0 + (rest : Guards).n = 1 at hn; omega
  obtain ⟨hvc, hr⟩ := locked
  subst hvc
  refine ⟨?_, fun r m' s => ?_⟩
  · simp only [Faults, not_or]
    refine ⟨fun h => h ⟨b, hl, hk, by simp [hs]⟩, fun h => h ⟨b.base + 0, ?_, Nat.mod_one _⟩⟩
    simp [Mem.phys, (Mem.live_some hl).1]
  · cases s with
    | store _ _ _ b' hb' =>
      rw [Mem.live_det hb' hl]
      refine ⟨only_set hl ht (by simp [Block.write, ht]), trivial, fun d hd => ?_, ?_⟩
      · simp only [Holding.set_ne _ _ _ _ (Ne.symm hd)]
        show join (join (D d) (y d)) (empty : LFam.S d) = join (y d) (D d)
        rw [unit, comm]
      · apply lockBal_after i inv hl ht hs hk hothers
        left
        refine ⟨rfl, ?_, hD⟩
        rw [gn, gn]
        simp only [Holding.set_same]
        show 0 + (D 1 : Guards).n + (rest : Guards).n = 0
        omega

/-! Both are justified steps of the one global rule, for any invariant. -/

theorem acquire_justified (n : Nat) (x : Holding LFam) :
    GStep (LC i inv) (.thread n) [.vault 1] x (.cas ⟨i, 0⟩ [.data 0] [.data 1])
      (vupdate n 1 (acqNx x) acqNv) :=
  vtriple_gstep _ 1 n x _ _ _ _ (acquire_ok i inv x)

theorem release_justified (n : Nat) (D y : Holding LFam) (hD : inv D) (hD1 : (D 1 : Guards).n = 0)
    (hy : (y 1 : Guards).n = 1) :
    GStep (LC i inv) (.thread n) [.vault 1] (join D y) (.store ⟨i, 0⟩ 1 [.data 0])
      (vupdate n 1 (fun _ _ => y.set 1 (⟨0⟩ : Guards)) (fun _ _ => D)) :=
  vtriple_gstep _ 1 n _ _ _ _ _ (release_ok i inv D y hD hD1 hy)

/-- The Heap's operations are justified steps in the same world. -/
theorem heap_load_justified (n : Nat) (x : Holding LFam) (op : Op) (post : Reply → Prop)
    (nx : Reply → HeapStake) (T : HTriple 0 (x 0) op post nx) :
    GStep (LC i inv) (.thread n) [] x op
      (fun r o => setOwn o (.thread n) ((o (.thread n)).set 0 (nx r))) :=
  triple_gstep _ 0 n x op post nx (heap_in_LFam i inv (x 0) op post nx T)

end

/-- An example invariant: the vault holds the whole cell ⟨7, 0⟩ of the
    Heap, whatever its byte, and no guard. -/
def guardsCell (vc : Holding LFam) : Prop :=
  (∃ v, (vc 0 : HeapStake).1 = (fun c => if c = ⟨7, 0⟩ then Cell.full v else .none) ∧
        (vc 0 : HeapStake).2 = fun _ => .none) ∧ (vc 1 : Guards).n = 0

end Storage
