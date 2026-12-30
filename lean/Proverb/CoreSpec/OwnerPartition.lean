import Proverb.CoreSpec.Consuming
import Proverb.Machine.OwnedCast

/-! Two independent counts accompany a change of stride. Their arithmetic
does not imply that we can read the live bytes, discard the records of a
neighbour or recover counts from a run of zero-size cells. -/
namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine Proverb.Machine.Charter Proverb.Machine.OwnedCast

/-- The four conjuncts of Foundation's partition_fits. -/
def PartitionFits (s d k n j m : Nat) : Prop :=
  k ≤ n ∧ j ≤ m ∧ k * s = j * d ∧ n * s = m * d

theorem spare_extent {s d k n j m : Nat} (p : PartitionFits s d k n j m) :
    (n - k) * s = (m - j) * d := by
  rw [Nat.sub_mul, Nat.sub_mul, p.2.2.1, p.2.2.2]

theorem partition_unique {s d k n j m u v : Nat} (positive : 0 < d)
    (p : PartitionFits s d k n j m) (q : PartitionFits s d k n u v) :
    j = u ∧ m = v :=
  ⟨Nat.eq_of_mul_eq_mul_right positive (p.2.2.1.symm.trans q.2.2.1),
   Nat.eq_of_mul_eq_mul_right positive (p.2.2.2.symm.trans q.2.2.2)⟩

/-- Even exact extents cannot infer counts for a zero stride. -/
theorem zero_stride_ambiguous :
    ∃ j m u v, PartitionFits 0 0 2 3 j m ∧ PartitionFits 0 0 2 3 u v ∧ j ≠ u ∧ m ≠ v :=
  ⟨2,3,1,2,by unfold PartitionFits; decide,by unfold PartitionFits; decide,by decide,by decide⟩

/-- A reading of every selected field in a run suffices to pass the
recursive byte validator. Length is essential even for the empty run.
The induction decreases the count, so it also covers zero stride. -/
theorem valid_of_cells {B : Type} (read : List AByte → Option B)
    (stride j : Nat) (bs : List AByte) (ys : Fin j → B)
    (extent : bs.length = j * stride)
    (each : ∀ i : Fin j, read (ByteSequences.part bs (i.val * stride) stride) = some (ys i)) :
    ByteSequences.valid read stride j bs := by
  induction j generalizing bs with
  | zero =>
    rw [ByteSequences.valid]
    exact List.eq_nil_of_length_eq_zero (by simpa using extent)
  | succ j ih =>
    rw [Nat.succ_mul] at extent
    rw [ByteSequences.valid]
    refine ⟨by omega,?_,ih (bs.drop stride) (fun i => ys i.succ) ?_ ?_⟩
    · have first := each ⟨0,Nat.zero_lt_succ _⟩
      simp only [ByteSequences.part,Nat.zero_mul,List.drop_zero] at first
      rw [first]; rfl
    · rw [List.length_drop]; omega
    · intro i
      have next := each i.succ
      simp only [ByteSequences.part,Fin.val_succ,Nat.succ_mul,List.drop_drop] at next ⊢
      rw [Nat.add_comm stride]
      exact next

/-- Bundle the actual machine transition with the count proof. The carve
premise concerns *both* grids. In particular the plain source alone does
not authorize deleting an unrelated record at a new cell boundary. -/
theorem partition_transition {S : Setting} {s d : S.Vs.Ty} {A B : Type}
    {b : Block S.Vs} {a : Loc} {k n j m : Nat} {xs : Nat → A}
    (src : Writer S.Vs s A) (dst : Reader S.Vs d B)
    (p : PartitionFits (S.Vs.size s) (S.Vs.size d) k n j m)
    (source : ValueRun src.toReader b a k xs)
    (positive : 0 < S.Vs.size d)
    (space : a.addr.off + n * S.Vs.size s ≤ b.size) (aligned : b.aligned d a)
    (ys : Fin j → B)
    (each : ∀ i : Fin j, dst.read (ByteSequences.part (runBytes src.toReader k xs)
      (i.val * S.Vs.size d) (S.Vs.size d)) = some (ys i))
    (carve : ∀ r ∈ b.recs, affected a s d n m r = true → r.ty = s ∧ r.g = src.g) :
    let after := recast b a s d dst.g n m j
    after.toBlock = b.toBlock ∧ after.tag = b.tag ∧
    (∀ c, blockRec S after c = blockRec S b c) ∧
    (∀ i : Fin j, after.observe d (a.elem (S.Vs.size d) i.val) = some (dst.repr (ys i))) ∧
    (∀ i, j ≤ i → i < m → let l := a.elem (S.Vs.size d) i
      after.find l.addr.off l.cell = none) ∧
    (∀ l : Loc, member a (S.Vs.size s) n l.addr.off l.cell = false →
      member a (S.Vs.size d) m l.addr.off l.cell = false →
      after.find l.addr.off l.cell = b.find l.addr.off l.cell) := by
  have extent : (runBytes src.toReader k xs).length = j * S.Vs.size d := by
    rw [← run_read src source, b.read_length, p.2.2.1]
  have valid := valid_of_cells dst.read _ _ _ ys extent each
  obtain ⟨_,live,spare⟩ := recast_run src dst source p.1 positive p.2.2.2 p.2.2.1 space aligned valid
  refine ⟨rfl,rfl,recast_holdings S b s d src.g dst.g src.fixed dst.fixed carve,
    ?_,spare,fun l => recast_frame l p.2.1⟩
  intro i
  obtain ⟨y,h,obs⟩ := live i.val i.isLt
  rw [Option.some.inj (h.symm.trans (each i))] at obs
  exact obs

/-- Interpret a selected slot anywhere in a full grant, including a
sparse grid. Empty slots require no value. At an initialized slot the
unique result is read from the existing storage at its exact index. -/
theorem structural_slot {S : Setting} {K : Coerce.Basis} {D : Type}
    {enc : PartEncoding K S.Vs} {accepts : (t : K.B) → K.Val t → List AByte → Prop}
    {A B : Coerce.Shape K} {s d : S.Vs.Ty}
    (src : PartLaw S.Vs enc accepts A s) (dst : PartLaw S.Vs enc accepts B d)
    (marks : (t : K.B) → K.Val t → List D)
    {b : Block S.Vs} {a : Loc} {n : Nat} (i : Fin n) (slot : Option A.Val)
    (size : S.Vs.size d = S.Vs.size s) (align : S.Vs.align d = S.Vs.align s)
    (before : let l := a.elem (S.Vs.size s) i.val
      match slot with
      | none => b.find l.addr.off l.cell = none
      | some x => fits b s l.addr.off ∧
        b.find l.addr.off l.cell = some ⟨l.addr.off, l.cell, s, S.Vs.ghost (src.repr x)⟩ ∧
        S.Vs.decode s (b.read l.addr.off (S.Vs.size s)) (S.Vs.ghost (src.repr x)) =
          some (src.repr x) ∧ Coerce.Takes A B x) :
    let after := coerceCells b a n d
    let l := a.elem (S.Vs.size d) i.val
    match slot with
    | none => after.find l.addr.off l.cell = none
    | some x => ∃ y, Coerce.Same A B x y ∧ (∀ z, Coerce.Same A B x z → y = z) ∧
        Coerce.fields marks A x = Coerce.fields marks B y ∧ after.observe d l = some (dst.repr y) := by
  cases slot with
  | none => exact coerce_empty size before
  | some x =>
    obtain ⟨fit,stored,read,valid⟩ := before
    obtain ⟨y,same⟩ := (show Coerce.Takes A B x from valid)
    obtain ⟨transport,fields,_⟩ := transport_parts (S := S) src dst marks same
    obtain ⟨_,ghost⟩ := PartEncoding.same_encoding src.toRealizes dst.toRealizes same
    refine ⟨y,same,fun _ h => Coerce.parts_one same h,fields,?_⟩
    let l := a.elem (S.Vs.size s) i.val
    have inside : member a (S.Vs.size d) n l.addr.off l.cell = true := by
      rw [size]
      exact member_elem a _ i.isLt
    have fit' : fits (coerceCells b a n d) d l.addr.off := by
      simpa [fits, coerceCells, size, align, l] using fit
    rw [size]
    change (coerceCells b a n d).observe d l = _
    rw [Block.observe, ite_eq_left fit', coerce_find, stored, Option.map_some, ite_eq_left inside]
    simp only [ite_true]
    change S.Vs.decode d (b.read _ _) _ = _
    rw [size,ghost]
    exact transport _ read

/-- A structural owner keeps its cell count, even at zero stride.
Read each live cell from its *actual* bytes. They need not agree with
a canonical encoding in the gaps of a padded record. -/
theorem structural_partition {S : Setting} {K : Coerce.Basis} {D : Type}
    {enc : PartEncoding K S.Vs} {accepts : (t : K.B) → K.Val t → List AByte → Prop}
    {A B : Coerce.Shape K} {s d : S.Vs.Ty}
    (src : PartLaw S.Vs enc accepts A s) (dst : PartLaw S.Vs enc accepts B d)
    (marks : (t : K.B) → K.Val t → List D)
    {b : Block S.Vs} {a : Loc} {k n : Nat} (xs : Fin k → A.Val)
    (count : k ≤ n) (size : S.Vs.size d = S.Vs.size s)
    (align : S.Vs.align d = S.Vs.align s)
    (live : ∀ i : Fin k, let l := a.elem (S.Vs.size s) i.val
      fits b s l.addr.off ∧
      b.find l.addr.off l.cell = some ⟨l.addr.off, l.cell, s, S.Vs.ghost (src.repr (xs i))⟩ ∧
      S.Vs.decode s (b.read l.addr.off (S.Vs.size s)) (S.Vs.ghost (src.repr (xs i))) =
        some (src.repr (xs i)) ∧ Coerce.Takes A B (xs i))
    (spare : ∀ i, k ≤ i → i < n → let l := a.elem (S.Vs.size s) i
      b.find l.addr.off l.cell = none) :
    let after := coerceCells b a n d
    PartitionFits (S.Vs.size s) (S.Vs.size d) k n k n ∧
    after.toBlock = b.toBlock ∧ after.tag = b.tag ∧
    (∀ c, blockRec S after c = blockRec S b c) ∧
    (∀ i : Fin k, ∃ y, Coerce.Same A B (xs i) y ∧ Coerce.fields marks A (xs i) = Coerce.fields marks B y ∧
      after.observe d (a.elem (S.Vs.size d) i.val) = some (dst.repr y)) ∧
    (∀ i, k ≤ i → i < n → let l := a.elem (S.Vs.size d) i
      after.find l.addr.off l.cell = none) ∧
    (∀ l : Loc, member a (S.Vs.size d) n l.addr.off l.cell = false →
      ∀ t, after.observe t l = b.observe t l) := by
  refine ⟨⟨count,count,by rw [size],by rw [size]⟩,rfl,rfl,coerce_holdings S b d,?_,
    fun i h hi => coerce_empty size (spare i h hi),fun l => coerce_frame l⟩
  intro i
  obtain ⟨y,same,_,fields,read⟩ := structural_slot (a := a) (b := b) src dst marks
    (⟨i.val, Nat.lt_of_lt_of_le i.isLt count⟩ : Fin n) (some (xs i)) size align (live i)
  exact ⟨y,same,fields,read⟩

end Proverb.CoreSpec.Kernel.Protection
