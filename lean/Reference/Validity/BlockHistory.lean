import Reference.Validity.OffsetRun
import Reference.Validity.PointerCases

/-! Explicit raw machine histories. The two possible sizes of the first
allocation also witness the difference between one successful test and
the proof required under a claim. -/
namespace Reference.Validity.BlockHistory
open Proverb.Machine PointerSpace BlockMemory ClaimOffset OffsetRun PointerCases

-- spec: mem.model
def empty : Raw.Mem := ⟨fun _ => none,0⟩

-- spec: mem.model ptr.offset
def block (n : Nat) : Raw.Block := ⟨n,8,true,fun _ => .uninit⟩

-- spec: mem.model ptr.offset
def first (n : Nat) := empty.grow (block n)

-- spec: mem.model
def released := (first 8).set 0 { block 8 with live := false }

-- spec: mem.model
def second := released.grow (block 8)

-- spec: mem.model mem.cell.identity
theorem history :
    Raw.Step empty (.birth 8 8) (.born 0) (first 8) ∧
    Raw.Step (first 8) (.retire 0) .unit released ∧
    Raw.Step released (.birth 8 8) (.born 1) second :=
  ⟨.birth empty 8 8 (by decide),.retire _ 0 (block 8) rfl,.birth released 8 8 (by decide)⟩

-- spec: mem.model gen.std.pointer mem.cell.identity
theorem reused_after_free :
    let p := cell 0 4
    let q := cell 1 5
    Inside (first 8) p.val.block 8 ∧ ¬ Inside second p.val.block 8 ∧
    Inside second q.val.block 8 ∧ p.val.cell ≠ q.val.cell ∧
    PointerOrder.cmp reused p q = .eq ∧ PointerIdentity.access [q.val] p.val = .error () := by
  refine ⟨⟨block 8,rfl,rfl,by decide⟩,?_,⟨block 8,rfl,rfl,by decide⟩,by decide,rfl,rfl⟩
  intro old
  obtain ⟨_,found,_⟩ := (live ..).mp old
  contradiction

/- These books project only the extent promised by the claim. Its
stake of eight bytes may be joined to a larger remaining allocation. -/
-- spec: ptr.offset
def bounds : Books Nat Nat :=
  ⟨first,Nat.add,fun extent total => total = extent⟩

-- spec: ptr.offset
def root := (cell 0 4).val

-- spec: ptr.offset
theorem extent (count : Nat) : Run bounds (8 * count) root 8 count := by
  intro n rest h
  change 8 * count + rest = n at h
  subst n
  refine ⟨block (8 * count + rest),rfl,rfl,?_⟩
  change 0 + 8 * count ≤ 8 * count + rest
  rw [Nat.zero_add]
  exact Nat.le_add_right ..

-- spec: ptr.offset
theorem too_far :
    Inside (bounds.memory 16) (elem root 8 1).block 8 ∧
    bounds.accepts 16 (bounds.join 8 8) ∧ bounds.accepts 8 (bounds.join 8 0) ∧
    ∀ proof, submit bounds 8 root 8 1 proof = .error () := by
  refine ⟨⟨block 16,rfl,rfl,by decide⟩,rfl,rfl,past bounds 8 root 8 8 0 rfl 1 ?_⟩
  intro inside
  obtain ⟨b,found,_,bound⟩ := inside
  change some (block 8) = some b at found
  cases Option.some.inj found
  exact (by decide : ¬ 0 + 8 * 1 + 8 ≤ 8) bound

-- spec: ptr.offset types.ptr mem.model
theorem actual :
    ∃ proof, submit bounds 16 root 8 1 proof = .ok (elem root 8 1,16) ∧
      ∃ q : Ptr reused, q.val = elem root 8 1 ∧ q.val.block.blk = 0 := by
  have cert := element bounds 16 root 8 2 (extent 2) 1 (by decide)
  have fits : ∀ n b, (first 16).live n = some b →
      0 < (reused n).val ∧ (reused n).val + b.size < 2^64 := by
    intro n b h
    cases n with
    | zero =>
      change some (block 16) = some b at h
      cases Option.some.inj h
      decide
    | succ n => contradiction
  have yes : submit bounds 16 root 8 1 (.proved cert) = .ok (elem root 8 1,16) := rfl
  obtain ⟨q,eq,_,blk,_⟩ := realized bounds 16 8 1 reused (cell 0 4) yes 16 0 rfl
    (placed 8 reused (first 16) fits)
  exact ⟨_,yes,q,eq,blk⟩

end Reference.Validity.BlockHistory
