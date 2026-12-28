import Reference.Validity.ModeLibrary

/-! Call-site discharge at the ordered implicit requirements. The frame
already reflects explicit reservations. Shared and exclusive positions
have disjoint entry numbers even if they have the same specialized type. -/
namespace Reference.Validity.ModeInvocation
open ModePair BorrowPaths BorrowParts BorrowSearch MergedSide
open UnitOperand (Borrow)

-- spec: gen.trait.perm.modes fn.closure.needs.lent
def call (c : Frame) (hs : List Header) := MergedLookup.solve c (block 0 hs)

-- spec: gen.trait.perm.modes fn.closure.needs.lent
def Valid (c : Frame) (hs : List Header) (bs : List Binding) :=
  MergedLookup.Valid c (block 0 hs) bs

-- spec: gen.trait.perm.modes fn.closure.needs.lent
theorem called (c : Frame) (hs : List Header) (bs : List Binding) :
    call c hs = .ok bs ↔ Valid c hs bs := MergedLookup.solved ..

-- spec: gen.trait.perm.modes fn.closure.needs.lent
theorem impossible (c : Frame) (hs : List Header) :
    call c hs = .error () ↔ ¬ ∃ bs, Valid c hs bs := by
  simp only [← called]; cases call c hs <;> simp

-- spec: gen.trait.perm.modes fn.closure.needs.lent
def stage (c : Frame) := Stage.ofDecision (call c) (Valid c) (called c)

-- spec: gen.trait.perm.modes gen.trait.perm
theorem caller (f : MergedKind.Facts) (x : ModePair.Slots) (c : Frame) (bs : List Binding) :
    (∃ m, ModePair.check f x = .ok m ∧ call c (headers m) = .ok bs) ↔
    ∃ m, ModePair.Valid f x m ∧ MergedLookup.Valid c
      (requests 0 .shared m.read ++ requests 1 .exclusive m.write) bs := by
  simp only [ModePair.checked,called,Valid,headers,block,List.append_nil]

-- spec: gen.trait.perm.modes fn.closure.needs.lent
theorem order (h : Valid c hs bs) : bs.map Binding.need = block 0 hs :=
  MergedLookup.in_order h

-- spec: gen.trait.perm.modes fn.closure.needs.lent
theorem separate (h : Valid c hs bs) (a : x ∈ bs) (b : y ∈ bs)
    (diff : x.need.entry ≠ y.need.entry)
    (write : x.need.kind = .exclusive ∨ y.need.kind = .exclusive) :
    x.place ≠ y.place := by
  intro eq
  have pair := BorrowSafety.reuse (MergedLookup.safe h) a b
    (fun same => diff (congrArg _ same)) eq
  rcases pair with reads | sides
  · rcases write with l | r
    · cases l.symm.trans reads.1
    · cases r.symm.trans reads.2
  · exact diff sides.1

-- spec: gen.trait.perm.modes perm.tuple.parts
theorem groups (h : Valid c (headers m) bs) :
    ∃ l r, bs = l ++ r ∧ l.map Binding.need = requests 0 .shared m.read ∧
      r.map Binding.need = requests 1 .exclusive m.write ∧
      ∀ x ∈ l, ∀ y ∈ r, x.place ≠ y.place := by
  have eq := order h
  simp only [headers,block,List.append_nil] at eq
  obtain ⟨l,r,rfl,left,right⟩ := List.map_eq_append_iff.mp eq
  refine ⟨l,r,rfl,left,right,?_⟩
  intro x a y b
  have one := (one_entry 0 .shared m.read).2 x.need (left ▸ List.mem_map_of_mem a)
  have two := (one_entry 1 .exclusive m.write).2 y.need (right ▸ List.mem_map_of_mem b)
  exact separate h (List.mem_append_left _ a) (List.mem_append_right _ b)
    (by rw [one.1,two.1]; decide) (.inr two.2)

-- spec: gen.trait.perm.modes mem.alloc.needs
theorem keys (h : Valid c (headers m) bs) :
    bs.map (fun b => b.need.key) = PermissionParts.parts m.read ++ PermissionParts.parts m.write := by
  obtain ⟨l,r,rfl,left,right,_⟩ := groups h
  rw [List.map_append,← (one_entry 0 .shared m.read).1,← (one_entry 1 .exclusive m.write).1,
    ← left,← right,List.map_map,List.map_map]; rfl

-- spec: gen.trait.perm.modes fn.closure.needs.lent
theorem appended (hs tail : List Header) (i : Nat) :
    block i (hs ++ tail) = block i hs ++ block (i + hs.length) tail := by
  induction hs generalizing i with
  | nil => simp [block]
  | cons h hs ih =>
    cases h
    rw [List.cons_append,block,block,ih,List.append_assoc,List.length_cons,
      show i+1+hs.length = i+(hs.length+1) by omega]

-- spec: gen.trait.perm.modes fn.closure.needs.lent
theorem before (h : n ∈ block i hs) : n.entry < i + hs.length := by
  induction hs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    rcases x with ⟨k,t⟩
    rw [block] at h
    rw [List.length_cons]
    rcases List.mem_append.mp h with m | m
    · rw [((one_entry i k t).2 n m).1]; omega
    · have := ih m; omega

-- spec: gen.trait.perm.modes fn.closure.needs.lent
theorem split_at (h : Valid c (hs ++ tail) bs) :
    ∃ l r, bs = l ++ r ∧ l.map Binding.need = block 0 hs ∧
      r.map Binding.need = block hs.length tail ∧
      ∀ x ∈ l, ∀ y ∈ r, x.need.kind = .exclusive ∨ y.need.kind = .exclusive → x.place ≠ y.place := by
  have eq := order h
  rw [appended,Nat.zero_add] at eq
  obtain ⟨l,r,rfl,left,right⟩ := List.map_eq_append_iff.mp eq
  refine ⟨l,r,rfl,left,right,?_⟩
  intro x a y b write
  have lt := before (n := x.need) (hs := hs) (i := 0) (left ▸ List.mem_map_of_mem a)
  have le := (block_order hs.length tail).2 y.need (right ▸ List.mem_map_of_mem b)
  exact separate h (List.mem_append_left _ a) (List.mem_append_right _ b) (by omega) write

end Reference.Validity.ModeInvocation
