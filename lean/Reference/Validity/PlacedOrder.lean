import Reference.Validity.PointerABI
import Reference.Validity.PointerCases

/-! Reference lowering to equality and unsigned order of the target's
pointer words. The obligation applies across allocations too. The
choice of instructions that realizes this is a separate question. -/
namespace Reference.Validity.PlacedOrder
open PointerSpace PointerABI PointerOrder

-- spec: mem.model gen.std.pointer
def compareWords {t : Target} (x y : Image t) : Bool × Ordering :=
  (decide (x = y),if x.val < y.val then .lt else if y.val < x.val then .gt else .eq)

variable (t : Target) {w : Placement}

-- spec: mem.model gen.std.pointer
def execute (pair : Ptr w × Ptr w) : Except Unit (Bool × Ordering) := do
  let x ← encode t (some pair.1)
  let y ← encode t (some pair.2)
  return compareWords x y

-- spec: mem.model gen.std.pointer
def Valid (pair : Ptr w × Ptr w) (result : Bool × Ordering) : Prop :=
  (word w pair.1).val < 2^(8*t.bytes) ∧ (word w pair.2).val < 2^(8*t.bytes) ∧
    result.1 = (view w).eq pair.1 pair.2 ∧ result.2 = cmp w pair.1 pair.2

-- spec: mem.model gen.std.pointer
theorem agrees (p q : Ptr w) (x y : Image t)
    (left : Represents t (some p) x) (right : Represents t (some q) y) :
    compareWords x y = ((view w).eq p q,cmp w p q) := by
  have a : x.val = (word w p).val := left.1
  have b : y.val = (word w q).val := right.1
  apply Prod.ext
  · change decide (x = y) = decide (word w p = word w q)
    have iff : x = y ↔ word w p = word w q := by rw [Fin.ext_iff,Fin.ext_iff,a,b]
    exact decide_eq_decide.mpr iff
  · simp only [compareWords,a,b,cmp,PointerOrder.compare]

-- spec: mem.model gen.std.pointer
theorem executed (pair : Ptr w × Ptr w) (out : Bool × Ordering) :
    execute t pair = .ok out ↔ Valid t pair out := by
  rcases pair with ⟨p,q⟩
  have left : (∃ x, encode t (some p) = .ok x) ↔ (word w p).val < 2^(8*t.bytes) :=
    fits t (some p)
  have right : (∃ y, encode t (some q) = .ok y) ↔ (word w q).val < 2^(8*t.bytes) :=
    fits t (some q)
  simp only [execute,Valid,← left,← right]
  cases a : encode t (some p) with
  | error => simp [Bind.bind,Except.bind]
  | ok x =>
    cases b : encode t (some q) with
    | error => simp [Bind.bind,Except.bind]
    | ok y =>
      have same := agrees t p q x y ((encoded ..).mp a) ((encoded ..).mp b)
      cases out
      simp [Bind.bind,Except.bind,pure,Except.pure,same,eq_comm]

-- spec: mem.model gen.std.pointer
def stage (w : Placement) : Stage (Ptr w × Ptr w) (Bool × Ordering) Unit :=
  Stage.ofDecision (execute t) (Valid t) (executed t)

-- spec: mem.model gen.std.pointer
theorem all_pairs (width : t.bytes = 8) (p q : Ptr w) :
    execute t (p,q) = .ok ((view w).eq p q,cmp w p q) := by
  apply (executed ..).mpr
  unfold Valid
  rw [width]
  exact ⟨(word w p).isLt,(word w q).isLt,rfl,rfl⟩

-- spec: mem.model gen.std.pointer
theorem no_block_order :
    let p := PointerCases.cell 0 4
    let q := PointerCases.cell 1 5
    p.val.block.blk < q.val.block.blk ∧
    execute ⟨4,4,by decide⟩ (p,q) = .ok (true,.eq) := ⟨by decide,rfl⟩

-- spec: mem.model types.ptr
theorem too_wide :
    let w : Placement := fun _ => ⟨2^32,by decide⟩
    let p : Ptr w := ⟨⟨⟨0,0⟩,⟨3,[]⟩,0⟩,by decide⟩
    encode ⟨4,4,by decide⟩ (some p) = .error () ∧
    execute ⟨8,8,by decide⟩ (p,p) = .ok (true,.eq) := ⟨rfl,rfl⟩

end Reference.Validity.PlacedOrder
