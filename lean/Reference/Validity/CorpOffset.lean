import Proverb.Machine.Corp
import Reference.Validity.RunPosition

/-! Instantiate the offset judgment with each machine Corp. Books
range over its view, including ghost records. Erase records only for
the bounds observation. The raw allocation cursor is irrelevant to it. -/
namespace Reference.Validity.CorpOffset
open Proverb.Machine ClaimOffset BlockMemory

variable (s : Setting) (tag next : Nat)

-- spec: ptr.offset mem.model
def books : Books (View s.Vs) (s.F.S tag) where
  memory v := ⟨fun n => (v n).map Block.toBlock,next⟩
  join := Charter.join
  accepts := (s.C tag).books

-- spec: ptr.offset mem.model
theorem in_view (v : View s.Vs) (a : PointerSpace.BlockAddr) (size : Nat) :
    Inside ((books s tag next).memory v) a size ↔
      ∃ b, v a.blk = some b ∧ b.live = true ∧ a.off + size ≤ b.size := by
  unfold Inside
  simp only [books]
  cases v a.blk <;> simp

variable (stake : s.F.S tag) (p : PointerSpace.Loc) (size i : Nat)

-- spec: ptr.offset
theorem judgment :
    (∃ proof out, submit (books s tag next) stake p size i proof = .ok out) ↔
      ∀ v rest, (s.C tag).books v (Charter.join stake rest) →
        ∃ b, v p.block.blk = some b ∧ b.live = true ∧
          p.block.off + size * (i+1) ≤ b.size := by
  rw [possible]
  simp only [Within,in_view,PointerSpace.elem,Nat.mul_succ,← Nat.add_assoc]
  rfl

-- spec: ptr.offset mem.model
theorem world (w : World s) (inv : Inv s w) (other : s.F.S tag)
    (held : w.own tag = Charter.join stake other) {proof out}
    (yes : submit (books s tag next) stake p size i proof = .ok out) :
    out = (PointerSpace.elem p size i,stake) ∧
    ∃ b, w.mem.live out.1.block.blk = some b ∧ b.tag = tag ∧
      out.1.block.off + size ≤ b.size := by
  have holds := inv.2 tag
  rw [held,Charter.assoc] at holds
  obtain ⟨_,loc,same⟩ := (submitted ..).mp yes
  have eq : out = (PointerSpace.elem p size i,stake) := Prod.ext loc same
  subst out
  have room := (possible ..).mp ⟨_,_,yes⟩ (w.mem.view tag) _ holds
  obtain ⟨b,found,_,bound⟩ := (in_view ..).mp room
  refine ⟨rfl,b,?_,?_,bound⟩
  all_goals
    unfold Mem.view at found
    split at found
    · split at found
      · cases Option.some.inj found
        assumption
      · contradiction
    · contradiction

end Reference.Validity.CorpOffset
