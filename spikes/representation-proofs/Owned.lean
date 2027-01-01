import HeapPatch
import Proverb.Machine.OwnedCast
import Proverb.Machine.ByteCuts
import Proverb.Machine.ByteScalars
import Proverb.Machine.Tagged
import Proverb.Machine.Common

namespace Repr
open Proverb.Machine Proverb.Machine.Charter
variable {R K : Type}

/-- Turn all the cells of an initialized prefix, or none, into one
    fixed-extent codec. The spare capacity contributes no live resources. -/
def capacity (e : Code R) (used cap : Nat) := (e.array used).pair (.pad ((cap-used)*e.n))

theorem capWidth (e : Code R) (used cap : Nat) (h : used ≤ cap) :
    (capacity e used cap).n = cap * e.n := by
  change (e.array used).n + (cap-used)*e.n = _
  rw [Code.arraySize,← Nat.add_mul,Nat.add_sub_of_le h]

theorem eachCell {a b : Code R} (n : Nat) (x : (a.array n).X) (y : (b.array n).X)
    (h : Maps (a.array n) (b.array n) x y) (cap : Nat) (width : a.n = b.n) :
    Maps (capacity a n cap) (capacity b n cap) (x,()) (y,()) := by
  apply h.pair
  rw [width]
  exact Maps.refl _ _

/-- A change in stride needs both arithmetic equalities, even with
    an empty initialized prefix. Zero stride must use explicit counts. -/
theorem changeStride {a b : Code R} {n m cap cap' : Nat} (x : (a.array n).X)
    (y : (b.array m).X) (h : Maps (a.array n) (b.array m) x y)
    (inCap : n ≤ cap) (alloc : cap*a.n = cap'*b.n) (nz : 0 < b.n) :
    m ≤ cap' ∧ Maps (capacity a n cap) (capacity b m cap') (x,()) (y,()) := by
  have bytes := h.size
  rw [Code.arraySize,Code.arraySize] at bytes
  have fitsCap := Nat.mul_le_mul_right a.n inCap
  rw [bytes,alloc] at fitsCap
  have eq : (cap-n)*a.n = (cap'-m)*b.n := by rw [Nat.sub_mul,Nat.sub_mul,bytes,alloc]
  refine ⟨Nat.le_of_mul_le_mul_right fitsCap nz,h.pair ?_⟩
  rw [eq]
  exact Maps.refl _ _

namespace Table
variable [DecidableEq K] (t : Table K R)
  {U : Nat → Type} [∀ n, Charter (U n)]
  (stake : R → Holding (heapFamily t.machine U))
  (cs : ∀ n, Corp t.machine (heapFamily t.machine U) (n+1))

/-- Consuming an exclusive typed cell can change even its erased record.
    Raw memory (including all padding), allocation identity, and every
    unrelated holding stay unchanged. A Box has one live element. A
    buffer may instead own a capacity codec with an explicit prefix. -/
theorem owned {s d : K} (same : t.align d = t.align s)
    {x : (t.code s).X} {y : (t.code d).X} (h : Maps (t.code s) (t.code d) x y)
    (w : World (heapSetting (t.params stake cs))) (i : Nat)
    (frame : Holding (heapFamily t.machine U))
    (inv : Inv (heapSetting (t.params stake cs)) w)
    (own : w.own = join (Holding.single 0 (cellS s (root i) PFrac.one (some (t.box s x)))) frame) :
    ∃ last : Mem t.machine, last.raw = w.mem.raw ∧
      observe last d (root i) = some (t.box d y) ∧
      Inv (heapSetting (t.params stake cs)) ⟨last,
        join (Holding.single 0 (cellS d (root i) PFrac.one (some (t.box d y)))) frame⟩ := by
  let P := t.params stake cs
  have book : hbooks (w.mem.view 0) (join (cellS s (root i) PFrac.one (some (t.box s x)))
      (join (frame 0) (recTotal (heapSetting P) w.mem 0))) := by
    have b := inv.2 0
    change hbooks _ (join (w.own 0) (recTotal (heapSetting P) w.mem 0)) at b
    erw [own,Holding.join_apply,Holding.single_same,assoc] at b
    exact b
  obtain ⟨_,_,b,seen,_,old⟩ := cell_at book
  obtain ⟨live,tag⟩ := view_some seen
  change b.observe s (root i) = some (t.box s x) at old
  obtain ⟨_,_,_,dec⟩ := observe_parts old
  have fresh : t.machine.decode d (b.read 0 (t.code d).n) (t.ghost (t.box d y)) = some (t.box d y) := by
    rw [← h.size]
    exact t.decodes.mpr ⟨rfl,rfl,h.reads _ (t.decodes.mp dec).2.2⟩
  have kept : P.gst (t.ghost (t.box s x)) = P.gst (t.ghost (t.box d y)) := by
    rw [stakeEq,stakeEq,h.keeps]
  obtain ⟨last,raw,after,ok⟩ := exchange P (i := i) (t := s) (d := d) (x := t.box s x)
    (y := t.box d y) b.bytes live tag old h.size.symm same fresh frame empty empty
    (congrArg (fun z => join z empty) kept) inv (by rw [unit_left];exact own)
  rw [unit_left] at ok
  change last.raw = (w.mem.set i b).raw at raw
  rw [Mem.set_same (Mem.live_some live).1] at raw
  exact ⟨last,raw,after,ok⟩
end Table

open OwnedCast
/-- In the representation used by PR 914, retyping individual cells in
    a subrange can use actual-image inclusion instead of canonical bytes.
    Stored ghost records are preserved on this structural route. -/
theorem originalCells {V : Values} {s d : V.Ty} {x y : V.V} {b : Block V}
    {l a : Loc} {n : Nat} (fitsDst : fits b d l.addr.off)
    (inside : member a (V.size d) n l.addr.off l.cell = true)
    (old : b.observe s l = some x) (size : V.size d = V.size s)
    (read : GhostCast.Accepts V s d x y) :
    (coerceCells b a n d).observe d l = some y := by
  obtain ⟨_,r,found,dec⟩ := observe_parts old
  have fit : fits (coerceCells b a n d) d l.addr.off := fitsDst
  rw [Block.observe,ite_eq_left fit,coerce_find,found,Option.map_some,ite_eq_left inside]
  simp only [ite_true]
  change V.decode d (b.read _ _) _ = _
  rw [size]
  exact read _ _ dec
end Repr
