import Proverb.CoreSpec.RepresentationImage
import Proverb.Machine.Place

/-! Static shared projections. The immutable descriptor contains a root
and a target. It contains no permission or persistent observation. Each
use needs a live origin and the original right to read, even if the
descriptor crossed a function boundary. -/
namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine Proverb.Machine.Charter
variable {S : Setting} {P : Program} {D : Type}
    {lower : Ty → S.Vs.Ty} {caller : Option String} {a : Loc}
    {x y z : Endpoint P S D lower caller}

/-- An immutable description of how to read this loan. The original
location includes the cell index, even at a zero-sized place. -/
structure Projection (a : Loc) (x y : Endpoint P S D lower caller) : Prop where
  transport : Transport x y

/-- A reborrow composes the image and occurrence proofs. The root, cell
and visibility context are unchanged. -/
theorem Projection.reborrow (p : Projection a x y) (q : Projection a y z) :
    Projection a x z := ⟨p.transport.trans q.transport⟩

/-- Require the original place implementation and frame on every read.
The raw read keeps the entire memory, including the original typed record. -/
theorem Projection.read (p : Projection a x y) {w : World S} (inv : Inv S w)
    {c : Nat} {Q : Type} (I : PlaceImpl S c (lower x.ty) a Q) (r : Q) (ready : I.ready r)
    (source : I.value r ready = x.val)
    (frame : Holding S.F) (own : w.own = join (I.stakes r) frame)
    (aligned : ∀ b, w.mem.live a.addr.blk = some b → fits b (lower y.ty) a.addr.off) :
    observe w.mem (lower x.ty) a = some x.val ∧
    ∃ bs, Raw.Step w.mem.raw (.read a.addr (S.Vs.size (lower y.ty)) (S.Vs.align (lower y.ty)))
      (.bytes bs) w.mem.raw ∧ y.admits bs := by
  have read := via_read inv I ready own
  rw [source] at read
  obtain ⟨b,live,obs⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,_,dec⟩ := observe_parts obs
  refine ⟨read,_,.read _ _ _ _ _ (Mem.raw_live live) (aligned b live),?_⟩
  apply p.transport.accepts
  unfold Endpoint.admits
  rw [← p.transport.extent, S.Vs.decode_ghost _ _ _ _ dec]
  exact dec

private theorem recorded_type {V : Values} {b : Block V} {t : V.Ty} {v : V.V}
    (h : b.observe t a = some v) :
    ∃ r, b.find a.addr.off a.cell = some r ∧ r.ty = t := by
  unfold Block.observe at h
  split at h
  · split at h
    · rename_i r hr
      split at h
      · rename_i same
        exact ⟨r,hr,same⟩
      · cases h
    · cases h
  · cases h

/-- Even a second valid observation at the same address and cell must
agree on *both* the original type and value. This equivalence gives no
right to obtain an ownership token. -/
theorem agrees_iff {V : Values} {m : Mem V} {s t : V.Ty} {v u : V.V}
    (read : observe m s a = some v) :
    observe m t a = some u ↔ s = t ∧ v = u := by
  constructor
  · intro other
    obtain ⟨b,live,obs⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨b',live',obs'⟩ := Option.bind_eq_some_iff.mp other
    have e := Option.some.inj (live.symm.trans live')
    subst b'
    obtain ⟨r,h,ty⟩ := recorded_type obs
    obtain ⟨r',h',ty'⟩ := recorded_type obs'
    have eq := Option.some.inj (h.symm.trans h')
    subst r'
    have te := ty.symm.trans ty'
    rw [← te] at other ⊢
    exact ⟨rfl,Option.some.inj (read.symm.trans other)⟩
  · rintro ⟨rfl,rfl⟩
    exact read

/-- A different history cannot be attributed to the original record,
including through a chain of projections at the same target type. -/
theorem other_history {m : Mem S.Vs} (observed : observe m (lower x.ty) a = some x.val)
    (diff : S.Vs.ghost x.val ≠ S.Vs.ghost y.val) :
    observe m (lower y.ty) a ≠ some y.val :=
  fun h => diff (congrArg S.Vs.ghost ((agrees_iff observed).mp h).2)

end Proverb.CoreSpec.Kernel.Protection
