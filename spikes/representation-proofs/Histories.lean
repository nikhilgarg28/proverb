import Transport
/- Independent check of the shared-history question on RFC 0187.
   A view can decode using its supplied logical witness. A stored cell
   has one record. A theorem about that record requires an extra premise. -/
namespace SharedHistory
open Proverb.Machine Proverb.Machine.GhostCast Proverb.Machine.Transport

/-- For same-type views, the witness equals the one stored observation
    exactly when its ghost matches the stored source's ghost. This is a
    logical statement, never a grant to call an ownership operation. -/
theorem agrees_iff {S : Setting} {m : Mem S.Vs} {t : S.Vs.Ty} {l : Loc}
    {x y : S.Vs.V} (view : ViewAt (S := S) m t t l x y) :
    observe m t l = some y ↔ S.Vs.ghost x = S.Vs.ghost y := by
  obtain ⟨src,b,live,_,dec⟩ := view
  constructor
  · intro hy
    exact congrArg S.Vs.ghost (Option.some.inj (src.symm.trans hy))
  intro same
  obtain ⟨b',live',ox⟩ := Option.bind_eq_some_iff.mp src
  have eq := Option.some.inj (live'.symm.trans live)
  subst b'
  obtain ⟨_,_,_,dx⟩ := observe_parts ox
  rw [← same, S.Vs.decode_ghost _ _ _ _ dx] at dec
  exact src.trans (congrArg some (Option.some.inj (dx.symm.trans dec)))

open Proverb.Machine.Transport.Example

theorem relabelSelf (w : UInt32) (n m : Nat) (ts : List Token) :
    Carries policy Kind.u32 Kind.u32 (src w n ts) (src w m ts) := by
  refine ⟨rfl,rfl,?_,rfl⟩
  intro bs h
  obtain ⟨z,read,he⟩ := Option.map_eq_some_iff.mp h
  have eq : z = w := congrArg Word.bits he
  subst z
  exact Option.map_eq_some_iff.mpr ⟨_,read,rfl⟩

/-- Both histories can be viewed given the original typed observation.
    Exactly the old history can be attributed to the stored value. -/
theorem twoHistories {m : Mem W} {l : Loc} {w : UInt32} {ts : List Token}
    (read : observe m Kind.u32 l = some (src w 0 ts)) :
    ViewAt (S := S) m Kind.u32 Kind.u32 l (src w 0 ts) (src w 0 ts) ∧
    ViewAt (S := S) m Kind.u32 Kind.u32 l (src w 0 ts) (src w 1 ts) ∧
    observe m Kind.u32 l ≠ some (src w 1 ts) := by
  have align : ∀ b, m.live l.addr.blk = some b → fits b Kind.u32 l.addr.off := by
    intro b h
    obtain ⟨b',live,obs⟩ := Option.bind_eq_some_iff.mp read
    have e := Option.some.inj (h.symm.trans live)
    subst b'
    exact (observe_parts obs).1
  have first := (relabelSelf w 0 0 ts).read read align
  have second := (relabelSelf w 0 1 ts).read read align
  refine ⟨first,second,fun wrong => ?_⟩
  have h : (0 : Nat) = 1 := congrArg Prod.fst ((agrees_iff second).mp wrong)
  cases h

def here : Loc := ⟨⟨0,0⟩,0⟩
def heap : Mem W :=
  Mem.empty.grow { Block.fresh (Vs := W) 0 4 4 with
    bytes := fun _ => .data 0, recs := [⟨0,0,Kind.u32,(0,[])⟩] }

/-- The antecedent above has a concrete instance. -/
theorem concrete : observe heap Kind.u32 here = some (src 0 0 []) := by rfl

theorem noBlanketPromotion :
    ¬ (∀ (m : Mem W) (l : Loc) (x y : W.V),
      ViewAt (S := S) m Kind.u32 Kind.u32 l x y → observe m Kind.u32 l = some y) := by
  intro promote
  obtain ⟨_,v,ne⟩ := twoHistories concrete
  exact ne (promote heap here _ _ v)
end SharedHistory
