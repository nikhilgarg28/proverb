import Patch

/- A refinement proof for an existing exclusive Heap cell. The abstract
   proof uses take/store. The physical execution is ONE field write. No
   runtime access is made to the siblings, even to load their padding. -/
namespace Repr
open Proverb.Machine Proverb.Machine.Charter
variable {V : Values} {R : Nat → Type} [∀ n, Charter (R n)]
abbrev root (i : Nat) : Loc := ⟨⟨i,0⟩,0⟩

theorem recType {b : Block V} {t : V.Ty} {l : Loc} {x : V.V}
    (h : b.observe t l = some x) :
    ∃ r, b.find l.addr.off l.cell = some r ∧ r.ty = t := by
  unfold Block.observe at h
  split at h
  · split at h
    · split at h
      · exact ⟨_,by assumption,by assumption⟩
      · cases h
    · cases h
  · cases h

theorem refreshBooks {v : View V} {i : Nat} {b : Block V} {t : V.Ty}
    {x : V.V} (bytes : Nat → AByte)
    (seen : v i = some b) (old : b.observe t (root i) = some x)
    (new : ({b with bytes} : Block V).observe t (root i) = some x)
    {X : HStake V} (h : hbooks v X) : hbooks (v.put i {b with bytes}) X := by
  obtain ⟨valid,recs,toks,cells⟩ := h
  refine ⟨valid,?_,?_,?_⟩
  · intro j b' present
    by_cases e : j = i
    · subst j; simp [View.put] at present; subst b'; exact recs i b seen
    · exact recs j b' (by simpa [View.put,e] using present)
  · intro j n al raw tok
    obtain ⟨c,hc,sz,ar,frame⟩ := toks j n al raw tok
    by_cases e : j = i
    · subst j; rw [seen] at hc; cases hc
      exact ⟨{b with bytes},by simp [View.put],sz,ar,frame⟩
    · exact ⟨c,by simp [View.put,e,hc],sz,ar,frame⟩
  · intro l u f slot part
    obtain ⟨off,cell,c,hc,fit,ok⟩ := cells l u f slot part
    refine ⟨off,cell,?_⟩
    by_cases e : l.addr.blk = i
    · have eq : l = root i := by rcases l with ⟨⟨_,_⟩,_⟩;simp_all [root]
      subst l
      change v i = some c at hc
      rw [seen] at hc; cases hc
      refine ⟨{b with bytes},by simp [View.put],fit,?_⟩
      cases slot with
      | none => exact ok
      | some y =>
        change b.observe u (root i) = some y at ok
        obtain ⟨p,hp,et⟩ := recType old
        obtain ⟨q,hq,eu⟩ := recType ok
        rw [hp] at hq; cases hq
        have same := eu.symm.trans et
        rw [same] at ok ⊢
        rw [old] at ok; cases ok; exact new
    · exact ⟨c,by simp [View.put,e,hc],fit,ok⟩

theorem refresh (P : HeapParams V R) {m : Mem V} {i : Nat} {b : Block V}
    {t : V.Ty} {x : V.V} {own : Holding (heapFamily V R)} (bytes : Nat → AByte)
    (live : m.live i = some b) (tag : b.tag = 0)
    (old : b.observe t (root i) = some x)
    (new : ({b with bytes} : Block V).observe t (root i) = some x)
    (h : Inv (heapSetting P) ⟨m,own⟩) :
    Inv (heapSetting P) ⟨m.set i {b with bytes},own⟩ := by
  have wf : m.wf := h.1
  obtain ⟨hb,lv⟩ := Mem.live_some live
  let c : Block V := {b with bytes}
  have lt := lt_next (S := heapSetting P) wf hb
  refine ⟨⟨fun j hj => ?_,fun j z hz => ?_⟩,fun k => ?_⟩
  · change m.next ≤ j at hj
    have ne : j ≠ i := by omega
    simp [Mem.set_blocks, ne, wf.1 j hj]
  · rw [Mem.set_blocks] at hz
    split at hz
    · cases hz; exact wf.2 i b hb
    · exact wf.2 _ _ hz
  · obtain ⟨E,before,after⟩ := recTotal_split (S := heapSetting P) wf hb k
    have eq : recTotal (heapSetting P) (m.set i c) k = recTotal (heapSetting P) m k := by
      rw [after,before]; rfl
    obtain ⟨other,heap⟩ := heap_set (b2 := c) live tag lv rfl
    change ((heapSetting P).C k).books ((m.set i c).view k)
      (join (own k) (recTotal (heapSetting P) (m.set i c) k))
    rw [eq]
    by_cases e : k = 0
    · subst k; rw [heap]
      exact refreshBooks bytes (by simp [Mem.view,live,tag]) old new (h.2 0)
    · rw [other k e]; exact h.2 k

/-- If the new image decodes correctly, the abstract exchange may be
    implemented with that exact raw image, with no equality assumption on
    any other byte. The caller supplies only the field being installed. -/
theorem exchange (P : HeapParams V R) {w : World (heapSetting P)} {i : Nat}
    {b : Block V} {t d : V.Ty} {x y : V.V} (bs : Nat → AByte)
    (live : w.mem.live i = some b) (tag : b.tag = 0)
    (old : b.observe t (root i) = some x)
    (size : V.size d = V.size t) (align : V.align d = V.align t)
    (dec : V.decode d (({b with bytes := bs} : Block V).read 0 (V.size d)) (V.ghost y) = some y)
    (frame incoming outgoing : Holding (heapFamily V R))
    (flow : join (P.gst (V.ghost x)) incoming = join (P.gst (V.ghost y)) outgoing)
    (inv : Inv (heapSetting P) w)
    (own : w.own = join (Holding.single 0 (cellS t (root i) PFrac.one (some x)))
      (join incoming frame)) :
    ∃ last : Mem V, last.raw = (w.mem.set i {b with bytes := bs}).raw ∧
      observe last d (root i) = some y ∧
      Inv (heapSetting P) ⟨last,join (Holding.single 0 (cellS d (root i) PFrac.one (some y)))
        (join outgoing frame)⟩ := by
  have moved := Step.take w.mem t (root i) x b live old
  have mid := (triple_step inv (take_triple P t (root i) x) (o := join incoming frame)
    (by simpa only [moveIn,unit_left] using own)).2 _ _ moved
  simp only [moveOut] at mid
  have emptyDst := exchange_step mid (o := join (P.gst (V.ghost x)) (join incoming frame)) rfl
    (GhostCast.empty_cell (root i) size align)
  have ty : V.hasTy y d := V.decode_ty _ _ _ _ dec
  have eq : join (P.gst (V.ghost x)) (join incoming frame) =
      join (P.gst (V.ghost y)) (join outgoing frame) := by rw [← assoc,flow,assoc]
  obtain ⟨safe,post⟩ := triple_step emptyDst (init_triple P d (root i) y ty)
    (o := join outgoing frame) (congrArg (join _) eq)
  obtain ⟨reply,last,st⟩ := Classical.byContradiction safe
  have endOK := post reply last st
  cases st with
  | store _ _ _ b1 _ h1 fit _ =>
    have lv := (Mem.live_some live).2
    simp [Mem.live,Mem.set_blocks,lv] at h1
    subst b1
    simp only [moveOut,unit_left,Mem.set_set] at endOK
    let c : Block V := {b with recs := b.unrec 0 0}
    let dst : Block V := { c with bytes := c.write 0 (V.encode y), recs := ⟨0,0,d,V.ghost y⟩ :: c.kept (root i) (V.size d) 1 }
    have stored : dst.observe d (root i) = some y := observe_store fit ty rfl rfl rfl rfl
    have fresh : ({dst with bytes := bs} : Block V).observe d (root i) = some y := by
      have sz : fits ({dst with bytes := bs} : Block V) d 0 := fit
      rw [Block.observe,ite_eq_left sz]
      simp only [Block.find,dst,root,List.find?_cons,Block.isAt,beq_self_eq_true,
          Bool.and_self,ite_true]
      exact dec
    have snap : (w.mem.set i dst).live i = some dst := by
      have live' : dst.live = true := lv
      simp [Mem.live,Mem.set_blocks,live']
    have done := refresh P bs snap tag stored fresh endOK
    rw [Mem.set_set] at done
    refine ⟨_,?_,?_,done⟩
    · rw [Mem.raw_set,Mem.raw_set]
    · have live' : dst.live = true := lv
      simp only [observe,Mem.live,Mem.set_blocks,root,ite_true,live',Option.bind_some]
      exact fresh
end Repr

namespace Repr
open Proverb.Machine Proverb.Machine.Charter
namespace Table
variable {R K : Type} [DecidableEq K] (t : Table K R)
  {U : Nat → Type} [∀ n, Charter (U n)]
  (stake : R → Holding (heapFamily t.machine U))
  (cs : ∀ n, Corp t.machine (heapFamily t.machine U) (n+1))

noncomputable def params : HeapParams t.machine U where
  gst g := big ((t.code g.1).stored g.2) stake
  gst_copy g h := by
    change (t.code g.1).stored g.2 = [] at h
    rw [h,big_nil]
  Cs := cs

abbrev box (k : K) (x : (t.code k).X) : t.Val := ⟨k,x⟩

theorem stakeEq (k : K) (x : (t.code k).X) :
    (t.params stake cs).gst (t.ghost (t.box k x)) = big ((t.code k).parts x) stake :=
  congrArg (fun l => big l stake) ((t.code k).count x)

/-- The machine-level partial write. Every antecedent is an ordinary
    grant, a field image, or a typed snapshot. No invariant about the
    destination state is assumed. -/
theorem fieldWrite {l f r : Code R} (k : K) (v : Field (t.code k) l f r)
    (x : (t.code k).X) (y : f.X) (image : Image) (bytes : Fits (f.mask y) image)
    (w : World (heapSetting (t.params stake cs))) (i : Nat)
    (frame : Holding (heapFamily t.machine U))
    (inv : Inv (heapSetting (t.params stake cs)) w)
    (own : w.own = join (Holding.single 0 (cellS k (root i) PFrac.one (some (t.box k x))))
      (join (big (f.parts y) stake) frame)) :
    ∃ last : Mem t.machine,
      Raw.Step w.mem.raw (.write ⟨i,l.n⟩ image 1) .unit last.raw ∧
      observe last k (root i) = some (t.box k (edit v x y)) ∧
      Inv (heapSetting (t.params stake cs)) ⟨last,
        join (Holding.single 0 (cellS k (root i) PFrac.one (some (t.box k (edit v x y)))))
          (join (big (f.parts (v.get x).2.1) stake) frame)⟩ := by
  let P := t.params stake cs
  have book : hbooks (w.mem.view 0) (join (cellS k (root i) PFrac.one (some (t.box k x)))
      (join ((join (big (f.parts y) stake) frame) 0) (recTotal (heapSetting P) w.mem 0))) := by
    have h := inv.2 0
    change hbooks _ (join (w.own 0) (recTotal (heapSetting P) w.mem 0)) at h
    erw [own,Holding.join_apply,Holding.single_same,assoc] at h
    exact h
  obtain ⟨_,_,b,seen,fit,old⟩ := cell_at book
  obtain ⟨live,tag⟩ := view_some seen
  change b.observe k (root i) = some (t.box k x) at old
  obtain ⟨_,_,_,dec⟩ := observe_parts old
  have h : Fits ((t.code k).mask x) (b.read 0 (t.code k).n) := (t.decodes.mp dec).2.2
  obtain ⟨step,ok,_,_⟩ := editStep v x y (off := 0) live fit.1 h image bytes
  have after : t.machine.decode k ((b.poke (0+l.n) image).read 0 (t.code k).n)
      (t.ghost (t.box k (edit v x y))) = some (t.box k (edit v x y)) :=
    t.decodes.mpr ⟨rfl,rfl,ok⟩
  have flow : join (P.gst (t.ghost (t.box k x))) (big (f.parts y) stake) =
      join (P.gst (t.ghost (t.box k (edit v x y)))) (big (f.parts (v.get x).2.1) stake) := by
    obtain ⟨a,b'⟩ := partsFlow v x y
    rw [stakeEq, stakeEq, a, b']
    simp only [big_append]
    ac_rfl
  obtain ⟨last,raw,watch,done⟩ := exchange P (i := i) (t := k) (d := k) (x := t.box k x)
    (y := t.box k (edit v x y)) (b.poke (0+l.n) image).bytes live tag old rfl rfl after frame
    (big (f.parts y) stake) (big (f.parts (v.get x).2.1) stake) flow inv own
  refine ⟨last,?_,watch,done⟩
  rw [raw]
  rw [Nat.zero_add] at step
  rw [Nat.zero_add]
  exact step
end Table
end Repr
