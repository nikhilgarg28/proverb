/-
An exact observation can discharge a take without a total function that
decodes a universal value at a caller-supplied default.
-/
import Proverb.Machine.HeapOps

namespace Proverb.Machine
open Charter

/-- The dependent constructor used for the source record. The snapshot
    universe is strictly below the universe of the record. -/
inductive SnapshotRecord : Type 1 where
  | mk (A : Type) (value : A) (copyable : Bool)

theorem SnapshotRecord.agree {A : Type} {x y : A} {p q : Bool}
    (e : SnapshotRecord.mk A x p = SnapshotRecord.mk A y q) : x = y ∧ p = q := by
  cases e
  exact ⟨rfl,rfl⟩

variable {S : Setting} {c : Nat} {t : S.Vs.Ty} {a : Loc}
  {v : S.Vs.V} {x y : S.F.S c}

/-- Semantic obligation of the source relation. The exact observation is
    at the requested machine type, including the actual bytes. The framing
    obligation refers only to the unique cleared state. -/
def ExactTake (S : Setting) (c : Nat) (t : S.Vs.Ty) (a : Loc) (v : S.Vs.V)
    (x y : S.F.S c) : Prop :=
  ∀ (m : Mem S.Vs) rest, m.wf → (S.C c).books (m.view c) (join x rest) →
    ∃ b, m.live a.addr.blk = some b ∧ b.tag = c ∧ b.observe t a = some v ∧
      (S.C c).books ((m.set a.addr.blk { b with recs := b.unrec a.addr.off a.cell }).view c)
        (join y rest)

theorem ExactTake.triple (h : ExactTake S c t a v x y) :
    Triple S c x (.take t a) (fun _ => y) := by
  intro m rest wf books
  obtain ⟨b,live,tag,read,after⟩ := h m rest wf books
  refine ⟨fun fault => fault ⟨_,_,Step.take m t a v b live read⟩,?_⟩
  intro reply out step
  cases step with
  | take _ _ _ b' live' _ =>
    rw [live] at live'
    cases live'
    refine ⟨fun d hd => ?_,after⟩
    rw [view_set (b2 := { b with recs := b.unrec a.addr.off a.cell }) live (Mem.live_some live).2 rfl, ite_eq_right (by rw [tag]; exact Ne.symm hd)]

/-- The old value and its direct permissions, including those of foreign
    Corps, are recovered exactly. Nested contents remain in their cells. -/
theorem ExactTake.run {m : Mem S.Vs} {frame : Holding S.F}
    (h : ExactTake S c t a v x y)
    (inv : Inv S ⟨m, join (Holding.single c x) frame⟩) :
    (∃ out, Step m (.take t a) (.val v) out) ∧
    ∀ r out, Step m (.take t a) r out → r = .val v ∧
      Inv S ⟨out, join (Holding.single c y) (join (S.gst (S.Vs.ghost v)) frame)⟩ := by
  have books := inv.2 c
  simp only [Holding.join_apply, Holding.single_same] at books
  rw [assoc] at books
  obtain ⟨b,live,_,read,_⟩ := h m _ inv.1 books
  refine ⟨⟨_,Step.take m t a v b live read⟩,?_⟩
  intro r out st
  have er := take_reply (S := S) (x := v) st (by simp [observe,live,read])
  subst r
  exact ⟨rfl, (triple_step inv h.triple (o := frame) (by simp [moveIn, unit_left])).2 _ _ st⟩

/-- Observation does not consume the claim. No copyability premise is
    needed to borrow the value. -/
theorem ExactTake.readable (h : ExactTake S c t a v x y) : reads S c t x a v := by
  intro m rest wf books
  obtain ⟨b,live,tag,read,_⟩ := h m rest wf books
  exact ⟨⟨b, by simp [Mem.view,live,tag]⟩, by simp [observe,live,read]⟩

/-- A take followed by a store suffices to implement a mutable place.
    The intermediate claim y is private to the proof. Store safety at y
    excludes interference with a neighboring linear record. -/
theorem ExactTake.writable {z : S.F.S c} {new : S.Vs.V}
    (h : ExactTake S c t a v x y)
    (put : Triple S c y (.store t a new) (fun _ => z)) :
    writes S c t x a new z := by
  intro m rest wf books
  obtain ⟨liveC,seen⟩ := h.readable m rest wf books
  obtain ⟨b,live,_,read,after⟩ := h m rest wf books
  have removed := Step.take m t a v b live read
  obtain ⟨safe,post⟩ := put _ rest (removed.wf wf) after
  refine ⟨liveC,⟨v,seen⟩,?_,?_⟩
  · intro b' live' r hr hit away
    rw [live] at live'
    cases live'
    obtain ⟨_,_,store⟩ := Classical.byContradiction safe
    cases store with
    | store _ _ _ cleared _ present _ allowed =>
      have e : cleared = { b with recs := b.unrec a.addr.off a.cell } := by
        obtain ⟨_,lv⟩ := Mem.live_some live
        simp [Mem.live,Mem.set_blocks,lv] at present
        exact present.symm
      subst cleared
      exact allowed r (List.mem_filter.mpr ⟨hr,by simp [away]⟩) hit
  · rintro old m2 ⟨m1,take,store⟩
    cases take with
    | take _ _ _ b' live' _ =>
      rw [live] at live'
      cases live'
      exact (post _ _ store).2

/-- Exact take factors into the usual step triple and an observation.
    A triple alone does not specify which value is returned. -/
theorem exactTake_iff : ExactTake S c t a v x y ↔
    reads S c t x a v ∧ Triple S c x (.take t a) (fun _ => y) := by
  constructor
  · exact fun h => ⟨h.readable,h.triple⟩
  rintro ⟨read,step⟩ m rest wf books
  obtain ⟨⟨b,at_b⟩,seen⟩ := read m rest wf books
  obtain ⟨live,tag⟩ := view_some at_b
  simp only [observe,live,Option.bind_some] at seen
  exact ⟨b,live,tag,seen,(step m rest wf books).2 _ _ (Step.take m t a v b live seen) |>.2⟩

section Heap
variable {V : Values} {R : Nat → Type _} [∀ i, Charter (R i)]

theorem heap_exact (P : HeapParams V R) (ty : V.Ty) (loc : Loc) (old : V.V) :
    ExactTake (heapSetting P) 0 ty loc old (cellS ty loc PFrac.one (some old))
      (cellS ty loc PFrac.one none) := by
  refine exactTake_iff.mpr ⟨?_,take_triple P ty loc old⟩
  intro m rest wf books
  obtain ⟨_,_,b,hb,_,read⟩ := cell_at books
  obtain ⟨live,_⟩ := view_some hb
  exact ⟨⟨b,hb⟩,by simp only [observe,live,Option.bind_some]; exact read⟩

theorem heap_write (P : HeapParams V R) (ty : V.Ty) (loc : Loc) (old new : V.V)
    (ht : V.hasTy new ty) :
    writes (heapSetting P) 0 ty (cellS ty loc PFrac.one (some old)) loc new
      (cellS ty loc PFrac.one (some new)) :=
  (heap_exact P ty loc old).writable (init_triple P ty loc new ht)

end Heap
end Proverb.Machine
