import Layout

namespace Repr
open Proverb.Machine Proverb.Machine.Transport
open Charter
variable {R K : Type}

/-- The representation-change obligation on two concrete snapshots. -/
structure Maps (a b : Code R) (x : a.X) (y : b.X) : Prop where
  reads : Covers (a.mask x) (b.mask y)
  keeps : a.parts x = b.parts y

theorem Maps.size {a b : Code R} {x y} (h : Maps a b x y) : a.n = b.n := by
  simpa only [a.width, b.width] using h.reads.size

theorem Maps.refl (a : Code R) (x : a.X) : Maps a a x x := ⟨fun _ h => h,rfl⟩
theorem Maps.trans {a b c : Code R} {x y z} (h : Maps a b x y) (k : Maps b c y z) :
    Maps a c x z := ⟨fun m w => k.reads m (h.reads m w), h.keeps.trans k.keeps⟩

theorem Maps.pair {a b c d : Code R} {x y z w} (h : Maps a b x y) (k : Maps c d z w) :
    Maps (a.pair c) (b.pair d) (x,z) (y,w) :=
  ⟨h.reads.seq k.reads,by change a.parts x ++ c.parts z = b.parts y ++ d.parts w; rw [h.keeps,k.keeps]⟩

theorem pureChange (X Y : Type) (x : X) (y : Y) :
    Maps (Code.pureField (R := R) X) (Code.pureField Y) x y := ⟨fun _ h => h,rfl⟩

theorem restoreProof (a : Code R) (p : a.X → Prop) (x : a.X) (ok : p x) :
    Maps a (a.refine p) x ⟨x,ok⟩ := ⟨fun _ h => h,rfl⟩

/-- One actual type table and any legal machine alignments. The code of
    a type is independent of its possible cast partners. -/
structure Table (K R : Type) where
  code : K → Code R
  align : K → Nat
  pos : ∀ k, 0 < align k
  dvd : ∀ k, align k ∣ (code k).n

namespace Table
variable (t : Table K R)
abbrev Val := (k : K) × (t.code k).X
abbrev Ghost := (k : K) × (t.code k).G
def ghost (v : t.Val) : t.Ghost := ⟨v.1,(t.code v.1).ghost v.2⟩
def rep (k : K) (m : Image) (g : t.Ghost) (v : t.Val) : Prop :=
  v.1 = k ∧ t.ghost v = g ∧ Fits ((t.code v.1).mask v.2) m

theorem determined {k m g x y} (a : t.rep k m g x) (b : t.rep k m g y) : x = y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  obtain ⟨rfl,rfl,h⟩ := a
  obtain ⟨eq,e,w⟩ := b
  change j = i at eq
  subst j
  have same : (t.code i).ghost y = (t.code i).ghost x := eq_of_heq (Sigma.mk.inj e).2
  exact congrArg (Sigma.mk i) ((t.code i).unique _ _ m same.symm h w)

/-- A classical partial inverse in the specification. The choice is
    immaterial by determined. No search is performed by the program. -/
noncomputable def decode (k : K) (m : Image) (g : t.Ghost) : Option t.Val := by
  classical
  exact if h : ∃ v, t.rep k m g v then some h.choose else none

theorem decodes {k m g x} : t.decode k m g = some x ↔ t.rep k m g x := by
  unfold decode
  split
  · rename_i h
    exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,fun a =>
      congrArg some (t.determined h.choose_spec a)⟩
  · rename_i h
    exact ⟨fun e => (by cases e), fun e => False.elim (h ⟨_,e⟩)⟩

variable [DecidableEq K]
noncomputable def machine : Values where
  Ty := K
  V := t.Val
  G := t.Ghost
  size k := (t.code k).n
  align := t.align
  hasTy v k := v.1 = k
  encode v := sparse ((t.code v.1).mask v.2)
  ghost := t.ghost
  decode := t.decode
  copyable g := (t.code g.1).stored g.2 = []
  plain _ := none
  plain_copyable _ _ h := by cases h
  align_pos := t.pos
  align_dvd_size := t.dvd
  encode_len v k h := by subst k; simp [sparse,Code.width]
  roundtrip v k h := t.decodes.mpr ⟨h,rfl,realized _⟩
  decode_ty _ _ _ _ h := (t.decodes.mp h).1
  decode_ghost _ _ _ _ h := (t.decodes.mp h).2.1

variable (F : Family) (stake : R → Holding F) (cs : ∀ i, Corp t.machine F i)

noncomputable def world : Setting where
  Vs := t.machine
  F := F
  gst g := big ((t.code g.1).stored g.2) stake
  gst_copy g h := by
    change (t.code g.1).stored g.2 = [] at h
    rw [h,big_nil]
  C := cs

noncomputable def policy : Policy (t.world F stake cs) where
  Atom := R
  tokens _ v := (t.code v.1).parts v.2
  stake := stake
  accounts _ v _ := congrArg (fun l => big l stake) ((t.code v.1).count v.2)

/-- Both directions are useful. The surface obligation is sufficient,
    and every machine witness using this policy satisfies that obligation. -/
theorem bridge (i j : K) (x : (t.code i).X) (y : (t.code j).X) :
    Maps (t.code i) (t.code j) x y ↔
    Carries (t.policy F stake cs) i j (Sigma.mk i x) (Sigma.mk j y) := by
  constructor
  · intro h
    refine ⟨rfl,h.size.symm,?_,h.keeps⟩
    intro m dec
    exact t.decodes.mpr ⟨rfl,rfl,h.reads m (t.decodes.mp dec).2.2⟩
  · intro h
    refine ⟨?_,h.kept⟩
    intro m a
    exact (t.decodes.mp (h.image m (t.decodes.mpr ⟨rfl,rfl,a⟩))).2.2

theorem moves (i j : K) (x : (t.code i).X) (y : (t.code j).X)
    (h : Maps (t.code i) (t.code j) x y) (m : Mem t.machine) (frame : Holding F)
    (ok : Inv (t.world F stake cs) ⟨m,join (big ((t.code i).parts x) stake) frame⟩) :
    Inv (t.world F stake cs) ⟨m,join (big ((t.code j).parts y) stake) frame⟩ := by
  have c := (t.bridge F stake cs i j x y).mp h
  let p := t.policy F stake cs
  have a := p.accounts i (Sigma.mk i x) c.typed
  have b := p.accounts j (Sigma.mk j y) c.target
  have r := c.move m frame
  rw [a,b] at r
  exact r ok
end Table
end Repr
