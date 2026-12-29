import Reference.Validity.YieldOwned
import Reference.Validity.YieldApart

/-! Compose layout, the owned-operand effect, origin and
simultaneous availability. This boundary is before the proof of
restoration for every allowed future mutation. -/
namespace Reference.Validity.YieldReturn
open YieldColumns YieldNames YieldOwned YieldApart
open SepPair

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
structure Scope where
  names : Env
  rights : Context
  live : List Use
  proofs : SepHoles.Solver

variable (ctx : Scope)

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
def stage (ds : Layout) :=
  (((YieldColumns.stage ds).thenDo (YieldOwned.stage ctx.rights)).thenDo
    (YieldNames.stage ctx.names)).thenDo (YieldApart.stage ctx.proofs ctx.live)

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
def Valid (ds : Layout) (ps : List Piece) (v : View) :=
  Columns ds ps v ∧ Intact ctx.rights v.values ∧ Origins ctx.names v ∧
    Separate ctx.proofs ctx.live v

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def fn.accessor.mixed
theorem accepted (ds : Layout) (ps : List Piece) (v : View) :
    (stage ctx ds).check ps = .ok v ↔ Valid ctx ds ps v := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨_,⟨_,⟨_,a,b,rfl⟩,c,rfl⟩,d,rfl⟩
    exact ⟨a,b,c,d⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨_,⟨_,⟨_,a,b,rfl⟩,c,rfl⟩,d,rfl⟩

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
theorem same (ok : (stage ctx ds).check ps = .ok v) :
    (resolve ctx.names ds).check ps = .ok v := by
  obtain ⟨a,_,c,_⟩ := (accepted ..).mp ok
  exact (YieldNames.resolved ..).mpr ⟨a,c⟩

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def core.check.accessor.pass
theorem modes (ok : (stage ctx ds).check ps = .ok v) :
    v.places.map Prod.fst = ds.filterMap id ∧
    v.places.map Prod.snd = ps.filterMap extract ∧
    v.values = ps.filterMap own :=
  let p := positions ((accepted ..).mp ok).1
  ⟨p.1,p.2.1,p.2.2.1⟩

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def core.check.accessor.pass
theorem all_roots (ok : (stage ctx ds).check ps = .ok v)
    (m : p ∈ v.places) (d : YieldTrace.Depends r (origin ctx.names p.2)) :
    ∃ a, YieldBase.Supports r a :=
  YieldTrace.every d (((accepted ..).mp ok).2.2.1.2 p m)

-- spec: fn.accessor.one core.check.accessor-def core.check.hold values.alias.exclusive
theorem compatible (ok : (stage ctx ds).check ps = .ok v)
    (k : SepProof.Kernel) (checks : SepHoles.Rechecks ctx.proofs k)
    (sound : SepProof.Correct k val) :
    (uses v).Pairwise (SepSafety.Compatible val) ∧
      ∀ x ∈ uses v, ∀ y ∈ ctx.live, SepSafety.Compatible val x y :=
  safe _ _ k checks sound ((accepted ..).mp ok).2.2.2

-- spec: fn.accessor.one core.check.accessor-def
theorem disjoint (ok : (stage ctx ds).check ps = .ok v)
    (k : SepProof.Kernel) (checks : SepHoles.Rechecks ctx.proofs k)
    (sound : SepProof.Correct k val) (x y : Use)
    (pos : (x,y) ∈ SepPairs.pairs (uses v)) (ne : ¬Shared (x,y)) :
    ¬ SepFootprint.Share val x.place y.place :=
  fun overlap => ne ((SepPairs.coverage ..).mpr (compatible ctx ok k checks sound).1 _ pos overlap)

-- spec: fn.accessor.mixed core.check.accessor-def fn.accessor.origin core.check.return
theorem missing (h : Columns ds ps v) (bad : ¬Intact ctx.rights v.values) :
    (stage ctx ds).check ps = .error (.inl (.inl (.inr ()))) := by
  rw [Stage.errors]
  refine ⟨_,h,?_⟩
  rintro ⟨_,a,_⟩
  exact bad a

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
theorem invalid (h : Columns ds ps v) (ok : Intact ctx.rights v.values)
    (bad : ¬Origins ctx.names v) :
    (stage ctx ds).check ps = .error (.inl (.inr ())) := by
  rw [Stage.errors]
  refine ⟨_,⟨_,h,ok,rfl⟩,?_⟩
  rintro ⟨_,a,_⟩
  exact bad a

-- spec: fn.accessor.one core.check.accessor-def core.check.hold
theorem conflict (h : Columns ds ps v) (ok : Intact ctx.rights v.values)
    (roots : Origins ctx.names v) (bad : ¬Separate ctx.proofs ctx.live v) :
    (stage ctx ds).check ps = .error (.inr ()) := by
  rw [Stage.errors]
  refine ⟨_,⟨_,⟨_,h,ok,rfl⟩,roots,rfl⟩,?_⟩
  rintro ⟨_,a,_⟩
  exact bad a

end Reference.Validity.YieldReturn
