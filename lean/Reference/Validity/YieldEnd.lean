import Reference.Validity.YieldWrites
import Reference.Validity.TupleValues

/-! The group release judgment consumes the retained hold
and this slot's final observation. Only its success supplies
the result at which final facts are instantiated. -/
namespace Reference.Validity.YieldEnd
open YieldPass YieldWrites YieldBase

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
structure Result (B : Type) where
  received : Nat
  finalValue : Nat
  restored : B

variable {A B : Type} (release : Stage (A × Nat) B Unit)

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
def finish (v : Live A) : Except Unit (Result B) :=
  (release.check (v.entry.hold,v.current)).map (Result.mk v.entry.content v.current)

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
def Settled (v : Live A) (out : Result B) :=
  out.received = v.entry.content ∧ out.finalValue = v.current ∧
  release.valid (v.entry.hold,v.current) out.restored

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
theorem settled (v : Live A) (out : Result B) :
    finish release v = .ok out ↔ Settled release v out := by
  constructor
  · rw [finish]
    cases h : release.check (v.entry.hold,v.current) with
    | error => intro bad; cases bad
    | ok b => intro eq; cases eq; exact ⟨rfl,rfl,(Stage.accepts ..).mp h⟩
  · cases out
    simp only [Settled]
    rintro ⟨rfl,rfl,h⟩
    rw [finish,(Stage.accepts ..).mpr h]; rfl

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
def stage := Stage.ofDecision (finish release) (Settled release) (settled release)

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
def pipeline (m : Loan) (xs : List Nat) :=
  ((YieldPass.stage A m).thenDo (YieldWrites.stage xs A)).thenDo (stage release)

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
theorem accepted (m : Loan) (xs : List Nat) (s : Source A) (out : Result B) :
    (pipeline release m xs).check s = .ok out ↔
      YieldOrigin.Rooted s.root m ∧ out.received = s.content ∧
      Changes (start m s) xs ⟨s,m,out.finalValue⟩ ∧
      release.valid (s.hold,out.finalValue) out.restored := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨⟨t,a,n⟩,⟨⟨s',a',n'⟩,h,c⟩,r⟩
    change Passes m s ⟨s',a',n'⟩ at h
    simp only [Passes] at h
    rcases h with ⟨ok,rfl,rfl,rfl⟩
    have eq := retained c
    simp only at eq
    obtain ⟨rfl,rfl⟩ := eq
    rcases r with ⟨h1,h2,h3⟩
    rw [h2]
    exact ⟨ok,h1,c,h3⟩
  · rintro ⟨ok,eq,c,h⟩
    exact ⟨_,⟨_,⟨ok,rfl,rfl,rfl⟩,c⟩,eq,rfl,h⟩

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
theorem latest (s : Source A) (xs : List Nat) (n : Nat) (b : B)
    (ok : YieldOrigin.Rooted s.root .exclusive) (rest : release.valid (s.hold,n) b) :
    (pipeline release .exclusive (xs ++ [n])).check s = .ok ⟨s.content,n,b⟩ :=
  (accepted ..).mpr ⟨ok,rfl,(Stage.accepts ..).mp
    (final_write (u := start .exclusive s) rfl xs n),rest⟩

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
theorem unchanged (ok : (pipeline release .shared xs).check s = .ok o) :
    xs = [] ∧ o.finalValue = s.content := by
  have h := shared ((accepted ..).mp ok).2.2.1 rfl
  exact ⟨h.1,congrArg Live.current h.2⟩

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass core.check.release
theorem deferred {u : Live A} (bad : release.rejects (u.entry.hold,u.current) ()) :
    (stage release).check u = .error () := by
  rw [Stage.errors]
  rintro ⟨_,_,_,h⟩
  exact release.exclusive h bad

-- spec: values.alias.result fn.accessor.final
theorem at_slot (ok : (pipeline release m xs).check s = .ok out)
    (pre : List TupleValues.Value) (i : Nat) (w : TupleValues.World)
    (atReceipt : pre[i]? = some v) (seen : TupleValues.observed v = s.content)
    (atEnd : w.released i = out.finalValue) :
    TupleValues.read w pre ⟨.slot i,false⟩ = some out.received ∧
    TupleValues.read w pre ⟨.slot i,true⟩ = some out.finalValue := by
  rw [((accepted ..).mp ok).2.1,← seen,← atEnd]
  exact TupleValues.place w atReceipt

end Reference.Validity.YieldEnd
