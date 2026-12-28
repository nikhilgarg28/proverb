import Reference.Validity.BundleEnd

/-! While a direct loan is live, independent accesses must respect the full reservation set. Writes through the borrowed names change their current contents without changing what is reserved. -/
namespace Reference.Validity.BundleLive
open BundleBorrow BundleShape LoanErase RestFrame RestAccess SepSafety
open YieldBase YieldApart

-- spec: values.place.tuple
def reservations (e : Env) (m : Loan) (t : Tree) := uses (ports e m t) ++ e.earlier

-- spec: values.place.tuple
theorem jointly (a : Lends e m xs s t) (k : SepProof.Kernel)
    (recheck : SepHoles.Rechecks e.proofs k) (sound : SepProof.Correct k v)
    (prior : e.earlier.Pairwise (Compatible v)) :
    (reservations e m t).Pairwise (Compatible v) :=
  joined _ _ k recheck sound prior a.2.2.1

-- spec: values.place.tuple
structure Live where
  env : Env
  mode : Loan
  parts : Tree
  current : Endings TupleValues.Value

-- spec: values.place.tuple
def active (u : Live) := reservations u.env u.mode u.parts

-- spec: values.place.tuple
inductive Action (v : SepFootprint.Valuation) : Live → Live → Prop where
  | external : CanUse v (active u) other → Action v u u
  | through {es : Endings TupleValues.Value} : u.mode = .exclusive → es.map Prod.fst = u.current.map Prod.fst →
      Action v u {u with current := es}

-- spec: values.place.tuple
theorem fixed (trace : Steps (Action v) u w) :
    w.env = u.env ∧ w.mode = u.mode ∧ w.parts = u.parts ∧
    (u.mode = .shared → w.current = u.current) := by
  induction trace with
  | refl => exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  | next a _ ih =>
    cases a with
    | external => exact ih
    | through ex _ =>
      exact ⟨ih.1,ih.2.1,ih.2.2.1,fun same => by cases same.symm.trans ex⟩

-- spec: values.place.tuple
theorem fixed_homes (trace : Steps (Action v) u w) :
    w.current.map Prod.fst = u.current.map Prod.fst := by
  induction trace with
  | refl => rfl
  | next a _ ih =>
    cases a with
    | external => exact ih
    | through _ h => exact ih.trans h

-- spec: values.place.tuple
theorem preserved (trace : Steps (Action v) u w) :
    active w = active u ∧ frame w.env w.mode w.parts = frame u.env u.mode u.parts := by
  obtain ⟨a,b,c,_⟩ := fixed trace
  rw [active,active,a,b,c]; exact ⟨rfl,rfl⟩

-- spec: values.place.tuple
theorem blocked (trace : Steps (Action v) u w) (i : Nat) (used : i ∈ leaves u.parts)
    (x : SepPair.Use) (both : SepFootprint.Share v x.place (u.env.binding i).path)
    (conflict : u.mode = .exclusive ∨ x.mode ≠ .read) : ¬CanUse v (active w) x := by
  rw [(preserved trace).1]
  intro ok
  have mem : (u.mode,(u.env.binding i).path) ∈ (ports u.env u.mode u.parts).places :=
    List.mem_map.mpr ⟨i,used,rfl⟩
  have pair := ok (access _) (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,rfl⟩)) both
  rcases conflict with ex | n
  · have bad : mode u.mode = .read := pair.2
    rw [ex] at bad; cases bad
  · exact n pair.1

-- spec: values.place.tuple
theorem end_at_original (trace : Steps (Action v) u w)
    (start : Lends u.env u.mode xs s u.parts)
    (finish : RestRelease.Releases types (BundleEnd.cut w.env w.mode w.parts)
      ⟨.parent,[],w.current⟩ store) :
    (BundleEnd.lend u.env u.mode types xs s).check ⟨.parent,[],w.current⟩ = .ok store := by
  rw [Stage.accepts]
  exact ⟨_,start,by rw [← (fixed trace).1,← (fixed trace).2.1,← (fixed trace).2.2.1]; exact finish⟩

end Reference.Validity.BundleLive
