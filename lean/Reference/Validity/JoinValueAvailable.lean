import Reference.Validity.JoinValueSchedule

/-! After ownership checking, a conditional content equation exists
exactly for a written place whole at this two-way join. Both stores
supply their current terms, including on an arm without a write. -/
namespace Reference.Validity.JoinValueAvailable
open JoinValue ArrivalMerge ArrivalShape ArrivalPlan VersionPath

-- spec: elab.join.value values.open.join
def Reports (p : Place) (j : Jump) (s : Shape) :=
  (∃ t, j.content p = some t) ↔ s = .whole

-- spec: elab.join.value values.open.join
theorem both (policy : Policy) (x y : Shape) (q : Plan)
    (ok : check policy [some x,some y] = .ok q) :
    q.result = some .whole ↔ x = .whole ∧ y = .whole := by
  rw [ArrivalLaw.agrees _ _ _ ok _ (by decide)]
  simp [Same,arriving]

-- spec: elab.join.value values.open.join
theorem whole (i : Input) (p : Place) (a b : Jump)
    (yes : i.yes = some a) (no : i.no = some b)
    (policy : Policy) (x y : Shape) (q : Plan)
    (l : Reports p a x) (r : Reports p b y)
    (ok : check policy [some x,some y] = .ok q) :
    (∃ e, equation i p = some e) ↔ Written p a b ∧ q.result = some .whole := by
  rw [both _ _ _ _ ok]
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨u,hu,v,hv,w,m,n,_⟩ := (exact_equation ..).mp h
    have ea := Option.some.inj (hu.symm.trans yes)
    have eb := Option.some.inj (hv.symm.trans no)
    subst u; subst v
    exact ⟨w,l.mp ⟨_,m⟩,r.mp ⟨_,n⟩⟩
  · rintro ⟨w,hx,hy⟩
    obtain ⟨m,hm⟩ := l.mpr hx
    obtain ⟨n,hn⟩ := r.mpr hy
    exact ⟨⟨(p,i.atJoin p),VersionRead.read i.before i.test,m,n⟩,
      (exact_equation ..).mpr ⟨_,yes,_,no,w,hm,hn,rfl,rfl⟩⟩

-- spec: elab.join.value values.open.join
theorem unavailable (i : Input) (p : Place) (a b : Jump)
    (yes : i.yes = some a) (no : i.no = some b)
    (policy : Policy) (x y : Shape) (q : Plan)
    (l : Reports p a x) (r : Reports p b y)
    (ok : check policy [some x,some y] = .ok q) (lost : q.result = some .moved) :
    equation i p = none := by
  cases eq : equation i p with
  | none => rfl
  | some e =>
    have h := ((whole i p a b yes no policy x y q l r ok).mp ⟨e,eq⟩).2
    rw [lost] at h; cases h

end Reference.Validity.JoinValueAvailable
