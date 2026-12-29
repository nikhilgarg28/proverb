import Reference.Validity.JoinValuePlan

/-! Interpret the join equation for arbitrary value carriers. The only
semantic premise is the checked jump substitution for the taken side.
The untaken content need have no particular denotation. -/
namespace Reference.Validity.JoinValueTruth
open VersionPath VersionRead JoinValue JoinValuePlan

variable {A : Type} (test : Statement → Bool) (value : Statement → A)

-- spec: elab.join.value
def Holds (e : Equation) :=
  value (.ref e.subject) = if test e.condition then value e.positive else value e.negative

variable (i : Input)

-- spec: elab.join.value
def Arrived :=
  ∃ j, (if test (read i.before i.test) then i.yes else i.no) = some j ∧
    ∀ p t, j.content p = some t → value (.ref (p,i.atJoin p)) = value t

-- spec: elab.join.value
theorem correct (atJump : Arrived test value i) (p : Place) (e : Equation)
    (given : Given i p e) : Holds test value e := by
  obtain ⟨a,yes,b,no,_,x,y,name,c⟩ := given
  obtain ⟨j,h,content⟩ := atJump
  rw [Holds,name,c]
  split
  · next t => rw [ite_eq_left t,yes,Option.some.injEq] at h; subst j; exact content _ _ x
  · next f => rw [ite_eq_right f,no,Option.some.injEq] at h; subst j; exact content _ _ y

-- spec: elab.join.value
theorem simultaneous (ps : List Place) (atJump : Arrived test value i) :
    ∀ e ∈ emit i ps, Holds test value e :=
  fun e m => correct test value i atJump _ e ((listed ..).mp m).2

-- spec: elab.join.value
theorem determines (ps : List Place) (a b : Jump) (yes : i.yes = some a) (no : i.no = some b)
    (p : Place) (m : p ∈ ps) (written : Written p a b)
    (x y : Statement) (l : a.content p = some x) (r : b.content p = some y)
    (laws : ∀ e ∈ emit i ps, Holds test value e) :
    value (.ref (p,i.atJoin p)) =
      if test (read i.before i.test) then value x else value y := by
  let e : Equation := ⟨(p,i.atJoin p),read i.before i.test,x,y⟩
  exact laws e ((listed ..).mpr ⟨m,a,yes,b,no,written,l,r,rfl,rfl⟩)

-- spec: elab.join.value
theorem carries (ps : List Place) (p : Place) (m : p ∈ ps) (e : Equation)
    (given : Given i p e) (h : ∀ e ∈ emit i ps, Holds test value e)
    (P : A → Prop) (yes : test e.condition = true → P (value e.positive))
    (no : test e.condition = false → P (value e.negative)) :
    P (value (.ref e.subject)) := by
  have mem : e ∈ emit i ps :=
    List.mem_filterMap.mpr ⟨p,m,(exact_equation ..).mpr given⟩
  rw [h e mem]
  cases c : test e.condition
  · exact no c
  · exact yes c

end Reference.Validity.JoinValueTruth
