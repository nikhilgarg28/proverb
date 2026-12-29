import Reference.Validity.CallbackSpecialize

/-! What the ordinary type and place judgments see. Neither a proof
nor a permission is filtered out. Each component retains its mode
and receives exactly the values at the positions its type mentions. -/
namespace Reference.Validity.CallbackUses
open SignatureRefs SignatureRows SignatureValues CallbackSpecialize
open VersionRead (refs)

-- spec: fn.closure.type fn.closure.result fn.closure.generic
theorem paired (f : Slot → Part (Option Nat)) {vs : List Nat} {xs : List Slot}
    (len : vs.length = xs.length) {i : Nat} (pos : xs[i]? = some x) :
    ∃ n, vs[i]? = some n ∧ (vs.zip (xs.map f))[i]? = some (n,f x) := by
  induction xs generalizing vs i with
  | nil => cases pos
  | cons a xs ih =>
    cases vs with
    | nil => cases len
    | cons n vs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
        cases pos; exact ⟨_,rfl,rfl⟩
      | succ i => exact ih (Nat.succ.inj len) pos

-- spec: fn.closure.generic fn.closure.type fn.closure.result
theorem argument (scope : CallbackScope.Valid c x s) (ok : Valid e s v f)
    {i : Nat} (pos : s.params[i]? = some p) :
    ∃ n, v.args[i]? = some n ∧ f.args[i]? = some (n,specialize e v.args p) := by
  obtain ⟨len,eq⟩ := (batch e scope.1 (fresh _) [] rfl _ _).mp ok.1
  rw [eq]; exact paired _ len pos

-- spec: fn.closure.result fn.closure.type
theorem returned (scope : CallbackScope.Valid c x s) (ok : Valid e s v f)
    {i : Nat} (pos : s.results[i]? = some p) :
    ∃ n, v.results[i]? = some n ∧
      f.results[i]? = some (n,specialize e (v.args ++ v.results) p) := by
  have len := (supplied e ok.1).1.trans (CallbackScope.sizes scope).1
  obtain ⟨l,eq⟩ := (batch e scope.2.2 (CallbackScope.visible c x) v.args len _ _).mp ok.2.2
  rw [eq]; exact paired _ l pos

-- spec: fn.closure.type fn.closure.generic fn.param.scope
theorem complete_input (scope : CallbackScope.Valid c x s) (ok : Valid e s v f)
    {i : Nat} (pos : s.params[i]? = some p) :
    ∀ r ∈ refs p.type, ∃ n, read e v.args r = some n := by
  apply total
  intro j m
  rw [(supplied e ok.1).1]
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp pos
  have b := before scope.1 (fresh _) pos m
  rw [Nat.zero_add] at b; exact Nat.lt_trans b lt

-- spec: fn.closure.result fn.closure.generic
theorem complete_output (scope : CallbackScope.Valid c x s) (ok : Valid e s v f)
    {i : Nat} (pos : s.results[i]? = some p) :
    ∀ r ∈ refs p.type, ∃ n, read e (v.args ++ v.results) r = some n := by
  apply total
  intro j m
  rw [List.length_append,(supplied e ok.1).1,(supplied e ok.2.2).1]
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp pos
  rcases CallbackScope.previous scope pos m with h | ⟨k,h,rfl⟩
  · exact Nat.lt_of_lt_of_le h (Nat.le_add_right ..)
  · exact Nat.add_lt_add_left (Nat.lt_trans h lt) _

-- spec: fn.closure.generic fn.closure.result
theorem chosen (scope : CallbackScope.Valid c x s)
    (a : Valid e s v f) (b : Valid e s w g)
    {i j : Nat} (pos : s.params[i]? = some p) (logical : p.kind = .logical)
    (result : s.results[j]? = some q) (uses : Root.slot i ∈ refs q.type)
    (different : v.args[i]? ≠ w.args[i]?) :
    f.args[i]? ≠ g.args[i]? ∧ f.results[j]? ≠ g.results[j]? ∧
      (f.args[i]?.map fun a => a.2.kind) = some .logical := by
  obtain ⟨n,m,h⟩ := argument scope a pos
  obtain ⟨t,k,l⟩ := argument scope b pos
  obtain ⟨_,_,r⟩ := returned scope a result
  obtain ⟨_,_,z⟩ := returned scope b result
  have left := (List.getElem?_eq_some_iff.mp m).1
  have right := (List.getElem?_eq_some_iff.mp k).1
  have ne : (v.args ++ v.results)[i]? ≠ (w.args ++ w.results)[i]? := by
    rw [List.getElem?_append_left left,List.getElem?_append_left right]
    exact different
  rw [h,l,r,z]
  refine ⟨?_,?_,congrArg some logical⟩
  · intro eq
    exact different (m.trans ((congrArg some (Prod.mk.inj (Option.some.inj eq)).1).trans k.symm))
  · intro eq; exact relevant e _ _ q uses ne (Prod.mk.inj (Option.some.inj eq)).2

end Reference.Validity.CallbackUses
