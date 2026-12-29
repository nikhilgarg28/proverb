import Reference.Validity.LoanCore

/-! Relate checking the resolved shared argument to checking
a tuple of values. Explicit terms suffice in Core. In particular
the correspondence for a Core input never needs the proof search
provider to be complete or even to find a proof. -/
namespace Reference.Validity.LoanAgreement
open LoanShape LoanRead LoanCheck TupleValues TupleOperand

variable (e : Context)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
theorem by_value (ok : Checked e pre xs g r) (filled : none ∉ g.terms) :
    TupleBuild.Builds e.rules e.world id pre (fields xs) (r.values.map Input.term) r.values := by
  induction ok with
  | nil => exact .nil
  | place h _ ih | whole h _ ih => exact .cons h (ih filled)
  | @proof _ _ a _ _ _ _ w _ ih =>
    cases a with
    | none => exact (filled List.mem_cons_self).elim
    | some n =>
      obtain ⟨_,h⟩ := (supplied e).mp w
      exact .cons h (ih (fun b => filled (List.mem_cons_of_mem _ b)))
  | nested _ _ h _ _ ih => exact .cons h (ih filled)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
theorem constructed (ok : LoanCore.Valid e pre xs g vs) :
    TupleBuild.Builds e.rules e.world id pre (fields xs) (vs.map Input.term) vs :=
  by_value e ok.2 (by simp [written])

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
theorem identical (ok : (LoanCore.stage e pre xs).check g = .ok vs) :
    (TupleBuild.stage e.rules e.world pre (fields xs)).check (vs.map Input.term) =
      .ok vs := (Stage.accepts ..).mpr (constructed e ((Stage.accepts ..).mp ok))

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
theorem simultaneous (ok : LoanCore.Valid e pre xs g vs)
    (valid : TupleScope.Valid env decl (fields xs)) (len : pre.length = decl.length) :
    TupleBuild.Together e.rules e.world pre (fields xs) (vs.map Input.term) vs :=
  (TupleBuild.simultaneous e.rules e.world valid len _ _).mp (constructed e ok)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
theorem position (ok : LoanCore.Valid e pre xs g vs) {i : Nat}
    (m : (fields xs)[i]? = some x) :
    ∃ v, vs[i]? = some v ∧ Typed e (pre ++ vs.take i) x v := by
  obtain ⟨_,_,a,b,h⟩ := TupleBuild.position _ _ (constructed e ok) m
  rw [List.getElem?_map,b] at a
  cases a; exact ⟨_,b,h⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
theorem earlier (outer prior : List Value) {i : Nat} (m : outer[i]? = some v) :
    read e.world (outer ++ prior) ⟨.slot i,false⟩ = some (observed v) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp m
  exact (TupleValues.place e.world ((List.getElem?_append_left lt).trans m)).1

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
theorem nested (h : Checked e pre (.nested t ys xs) (nest q g) r) :
    ∃ c rest, 0 < places ys ∧ Checked e pre ys q c ∧
      Typed e pre (field .runtime t) (tuple e c.values) ∧
      Checked e (pre ++ [tuple e c.values]) xs g rest ∧ r = includeGroup e c rest := by
  rcases q with ⟨qs,us⟩; rcases g with ⟨ps,ts⟩
  have eq := complete e h
  simp only [nest,run,guard_success,bind_ok,pure,Except.pure,Except.ok.injEq] at eq
  obtain ⟨a,_,b,⟨⟩,v,_,w,rfl⟩ := eq
  exact ⟨_,_,a,sound e b,(verified ..).mp v,sound e w,rfl⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
theorem assembled (provider : Rechecks e) (ok : (LoanCore.pipeline e xs).check s = .ok r) :
    (TupleBuild.stage e.rules e.world [] (fields xs)).check (r.values.map Input.term) =
      .ok r.values := identical e (LoanCore.accepted e provider ok)

end Reference.Validity.LoanAgreement
