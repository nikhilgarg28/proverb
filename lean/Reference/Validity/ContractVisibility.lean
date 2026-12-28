import Reference.Validity.ContractScope

/-! Exact lookup at each occurrence. The rules here constrain name
binding. Legality of duplicate declarations, the type of an operand
and the proof it supplies are independent judgments. -/
namespace Reference.Validity.ContractVisibility
open SignatureRefs SignatureRows ContractScope
open VersionRead (refs)
variable {s : Scope} {h : Header} {o : Checked}

-- spec: fn.contract.scope fn.contract.sugar fn.param.scope
theorem needs (p : Valid s h o) {j : Nat} (atRow : h.needs[j]? = some x) :
    ∃ y, o.incoming[h.params.length+j]? = some y ∧
      ∀ r, r ∈ refs y.type ↔
        ∃ n ∈ refs x.part.type, after s 0 (h.params ++ h.needs.take j) n = some r := by
  obtain ⟨ps,ns,a,b,e⟩ := p.1
  obtain ⟨y,m,g⟩ := SignatureConcat.occurrence b atRow
  rw [e,arity a,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  refine ⟨_,m,?_⟩
  rw [SignatureConcat.append,Nat.zero_add]
  exact g

-- spec: fn.contract.scope fn.result.named fn.contract.sugar
theorem gives (p : Valid s h o) {j : Nat} (atRow : h.gives[j]? = some x) :
    ∃ y, o.outgoing[h.results.length+j]? = some y ∧
      ∀ r, r ∈ refs y.type ↔ ∃ n ∈ refs x.part.type,
        after (locals s h) (input h).length (h.results ++ h.gives.take j) n = some r := by
  obtain ⟨rs,gs,a,b,e⟩ := p.2.1
  obtain ⟨y,m,g⟩ := SignatureConcat.occurrence b atRow
  rw [e,arity a,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  refine ⟨_,m,?_⟩
  rw [SignatureConcat.append]
  exact g

-- spec: fn.contract.scope fn.result.named
theorem results (p : Valid s h o) {j : Nat} (atRow : h.results[j]? = some x) :
    ∃ y, o.outgoing[j]? = some y ∧ ∀ r, r ∈ refs y.type ↔ ∃ n ∈ refs x.part.type,
      after (locals s h) (input h).length (h.results.take j) n = some r := by
  obtain ⟨rs,gs,a,_,e⟩ := p.2.1
  obtain ⟨y,m,g⟩ := SignatureConcat.occurrence a atRow
  obtain ⟨small,_⟩ := List.getElem?_eq_some_iff.mp m
  rw [e,List.getElem?_append_left small]
  exact ⟨_,m,g⟩

-- spec: fn.contract.scope fn.result.named syntax.type.tuple.dependent
theorem named (p : Valid s h o) (allNames : TupleBoundary.Labels .resultList h.results) :
    ∃ rs gs, TupleBoundary.Valid .resultList (locals s h) (input h).length
      (.components h.results) ⟨rs,promises s h⟩ ∧
      Binds (promises s h) ((input h).length+h.results.length) h.gives gs ∧ o.outgoing = rs ++ gs := by
  obtain ⟨_,_,r,g,e⟩ := p.2.1
  exact ⟨_,_,⟨_,rfl,allNames,r,rfl⟩,g,e⟩

-- spec: fn.contract.scope fn.result.named
theorem body (p : Valid s h o) (r : Root) :
    r ∈ refs o.body ↔ ∃ n ∈ refs h.body, locals s h n = some r := origins p.2.2 r

-- spec: fn.contract.scope fn.result.named
theorem no_output (p : Valid s h o) (outer : Earlier 0 s) (late : o.incoming.length ≤ k) :
    Root.slot k ∉ refs o.body := by
  intro m
  have ins := ((joined ..).mp p).1
  have lt := SignatureConcat.body_bound ins outer p.2.2 m
  rw [Nat.zero_add] at lt; exact Nat.not_lt_of_ge late lt

-- spec: fn.contract.scope
theorem unavailable (absent : s n = none) (notInput : ∀ x ∈ input h, x.name ≠ some n)
    (useSite : n ∈ refs h.body) : (ContractScope.stage s).check h = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok⟩
  obtain ⟨_,eq⟩ := (defined ..).mp ⟨_,ok.2.2⟩ n useSite
  rw [locals,fallback _ _ _ _ notInput,absent] at eq
  cases eq

-- spec: fn.contract.scope fn.param.scope
theorem inputs_only (s : Scope) (h : Header) (rs gs : List Row) :
    locals s { h with results := rs, gives := gs } = locals s h := rfl

end Reference.Validity.ContractVisibility
