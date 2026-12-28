import Reference.Validity.LoanCore

/-! A trace lists the observed changes made while evaluating
the call arguments. The initial observation map plus the trace
determines a single read point for all the places. The typing
premises and outer environment are those at that call. -/
namespace Reference.Validity.LoanTime
open LoanShape LoanRead LoanCheck TupleValues

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
abbrev Store := Nat → Value

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
abbrev Write := Nat × Value

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def replace (s : Store) (w : Write) : Store := fun i => if i = w.1 then w.2 else s i

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def after (s : Store) (ws : List Write) : Store := ws.foldl replace s

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem append (s : Store) (ws more : List Write) :
    after s (ws ++ more) = after (after s ws) more := List.foldl_append

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem preserved (s : Store) (ws : List Write) (h : ∀ w ∈ ws, i ≠ w.1) :
    after s ws i = s i := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [List.forall_mem_cons] at h
    change after (replace s w) ws i = _
    rw [ih _ h.2,replace,ite_eq_right h.1]

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem last (s : Store) (before rest : List Write) (v : Value)
    (h : ∀ w ∈ rest, i ≠ w.1) :
    after s (before ++ (i,v) :: rest) i = v := by
  rw [append]
  change after (replace _ _) rest i = v
  rw [preserved _ _ h,replace,ite_eq_left rfl]

variable (e : Context)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def call (ws : List Write) : Context := {e with atCall := after e.atCall ws}

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def stage (xs : Rows) (ws : List Write) := LoanCore.pipeline (call e ws) xs

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem observed_last (before rest : List Write) (v : Value)
    (h : ∀ w ∈ rest, i ≠ w.1) :
    (call e (before ++ (i,v) :: rest)).atCall i = v := last _ _ _ _ h

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem chunks (xs : Rows) (ws more : List Write) :
    stage e xs (ws ++ more) = stage (call e ws) xs more := by
  simp only [stage,call,append]

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem agree (other : Store) (xs : Rows) (ws more : List Write)
    (same : ∀ i, after e.atCall ws i = after other more i) :
    stage e xs ws = stage {e with atCall := other} xs more := by
  simp only [stage,call,funext same]

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem head (ok : Checked e pre (.place k t xs) (one i g) r) :
    ∃ rest, r.values = e.atCall i :: rest.values ∧
      Typed e pre (field (LoanShape.data k) t) (e.atCall i) ∧
      Checked e (pre ++ [e.atCall i]) xs g rest := by
  have p := complete e ok
  simp only [one,run,bind_ok,pure,Except.pure,Except.ok.injEq] at p
  obtain ⟨⟨⟩,v,_,h,rfl⟩ := p
  exact ⟨_,rfl,(verified ..).mp v,sound e h⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem component (ok : Checked e pre (.place k t xs) (one i g) r) :
    ∃ rest, Checked e (pre ++ [e.atCall i]) xs g rest ∧
      ∀ later, TupleValues.read e.world (pre ++ [e.atCall i] ++ later)
        ⟨.slot pre.length,false⟩ = some (observed (e.atCall i)) := by
  obtain ⟨_,_,_,f⟩ := head e ok
  refine ⟨_,f,fun later => ?_⟩
  apply (TupleValues.place e.world ?_).1
  rw [List.append_assoc,List.getElem?_append_right (Nat.le_refl pre.length),Nat.sub_self]
  rfl

end Reference.Validity.LoanTime
