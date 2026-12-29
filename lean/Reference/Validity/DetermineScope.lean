import Reference.Validity.DetermineSignature
import Reference.Validity.ContractVisibility

/-! Link the binding and generic projections at every contract row.
The common data are the free references in occurrence order. The
projection onto binding forgets rigid types and generic indices.
Specialization preserves all free slot identities. -/
namespace Reference.Validity.DetermineScope
open SignatureRefs SignatureRows ContractScope DetermineInputs DetermineTree
open DetermineSignature DetermineAgreement

-- spec: fn.contract.determined.gives fn.contract.scope
abbrev linked (xs : List Slot) (ts : List (Term Key)) :=
  xs.map (fun y => VersionRead.refs y.type) = ts.map refs

-- spec: fn.contract.determined.gives fn.contract.scope
def Aligned (h : Header) (o : Checked) (c : Call) :=
  linked (o.incoming.drop h.params.length) (c.needs.map shape) ∧
  linked (o.outgoing.drop h.results.length) c.gives

-- spec: fn.contract.determined.gives fn.contract.scope
structure Request where
  header : Header
  call : Call

-- spec: fn.contract.determined.gives fn.contract.scope
structure Resolved where
  scope : Checked
  signature : Output

variable (s : Scope) (proof : Holes)

-- spec: fn.contract.determined.gives fn.contract.scope
def Valid (i : Request) (out : Resolved) :=
  ContractScope.Valid s i.header out.scope ∧ Aligned i.header out.scope i.call ∧
  DetermineSignature.Valid proof i.call out.signature

-- spec: fn.contract.determined.gives fn.contract.scope
def run (i : Request) : Except Unit Resolved := do
  let o ← ContractScope.check s i.header
  if linked (o.incoming.drop i.header.params.length) (i.call.needs.map shape) ∧
      linked (o.outgoing.drop i.header.results.length) i.call.gives then
    return ⟨o,← DetermineSignature.run proof i.call⟩
  else .error ()

-- spec: fn.contract.determined.gives fn.contract.scope
theorem ran (i : Request) (out : Resolved) : run s proof i = .ok out ↔ Valid s proof i out := by
  cases out
  simp only [run,bind_ok,ContractScope.checked,guard_success,DetermineSignature.ran,
    pure,Except.pure,Except.ok.injEq,Resolved.mk.injEq,Valid,Aligned]
  constructor
  · rintro ⟨_,a,b,_,d,rfl,rfl⟩; exact ⟨a,b,d⟩
  · exact fun ⟨a,b,d⟩ => ⟨_,a,b,_,d,rfl,rfl⟩

-- spec: fn.contract.determined.gives fn.contract.scope
def stage := Stage.ofDecision (run s proof) (Valid s proof) (ran s proof)

variable {s proof} {i : Request} {out : Resolved}

-- spec: fn.contract.determined.gives fn.contract.scope
theorem unchanged {ts : List (Term Key)} {ys : List Input}
    (h : Each (DetermineSubstitute.Applies proof c) ts ys) :
    ts.map refs = ys.map refs := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons,DetermineSubstitute.references a,ih]

-- spec: fn.contract.determined.gives fn.contract.scope
theorem row {xs : List Slot} {ts : List (Term Key)} {ys : List Input}
    (link : linked (xs.drop offset) ts)
    (h : Each (DetermineSubstitute.Applies proof c) ts ys)
    (m : xs[offset+j]? = some y) :
    ∃ z, ys[j]? = some z ∧ refs z = VersionRead.refs y.type := by
  have eq := congrArg (fun us => us[j]?) (Eq.trans link (unchanged h))
  simp only [List.getElem?_map,List.getElem?_drop,m,Option.map_some] at eq
  cases e : ys[j]? with
  | none => rw [e] at eq; cases eq
  | some z => rw [e] at eq; exact ⟨_,rfl,Option.some.inj eq.symm⟩

-- spec: fn.contract.determined.gives fn.contract.scope
theorem needs (v : Valid s proof i out) (m : i.header.needs[j]? = some x) :
    ∃ z, out.signature.needs[j]? = some z ∧
      ∀ r, r ∈ refs z ↔ ∃ n ∈ VersionRead.refs x.part.type,
        after s 0 (i.header.params ++ i.header.needs.take j) n = some r := by
  obtain ⟨_,a,b⟩ := ContractVisibility.needs v.1 m
  obtain ⟨_,e,f⟩ := row v.2.1.1 v.2.2.1 a
  exact ⟨_,e,by rw [f]; exact b⟩

-- spec: fn.contract.determined.gives fn.contract.scope fn.result.named
theorem gives (v : Valid s proof i out) (m : i.header.gives[j]? = some x) :
    ∃ z, out.signature.gives[j]? = some z ∧
      ∀ r, r ∈ refs z ↔ ∃ n ∈ VersionRead.refs x.part.type,
        after (locals s i.header) (input i.header).length
          (i.header.results ++ i.header.gives.take j) n = some r := by
  obtain ⟨_,a,b⟩ := ContractVisibility.gives v.1 m
  obtain ⟨_,e,f⟩ := row v.2.1.2 v.2.2.2 a
  exact ⟨_,e,by rw [f]; exact b⟩

end Reference.Validity.DetermineScope
