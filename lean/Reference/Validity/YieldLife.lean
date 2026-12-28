import Reference.Validity.YieldPublish

/-! Two publication events, with the restoration judgment
between them. The caller can read the first batch even when a
proposed future write trace cannot be closed. There is no way
to obtain the second batch from this trace without closing it. -/
namespace Reference.Validity.YieldLife
open YieldPass YieldFacts YieldPublish TupleValues

variable {A B : Type} (m : YieldBase.Loan) (fs : List Fact)
  (args : Nat → List Value) (receipt : World)

-- spec: values.alias.result fn.accessor.final fn.accessor.yield core.check.release
def begin (s : Source A) : Except Unit (Live A × List Published) :=
  (pass m s).map (fun v => (v,emit receipt (args v.entry.content) .receipt fs))

-- spec: values.alias.result fn.accessor.final fn.accessor.yield core.check.release
def Opens (s : Source A) (p : Live A × List Published) :=
  Passes m s p.1 ∧ Exports receipt (args s.content) .receipt fs p.2

-- spec: values.alias.result fn.accessor.final fn.accessor.yield core.check.release
theorem opened (s : Source A) (p : Live A × List Published) :
    begin m fs args receipt s = .ok p ↔ Opens m fs args receipt s p := by
  cases p with
  | mk v facts =>
    unfold begin
    simp only [Opens,← emitted,← passed]
    cases h : pass m s with
    | error => simp [Except.map]
    | ok u =>
      have a := (passed ..).mp h
      simp [Except.map,a.2.1]

-- spec: values.alias.result fn.accessor.final fn.accessor.yield core.check.release
def enter (A : Type) := Stage.ofDecision (begin (A := A) m fs args receipt)
  (Opens m fs args receipt) (opened m fs args receipt)

variable (restore : Stage (A × Nat) B Unit)
  (world : YieldEnd.Result B → World)

-- spec: values.alias.result fn.accessor.final fn.accessor.yield core.check.release
def close (v : Live A) : Except Unit (YieldEnd.Result B × List Published) :=
  (YieldEnd.finish restore v).map
    (fun o => (o,emit (world o) (args o.received) .release fs))

-- spec: values.alias.result fn.accessor.final fn.accessor.yield core.check.release
def Closes (v : Live A) (p : YieldEnd.Result B × List Published) :=
  YieldEnd.Settled restore v p.1 ∧ Exports (world p.1) (args p.1.received) .release fs p.2

-- spec: values.alias.result fn.accessor.final fn.accessor.yield core.check.release
theorem closed (v : Live A) (p : YieldEnd.Result B × List Published) :
    close fs args restore world v = .ok p ↔ Closes fs args restore world v p := by
  cases p with
  | mk o facts =>
    unfold close
    simp only [Closes,← emitted,← YieldEnd.settled]
    cases h : YieldEnd.finish restore v with
    | error => simp [Except.map]
    | ok b =>
      constructor
      · intro eq; cases eq; exact ⟨rfl,rfl⟩
      · rintro ⟨eq,a⟩; cases eq; cases a; rfl

-- spec: values.alias.result fn.accessor.final fn.accessor.yield core.check.release
def leave := Stage.ofDecision (close fs args restore world)
  (Closes fs args restore world) (closed fs args restore world)

-- spec: values.alias.result fn.accessor.final fn.accessor.yield core.check.release
theorem blocked (v : Live A) (bad : restore.rejects (v.entry.hold,v.current) ()) :
    (leave fs args restore world).check v = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok,_⟩
  exact restore.exclusive ok.2.2 bad

-- spec: values.alias.result fn.accessor.final fn.accessor.yield core.check.release
theorem observations {s : Source A} {entry : Live A} {out : YieldEnd.Result B}
    (first : (enter m fs args receipt A).check s = .ok (entry,early))
    (writes : YieldWrites.Changes entry ns v)
    (last : (leave fs args restore world).check v = .ok (out,later)) :
    out.received = s.content ∧ out.finalValue = v.current ∧
    early = emit receipt (args s.content) .receipt fs ∧
    later = emit (world out) (args s.content) .release fs := by
  obtain ⟨p,e⟩ := (Stage.accepts ..).mp first
  obtain ⟨q,l⟩ := (Stage.accepts ..).mp last
  have eq : out.received = s.content := q.1.trans
    (congrArg Source.content ((YieldWrites.retained writes).1.trans p.2.1))
  refine ⟨eq,q.2.1,((emitted ..).mpr e).symm,?_⟩
  rw [← eq]; exact ((emitted ..).mpr l).symm

end Reference.Validity.YieldLife
