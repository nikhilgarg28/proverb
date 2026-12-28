import Reference.Validity.YieldFacts

/-! Specialize whole public propositions at the two boundaries.
At receipt the final environment can be arbitrary. No proof
requiring that environment enters the receipt list. -/
namespace Reference.Validity.YieldPublish
open YieldFacts TupleValues
open VersionRead (Tree subst refs)

-- spec: fn.accessor.final fn.accessor.yield
inductive Time where
  | receipt | release

-- spec: fn.accessor.final fn.accessor.yield
def select (t : Time) (fs : List Fact) : List Fact :=
  match t with
  | .receipt => (divide fs).now
  | .release => (divide fs).later

-- spec: fn.accessor.final fn.accessor.yield
abbrev Published := Channel × Nat × Tree (Option Nat)

variable (w : World) (args : List Value)

-- spec: fn.accessor.final fn.accessor.yield
def phrase (f : Fact) : Published := (f.channel,f.name,subst (read w args) f.type)

-- spec: fn.accessor.final fn.accessor.yield
def emit (t : Time) (fs : List Fact) :=
  (select t fs).map (phrase w args)

-- spec: fn.accessor.final fn.accessor.yield
def Exports (t : Time) (fs : List Fact) (out : List Published) :=
  ∃ split, Partition fs split ∧
   out = (match t with | .receipt => split.now | .release => split.later).map (phrase w args)

-- spec: fn.accessor.final fn.accessor.yield
theorem emitted (t : Time) (fs : List Fact) (out : List Published) :
    emit w args t fs = out ↔ Exports w args t fs out := by
  constructor
  · rintro rfl; exact ⟨_,classified _,rfl⟩
  · rintro ⟨s,h,rfl⟩; cases (divided ..).mpr h; rfl

-- spec: fn.accessor.final fn.accessor.yield
def stage (t : Time) : Stage (List Fact) (List Published) Unit where
  valid := Exports w args t
  rejects _ _ := False
  check fs := .ok (emit w args t fs)
  accepts _ _ := by rw [Except.ok.injEq,emitted]
  errors _ _ := by simp

-- spec: fn.accessor.final fn.accessor.yield
theorem only_declared (p : Published) (t : Time) (fs : List Fact) :
    p ∈ emit w args t fs ↔
      ∃ f ∈ fs, (match t with | .receipt => ¬Late f | .release => Late f) ∧ phrase w args f = p := by
  cases t <;> simp only [emit,select,List.mem_map,immediate,deferred,and_assoc]

-- spec: fn.accessor.final fn.accessor.yield
theorem future (next : World) (h : w.initial = next.initial) (fs : List Fact) :
    emit w args .receipt fs = emit next args .receipt fs := by
  apply List.map_congr_left
  intro f m
  unfold phrase
  rw [independent f fs m w next args h]

-- Omitted promises cannot expose a private choice of initial value.
-- Two executions may otherwise differ at any such projection.
-- spec: fn.accessor.final fn.accessor.yield
theorem private_choice (other : List Value) (fs : List Fact)
    (agree : ∀ f ∈ fs, ¬ Late f → ∀ u ∈ refs f.type,
      read w args u = read w other u) :
    emit w args .receipt fs = emit w other .receipt fs := by
  apply List.map_congr_left
  intro f m
  obtain ⟨mem,early⟩ := (immediate ..).mp m
  unfold phrase
  rw [(VersionRead.agree ..).mpr (agree f mem early)]

-- spec: fn.accessor.final fn.accessor.yield values.alias.result core.check.accessor.pass core.check.release
theorem settled {A B : Type} {s : YieldPass.Source A} {o : YieldEnd.Result B}
    (release : Stage (A × Nat) B Unit)
    (ok : (YieldEnd.pipeline release m xs).check s = .ok o)
    (slot : args[i]? = some v) (received : observed v = s.content)
    (last : w.released i = o.finalValue) (c : Channel) (n : Nat) :
    phrase w args ⟨c,n,.ref ⟨.slot i,false⟩⟩ = (c,n,.ref (some o.received)) ∧
    phrase w args ⟨c,n,.ref ⟨.slot i,true⟩⟩ = (c,n,.ref (some o.finalValue)) := by
  obtain ⟨left,right⟩ := YieldEnd.at_slot release ok args i w slot received last
  simp [phrase,subst,left,right]

end Reference.Validity.YieldPublish
