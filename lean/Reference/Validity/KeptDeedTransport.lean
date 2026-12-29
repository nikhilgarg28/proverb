import Reference.Validity.KeptDeedCheck
import Reference.Validity.TransportCases

/-! Chapter 80 replaces the older index-hole step for typed moves.
Only the resolved written transports may change a logical argument.
Check their complete output against the kept template. Each request
carries its own kernel equality evidence. -/
namespace Reference.Validity.KeptDeedTransport
open KeptDeedTerms KeptDeedCheck KeptDeedBind VersionRead VersionPath
open TransportStep TransportPlan

variable {V : Type} (val : Statement → V) (t : Template) (v : Versions)

-- spec: logic.kept.deed logic.transport
def transfer (qs : List (Request val)) (src : Operand) : Except Unit Output :=
  match src with
  | .present a => do
    if a.head = t.head then
      let args ← requireType val qs a.indices (t.indices.map (read v))
      return ⟨none,⟨a.id,a.head,args⟩⟩
    else .error ()
  | _ => .error ()

-- spec: logic.kept.deed logic.transport
inductive Valid (qs : List (Request val)) : Operand → Output → Prop where
  | moved : a.head = t.head → Via val qs a.indices (t.indices.map (read v)) →
      Valid qs (.present a) ⟨none,update t v a.id⟩

-- spec: logic.kept.deed logic.transport perm.value
theorem transferred (qs : List (Request val)) (src : Operand) (o : Output) :
    transfer val t v qs src = .ok o ↔ Valid val t v qs src o := by
  constructor
  · cases src with
    | omitted | moved => intro h; cases h
    | present a =>
      rw [transfer,guard_success,bind_ok]
      rintro ⟨head,args,ok,out⟩
      obtain ⟨path,rfl⟩ := (required ..).mp ok
      cases out
      rw [head]
      exact .moved head path
  · intro h
    cases h with
    | moved head path =>
      rw [transfer,ite_eq_left head,bind_ok]
      refine ⟨_,(required ..).mpr ⟨path,rfl⟩,?_⟩
      rw [head]; rfl

-- spec: logic.kept.deed logic.transport
def stage (qs : List (Request val)) :=
  Stage.ofDecision (transfer val t v qs) (Valid val t v qs) (transferred val t v qs)

-- spec: logic.kept.deed logic.transport
theorem no_implicit (a : Value) :
    transfer val t v [] (.present a) = .ok ⟨none,update t v a.id⟩ ↔
      a.head = t.head ∧ a.indices = t.indices.map (read v) := by
  rw [transferred]
  constructor
  · intro h
    cases h with
    | moved h path => exact ⟨h,(unwritten ..).mp ((executed ..).mpr path)⟩
  · rintro ⟨h,ok⟩
    exact .moved h ((executed ..).mp ((unwritten ..).mpr ok))

-- spec: logic.kept.deed logic.transport logic.kept logic.version
theorem same_values (qs : List (Request val)) (a : Value)
    (ok : transfer val t v qs (.present a) = .ok o) :
    a.indices.map val = (t.indices.map (read v)).map val ∧
    o.held.indices = t.indices.map (read v) ∧ o.source = none ∧ o.held.id = a.id := by
  cases (transferred ..).mp ok with
  | moved _ path => exact ⟨(equivalent _ path).2,rfl,rfl,rfl⟩

-- spec: logic.kept.deed logic.transport
theorem no_supply (qs : List (Request val)) :
    transfer val t v qs .omitted = .error () ∧ transfer val t v qs .moved = .error () :=
  ⟨rfl,rfl⟩

end Reference.Validity.KeptDeedTransport
