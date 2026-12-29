import Reference.Validity.LawReference

/-! Extract dependencies from a finite symbolic plan. The keys are
declaration and proof inputs, including the abstract job for each
default. The list of references comes from the body once per
declaration. A missing key is an incomplete plan, never a leaf.
This stage checks the supplied plan, independently of its synthesis. -/
namespace Reference.Validity.LawGraph
open LawTarget LawReference
open StrategyCycle (Edge Kind)

-- spec: core.check.generic-logic
structure Plan where
  context : Context
  keys : List Key
  refs : Nat → List Ref

-- spec: core.check.generic-logic
def index (p : Plan) (k : Key) := p.keys.idxOf k

-- spec: core.check.generic-logic
theorem recovered (p : Plan) (k : Key) (h : k ∈ p.keys) : p.keys[index p k]? = some k := by
  have lt := List.idxOf_lt_length_of_mem h
  exact (List.getElem?_eq_getElem lt).trans (congrArg some (List.getElem_idxOf lt))

-- spec: core.check.generic-logic
theorem separate (p : Plan) (k x : Key) (h : k ∈ p.keys) (g : x ∈ p.keys) :
    index p k = index p x ↔ k = x := by
  constructor
  · intro eq
    have a := recovered p k h
    rw [eq,recovered p x g] at a
    exact (Option.some.inj a).symm
  · exact fun eq => eq ▸ rfl

-- spec: core.check.generic-logic
def sites (p : Plan) : List (Key × Ref) :=
  p.keys.flatMap fun k => (p.refs k.decl).map (k,·)

-- spec: core.check.generic-logic
theorem present (p : Plan) (k : Key) (r : Ref) :
    (k,r) ∈ sites p ↔ k ∈ p.keys ∧ r ∈ p.refs k.decl := by
  simp [sites]

-- spec: core.check.generic-logic
def link (p : Plan) (k t : Key) (kind : Kind) : Edge :=
  ⟨index p k,index p t,kind⟩

-- spec: core.check.generic-logic
def output (p : Plan) (k : Key) : Use → Except Unit (List Edge)
  | .assumed => .ok []
  | .needs t kind =>
    if t ∈ p.keys then .ok [link p k t kind] else .error ()

-- spec: core.check.generic-logic
def emit (p : Plan) (q : Key × Ref) := use p.context q.1 q.2 >>= output p q.1

-- spec: core.check.generic-logic
def Emits (p : Plan) (q : Key × Ref) (es : List Edge) :=
  (Uses p.context q.1 q.2 .assumed ∧ es = []) ∨
  ∃ t kind, Uses p.context q.1 q.2 (.needs t kind) ∧ t ∈ p.keys ∧ es = [link p q.1 t kind]

-- spec: core.check.generic-logic
theorem emitted (p : Plan) (q : Key × Ref) (es : List Edge) :
    emit p q = .ok es ↔ Emits p q es := by
  rw [emit,bind_ok,Emits]
  constructor
  · rintro ⟨u,h,g⟩
    have uses := (used ..).mp h
    cases u with
    | assumed => exact .inl ⟨uses,(Except.ok.inj g).symm⟩
    | needs t kind =>
      rw [output,guard_success] at g
      exact .inr ⟨t,kind,uses,g.1,(Except.ok.inj g.2).symm⟩
  · rintro (⟨u,rfl⟩|⟨t,kind,u,mem,rfl⟩)
    · exact ⟨_,(used ..).mpr u,rfl⟩
    · exact ⟨_,(used ..).mpr u,by rw [output,ite_eq_left mem]⟩

-- spec: core.check.generic-logic
def build (p : Plan) : Except Unit (List Edge) := List.flatten <$> (sites p).mapM (emit p)

-- spec: core.check.generic-logic
def Builds (p : Plan) (ds : List Edge) :=
  ∃ chunks, Each (Emits p) (sites p) chunks ∧ chunks.flatten = ds

-- spec: core.check.generic-logic
theorem built (p : Plan) (ds : List Edge) : build p = .ok ds ↔ Builds p ds := by
  simp only [build,map_ok,Builds,traverse (emit p) (Emits p) (sites p) (fun q _ => emitted p q)]

-- spec: core.check.generic-logic
def stage : Stage Plan (List Edge) Unit := Stage.ofDecision build Builds built

end Reference.Validity.LawGraph
