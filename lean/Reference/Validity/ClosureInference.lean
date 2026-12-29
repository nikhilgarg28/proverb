import Reference.Validity.ClosureFixed

/-! The inferred type retains every written entry including nested tuples
and empty types. A fixed associated type stays unchanged. In that case
the evidence records which parts will serve the closure at invocation. -/
namespace Reference.Validity.ClosureInference
open ClosureRoute PermissionType
open ClosureFixed (Facts Supply Supplies)
open BorrowSource (Align)
open UnitOperand (Need)

-- spec: fn.closure.needs.type
inductive Packs : List Ty → Ty → Prop where
  | empty : Packs [] (.tuple [])
  | single : Packs [a] a
  | tuple : Packs (a :: b :: xs) (.tuple (a :: b :: xs))

-- spec: fn.closure.needs.type
def pack : List Ty → Ty
  | [t] => t
  | ts => .tuple ts

-- spec: fn.closure.needs.type
theorem packed (ts : List Ty) (t : Ty) : pack ts = t ↔ Packs ts t := by
  constructor
  · rintro rfl; rcases ts with _|⟨a,_|⟨b,rest⟩⟩ <;> constructor
  · intro h; cases h <;> rfl

-- spec: fn.closure.needs.type perm.tuple.parts
theorem components (ts : List Ty) :
    PermissionParts.parts (pack ts) = ts.flatMap PermissionParts.parts := by
  rcases ts with _|⟨a,_|⟨b,rest⟩⟩ <;> simp [pack,PermissionParts.parts,List.flatMap_def]

-- spec: fn.closure.needs.type
structure Definition where
  id : Nat
  type : Ty
  supply : Option Supply

-- spec: fn.closure.needs.type
inductive Defines (f : Facts) : Group → Definition → Prop where
  | inferred : Packs ts t → Defines f ⟨⟨i,m,none⟩,ts⟩ ⟨i,t,none⟩
  | fixed : Supplies f ⟨m,t,ts⟩ u → Defines f ⟨⟨i,m,some t⟩,ts⟩ ⟨i,t,some u⟩

-- spec: fn.closure.needs.type
def infer (f : Facts) : Group → Except Unit Definition
  | ⟨⟨i,_,none⟩,ts⟩ => .ok ⟨i,pack ts,none⟩
  | ⟨⟨i,m,some t⟩,ts⟩ =>
    (ClosureFixed.supply f ⟨m,t,ts⟩).map (fun u => ⟨i,t,some u⟩)

-- spec: fn.closure.needs.type
theorem inferred (f : Facts) (g : Group) (d : Definition) :
    infer f g = .ok d ↔ Defines f g d := by
  constructor
  · rcases g with ⟨⟨i,m,_|t⟩,ts⟩ <;> rw [infer]
    · intro e; cases e; exact .inferred ((packed ..).mp rfl)
    · cases h : ClosureFixed.supply _ _ <;> intro e <;> cases e
      exact .fixed ((ClosureFixed.supplied ..).mp h)
  · intro ok; cases ok with
    | inferred h => rw [infer,(packed ..).mpr h]
    | fixed h => rw [infer,(ClosureFixed.supplied ..).mpr h]; rfl

-- spec: fn.closure.needs.type
def stage (f : Facts) := Stage.ofDecision (infer f) (Defines f) (inferred f)

-- spec: fn.closure.needs.type
def Agrees (ds : List Definition) :=
  ∀ x ∈ ds, ∀ y ∈ ds, x.id = y.id → x.type = y.type

-- spec: fn.closure.needs.type
def agrees (ds : List Definition) :=
  ds.all fun x => ds.all fun y =>
    decide (x.id = y.id → PermissionNotation.code x.type = PermissionNotation.code y.type)

-- spec: fn.closure.needs.type
theorem agreement (ds : List Definition) : agrees ds = true ↔ Agrees ds := by
  simp only [agrees,List.all_eq_true,decide_eq_true_eq,Agrees]
  exact ⟨fun h x m y n a => PermissionNotation.faithful _ _ (h x m y n a),
    fun h x m y n a => congrArg _ (h x m y n a)⟩

-- spec: fn.closure.needs.type
def solve (f : Facts) (gs : List Group) : Except Unit (List Definition) :=
  match gs.mapM (infer f) with
  | .error _ => .error ()
  | .ok ds => if agrees ds then .ok ds else .error ()

-- spec: fn.closure.needs.type
def Solves (f : Facts) (gs : List Group) (ds : List Definition) :=
  Align (Defines f) gs ds ∧ Agrees ds

-- spec: fn.closure.needs.type
theorem solved (f : Facts) (gs : List Group) (ds : List Definition) :
    solve f gs = .ok ds ↔ Solves f gs ds := by
  rw [solve,Solves,← BorrowSource.aligned (inferred f)]
  cases h : gs.mapM (infer f) with
  | error => simp
  | ok out =>
    simp only
    split
    · rename_i m
      rw [Except.ok.injEq]
      exact ⟨by rintro rfl; exact ⟨rfl,(agreement ..).mp m⟩,And.left⟩
    · rename_i m
      exact iff_of_false (by intro e; cases e)
        (by rintro ⟨eq,a⟩; cases eq; exact m ((agreement ..).mpr a))

-- spec: fn.closure.needs.type
def definitions (f : Facts) := Stage.ofDecision (solve f) (Solves f) (solved f)

-- spec: fn.closure.needs.type
def pipeline (f : Facts) (slots : List Slot) :=
  (ClosureRoute.stage slots).thenDo (definitions f)

-- spec: fn.closure.needs.type fn.closure.needs.method
theorem implemented (f : Facts) (slots : List Slot) (c : ClosureOwn.Context)
    (es : List ClosureMethod.Entry) (ds : List Definition) :
    (pipeline f slots).check (ClosureMethod.others c es) = .ok ds ↔
      ∃ labels gs, Align (ClosureMethod.Classifies c) es labels ∧
        Valid slots (labels.filterMap ClosureMethod.extra) gs ∧ Solves f gs ds := by
  rw [Stage.accepts]
  change (∃ gs, Valid slots (ClosureMethod.others c es) gs ∧ Solves f gs ds) ↔ _
  simp only [← ClosureMethod.prepared]
  constructor
  · rintro ⟨gs,v,h⟩; exact ⟨_,gs,rfl,v,h⟩
  · rintro ⟨_,gs,rfl,v,h⟩; exact ⟨gs,v,h⟩

-- spec: fn.closure.needs.type
theorem fixed_type (ok : Defines f g d) (eq : g.slot.fixed = some t) :
    d.type = t ∧ ∃ u, d.supply = some u ∧ Supplies f ⟨g.slot.mode,t,g.types⟩ u := by
  cases ok with
  | inferred => cases eq
  | fixed h => cases eq; exact ⟨rfl,_,rfl,h⟩

end Reference.Validity.ClosureInference
