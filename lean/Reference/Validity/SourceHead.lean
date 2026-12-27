import Reference.Validity.HeadUnification

/-! Structural coherence asks which type declaration and ordinary type
arguments can select an implementation. Logical and constant argument slots
still count for arity, but their contents are never read by this check. -/
namespace Reference.Validity.SourceHead
open Reference.Types Proverb.GenericHead

/-- A derivation consumes one supplied argument for each declared position.
Only an ordinary type slot contributes a pattern to the output. -/
-- spec: gen.impl.coherence gen.impl.const
def Fields {α : Type} (read : α → Option Pattern) : List GKind → List α → List Pattern → Prop
  | [], [], ps => ps = []
  | .type :: gs, a :: as, p :: ps => read a = some p ∧ Fields read gs as ps
  | .logical :: gs, _ :: as, ps | .const :: gs, _ :: as, ps
  | .other :: gs, _ :: as, ps => Fields read gs as ps
  | _, _, _ => False

-- spec: gen.impl.coherence gen.impl.const
theorem arguments {α : Type} (read : α → Option Pattern) (gs : List GKind)
    (xs : List α) (ps : List Pattern) :
    headArguments .coherence read gs xs = some ps ↔ Fields read gs xs ps := by
  induction gs generalizing xs ps with
  | nil =>
    cases xs <;> cases ps <;> simp [headArguments, Fields]
  | cons g gs ih =>
    cases xs with
    | nil => cases g <;> cases ps <;> simp [headArguments, Fields]
    | cons x xs =>
      cases g <;> cases ps <;>
        simp [headArguments, HeadUse.keeps, Fields, Option.bind_eq_some_iff, ih]

/-- Complete per-declaration judgment, including malformed arity, an
unreadable receiver or an unreadable ordinary slot. -/
-- spec: gen.impl.coherence gen.impl.const
theorem declaration {α : Type} (read : α → Option Pattern) (receiver : α)
    (gs : List GKind) (xs : List α) (ps : List Pattern) :
    declarationPatterns read receiver gs xs = some ps ↔
      ∃ r rs, read receiver = some r ∧ Fields read gs xs rs ∧ ps = r :: rs := by
  unfold declarationPatterns
  cases args : headArguments .coherence read gs xs with
  | none =>
    have impossible (ys : List Pattern) : ¬ Fields read gs xs ys := by
      rw [← arguments, args]; simp
    simp [impossible]
  | some ys =>
    have exactly (zs : List Pattern) : Fields read gs xs zs ↔ ys = zs := by
      rw [← arguments, args, Option.some.injEq]
    cases r : read receiver <;> simp [exactly, eq_comm]

/-- Replacing any number of constant or logical arguments has no effect
on success, failure or the resulting head. -/
-- spec: gen.impl.coherence gen.impl.const
theorem ignored {α : Type} (read : α → Option Pattern) (positions : List (GKind × α × α))
    (same : ∀ pos ∈ positions, pos.1 = .type → pos.2.1 = pos.2.2) :
    headArguments .coherence read (positions.map (·.1)) (positions.map (·.2.1)) =
      headArguments .coherence read (positions.map (·.1)) (positions.map (·.2.2)) := by
  induction positions with
  | nil => rfl
  | cons pos tail ih =>
    obtain ⟨g,x,y⟩ := pos
    have rest := ih fun q mem => same q (List.mem_cons_of_mem _ mem)
    cases g with
    | type =>
      have eq : x = y := same (.type,x,y) List.mem_cons_self rfl
      simp [headArguments, HeadUse.keeps, rest, eq]
    | const | other | logical => simpa [headArguments, HeadUse.keeps] using rest

-- spec: gen.impl.coherence gen.impl.const
theorem array (element : Option Pattern) (x y : Unit → Option Pattern) :
    arrayHead .coherence element x = arrayHead .coherence element y := rfl


-- The executable extractor must apply the mode at every nesting level.
#guard headPatternFor default .coherence (.ptr (.array .bool .unknown)) ==
  some (.node "Ptr" [.node "array" [.node "bool" []]])
#guard (headPattern default (.ptr (.array .bool .unknown))).isNone
#guard headPattern default (.array .char (.number 4)) ==
  some (.node "array" [.node "char" [], .node "number:4" []])
#guard Id.run do
  let kinds : List GKind := [.logical, .type, .const, .other]
  let data : Adt := { (default : Adt) with
    generics := (kinds.map fun k => { (default : Generic) with kind := k }).toArray }
  let w : World := { (default : World) with adts := ({} : Std.HashMap String Adt).insert "Box" data }
  let nested := Ty.adt "Box" [.unknown, .slice (.array .char .error), .unknown, .error]
  return headPatternFor w .coherence nested == some (.node "Box" [.node "slice" [.node "array" [.node "char" []]]]) &&
    (headPattern w nested).isNone && (headPatternFor w .coherence (.adt "Box" [.char])).isNone

end Reference.Validity.SourceHead
