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
    (same : ∀ pos ∈ positions, pos.1 = .type → read pos.2.1 = read pos.2.2) :
    headArguments .coherence read (positions.map (·.1)) (positions.map (·.2.1)) =
      headArguments .coherence read (positions.map (·.1)) (positions.map (·.2.2)) := by
  induction positions with
  | nil => rfl
  | cons pos tail ih =>
    obtain ⟨g,x,y⟩ := pos
    have rest := ih fun q mem => same q (List.mem_cons_of_mem _ mem)
    cases g with
    | type =>
      have eq : read x = read y := same (.type,x,y) List.mem_cons_self rfl
      simp [headArguments, HeadUse.keeps, rest, eq]
    | const | other | logical => simpa [headArguments, HeadUse.keeps] using rest

-- spec: gen.impl.coherence gen.impl.const
theorem array (element : Option Pattern) (x y : Unit → Option Pattern) :
    arrayHead .coherence element x = arrayHead .coherence element y := rfl


-- spec: gen.impl.coherence
private theorem argument_map {α β : Type} (use : HeadUse) (read : β → Option Pattern)
    (f : α → β) (gs : List GKind) (xs : List α) :
    headArguments use (fun x => read (f x)) gs xs = headArguments use read gs (xs.map f) := by
  induction gs generalizing xs with
  | nil => cases xs <;> rfl
  | cons g gs ih => cases xs <;> simp [headArguments, ih]

/-- Array length cannot distinguish heads even if reading the length would
fail. The element is still checked recursively. -/
-- spec: gen.impl.coherence gen.impl.const
theorem array_pattern (w : World) (elem n : Ty) :
    headPatternFor w .coherence (.array elem n) =
      (headPatternFor w .coherence elem).map (fun p => .node "array" [p]) := by
  rw [headPatternFor]
  cases headPatternFor w .coherence elem <;> rfl

/-- The actual reader for a nested nominal type uses exactly the declared
ordinary slots. Both the accepted outputs and an arity mismatch are covered
by the field judgment. -/
-- spec: gen.impl.coherence gen.impl.const
theorem nominal_fields (w : World) (name : String) (args : List Ty) (data : Adt)
    (found : w.adts[name]? = some data) (ps : List Pattern) :
    headPatternFor w .coherence (.adt name args) = some (.node name ps) ↔
      Fields (headPatternFor w .coherence) (data.generics.toList.map (·.kind)) args ps := by
  have projection := argument_map .coherence (headPatternFor w .coherence)
    (fun x : { t // t ∈ args } => x.val) (data.generics.toList.map (·.kind)) args.attach
  simp only [List.attach_map_subtype_val] at projection
  rw [headPatternFor, ← arguments]
  simp only [found]
  change ((headArguments .coherence (fun x : { t // t ∈ args } => headPatternFor w .coherence x.val)
      (data.generics.toList.map (·.kind)) args.attach).bind (fun hs => some (Pattern.node name hs))) =
      some (Pattern.node name ps) ↔ _
  rw [projection]
  cases headArguments .coherence (headPatternFor w .coherence) (data.generics.toList.map (·.kind)) args <;> simp

/-- If two declarations produce the same ordinary arguments and receiver,
erased values cannot make the later registered head escape the real
source checker. The heads may themselves contain type variables. -/
-- spec: gen.impl.coherence gen.impl.no-specialization gen.impl.const
theorem reports (w : World) (earlier later : ImplHead) (n : Nat)
    (current : (later,n) ∈ (implementationHeads w).1.toList.zipIdx)
    (prior : earlier ∈ (implementationHeads w).1.toList.take n)
    (traitEq : earlier.traitId = later.traitId)
    {α : Type} (read : α → Option Pattern) (r s : α) (receiver : read r = read s)
    (slots : List (GKind × α × α))
    (same : ∀ pos ∈ slots, pos.1 = .type → read pos.2.1 = read pos.2.2)
    (left : declarationPatterns read r (slots.map (·.1)) (slots.map (·.2.1)) = some earlier.parts)
    (right : declarationPatterns read s (slots.map (·.1)) (slots.map (·.2.2)) = some later.parts) :
    (later.file,later.node) ∈ (coherenceErrors w).1.toList := by
  unfold declarationPatterns at left right
  rw [ignored read slots same, receiver] at left
  have eq := Option.some.inj (left.symm.trans right)
  apply (HeadUnification.source_reports w _).mpr
  refine ⟨(later,n), current, ⟨earlier, prior, traitEq, ?_⟩, rfl⟩
  change HeadInstance.Common earlier.parts later.parts
  rw [eq]
  exact ⟨fun _ => .node "" [], fun _ => .node "" [], rfl⟩

/-- The registration pass enumerates all top-level occurrences in every
selected file, including files with no uses of any implementation. -/
-- spec: gen.impl.coherence
theorem site (w : World) (fi n : Nat) :
    (fi,n) ∈ topLevelSites w ↔ fi < w.files.size ∧ n ∈ (w.files[fi]!.src.nodes 0).toList := by
  simp [topLevelSites, List.mem_flatMap, List.mem_map]

-- spec: gen.impl.coherence
theorem row (w : World) (pos : Nat × Nat) (h : Option ImplHead) :
    (pos,h) ∈ implHeadRows w ↔ pos ∈ topLevelSites w ∧
      ∃ input, writtenImplHead w pos.1 pos.2 = some input ∧ resolvedImplHead w pos.1 pos.2 input = h := by
  unfold implHeadRows
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, mem, found⟩
    cases written : writtenImplHead w p.1 p.2 with
    | none => simp [written] at found
    | some input =>
      simp [written] at found
      obtain ⟨rfl, result⟩ := found
      exact ⟨mem, input, written, result⟩
  · rintro ⟨mem, input, parsed, result⟩
    exact ⟨pos, mem, by simp [parsed, result]⟩

/-- A head enters the real table exactly when some selected top-level
declaration has the requisite syntax and resolves to that head. -/
-- spec: gen.impl.coherence gen.impl.no-specialization
theorem registered (w : World) (h : ImplHead) :
    h ∈ (implementationHeads w).1.toList ↔
      ∃ fi n, fi < w.files.size ∧ n ∈ (w.files[fi]!.src.nodes 0).toList ∧
        ∃ input, writtenImplHead w fi n = some input ∧ resolvedImplHead w fi n input = some h := by
  change h ∈ (implHeadRows w).filterMap Prod.snd ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨fi,n⟩, result⟩, mem, same⟩
    change result = some h at same
    subst result
    obtain ⟨atSite, input, written, resolved⟩ := (row w (fi,n) (some h)).mp mem
    obtain ⟨file,node⟩ := (site w fi n).mp atSite
    exact ⟨fi,n,file,node,input,written,resolved⟩
  · rintro ⟨fi,n,file,node,input,written,resolved⟩
    exact ⟨((fi,n),some h), (row w (fi,n) (some h)).mpr
      ⟨(site w fi n).mpr ⟨file,node⟩,input,written,resolved⟩,rfl⟩

/-- A syntactic implementation with unresolved structure is recorded at
its source site. Inherent blocks and specification completions do not
generate an unsupported trait head merely by being top-level nodes. -/
-- spec: gen.impl.coherence gen.impl.no-specialization
theorem skipped (w : World) (fi n : Nat) :
    (fi,n) ∈ (implementationHeads w).2.toList ↔
      fi < w.files.size ∧ n ∈ (w.files[fi]!.src.nodes 0).toList ∧
        ∃ input, writtenImplHead w fi n = some input ∧ resolvedImplHead w fi n input = none := by
  change (fi,n) ∈ ((implHeadRows w).filter (fun row => row.2.isNone)).map Prod.fst ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨pos,h⟩, mem, eq⟩
    change pos = (fi,n) at eq
    subst pos
    obtain ⟨mem, no⟩ := List.mem_filter.mp mem
    cases h with
    | some _ => cases no
    | none =>
      obtain ⟨atSite, input, written, resolved⟩ := (row w (fi,n) none).mp mem
      obtain ⟨file,node⟩ := (site w fi n).mp atSite
      exact ⟨file,node,input,written,resolved⟩
  · rintro ⟨file,node,input,written,resolved⟩
    refine ⟨((fi,n),none),List.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
    exact (row w (fi,n) none).mpr ⟨(site w fi n).mpr ⟨file,node⟩,input,written,resolved⟩

/-- Equality of lists preserves multiplicity and source order. Filtering a
site can never reorder the remaining declarations or merge two equal heads. -/
-- spec: gen.impl.coherence gen.impl.no-specialization
theorem order (w : World) :
    (implementationHeads w).1.toList = (topLevelSites w).filterMap (fun pos =>
      (writtenImplHead w pos.1 pos.2).bind (resolvedImplHead w pos.1 pos.2)) := by
  unfold implementationHeads implHeadRows
  change List.filterMap Prod.snd ((topLevelSites w).filterMap _) = _
  rw [List.filterMap_filterMap]
  apply congrArg (fun f : (Nat × Nat) → Option ImplHead => (topLevelSites w).filterMap f)
  funext pos
  cases writtenImplHead w pos.1 pos.2 <;> rfl

/-- Exact structural report from the selected source files in order. At
each eligible site the receiver and ordinary arguments are read; precisely
the later occurrences with a common-instance witness are reported. -/
-- spec: gen.impl.coherence gen.impl.no-specialization
theorem source_diagnostics (w : World) (loc : Nat × Nat) :
    let heads := (topLevelSites w).filterMap fun pos =>
      (writtenImplHead w pos.1 pos.2).bind (resolvedImplHead w pos.1 pos.2)
    loc ∈ (coherenceErrors w).1.toList ↔
      ∃ entry ∈ heads.zipIdx, (∃ earlier ∈ heads.take entry.2,
        earlier.traitId = entry.1.traitId ∧ HeadInstance.Common earlier.parts entry.1.parts) ∧
        (entry.1.file,entry.1.node) = loc := by
  dsimp only
  rw [← order]
  exact HeadUnification.source_reports w loc

/-- For a structural model the actual extractor retains the nominal head
as written. Eligibility of the model at declaration admission is separate. -/
-- spec: gen.impl.coherence
theorem model_pattern (w : World) (traitName member name : String) (args : List Ty) :
    headPatternFor w .coherence (.assoc traitName member [.adt name args]) =
      if (structuralSource w (.assoc traitName member [.adt name args])).isSome then
        (headPatternFor w .coherence (.adt name args)).map fun p => .node "structural-model" [p]
      else none := by
  first
  | rw [headPatternFor.eq_def w .coherence (.assoc traitName member [.adt name args])]
  | conv => lhs; unfold headPatternFor
  change (do
    guard (structuralSource w (.assoc traitName member [.adt name args])).isSome
    return Pattern.node "structural-model" [← headPatternFor w .coherence (.adt name args)]) = _
  cases (structuralSource w (.assoc traitName member [.adt name args])).isSome <;>
    cases headPatternFor w .coherence (.adt name args) <;> rfl

/-- Wrapping both first arguments in the structural model constructor
preserves overlap, including relationships with repeated parameters in
all later arguments. -/
-- spec: gen.impl.coherence gen.impl.no-specialization
theorem model_overlap (p q : Pattern) (ps qs : List Pattern) :
    overlap (.node "structural-model" [p] :: ps) (.node "structural-model" [q] :: qs) = true ↔
      overlap (p :: ps) (q :: qs) = true := by
  simp [HeadUnification.overlap_iff, HeadInstance.Common, HeadInstance.instances, HeadInstance.instanceOf]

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
