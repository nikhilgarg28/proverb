import Reference.Coherence
import Reference.Validity.SourceHead

/-! The declaration check for resolved const arguments in implementation
heads. A parameter identity is shared by all parts of one implementation. -/
namespace Reference.Validity.ConstHead
open Reference.Types

/-- A declaration either expects a const at a position or contains a
type whose own written arguments must be examined. -/
-- spec: gen.impl.const
inductive Field where
  | count (value : Ty)
  | nested (type : Ty)

-- spec: gen.impl.const
def fields (w : World) : Ty → List Field
  | .adt k ts =>
    let gs := ((w.adts[k]?).map (·.generics)).getD #[]
    ts.attach.zipIdx.map fun (t, i) =>
      if gs[i]?.any (·.kind == .const) then .count t.val else .nested t.val
  | .tuple ts | .assoc _ _ ts | .hidden ts _ | .trait _ ts => ts.map .nested
  | .array t n => [.nested t, .count n]
  | .slice t | .ptr t | .snap t | .lent t _ | .entry t _ | .hiddenValue t | .equal _ t => [.nested t]
  | .arrow a b => [.nested a, .nested b]
  | .fnPtr ps r _ | .any ps r => ps.map .nested ++ [.nested r]
  | _ => []

/-- Preserve both order and multiplicity. A repeated occurrence in
different components contributes two entries to the same derivation. -/
-- spec: gen.impl.const
inductive Emits (w : World) : List Field → List Ty → Prop where
  | empty : Emits w [] []
  | count : Emits w rest xs → Emits w (.count n :: rest) (n :: xs)
  | nested : Emits w (fields w t) xs → Emits w rest ys → Emits w (.nested t :: rest) (xs ++ ys)

-- spec: gen.impl.const
def readField (w : World) : Field → List Ty
  | .count n => [n]
  | .nested t => constArguments w t

-- spec: gen.impl.const
theorem layer (w : World) (t : Ty) : constArguments w t = (fields w t).flatMap (readField w) := by
  cases t
  all_goals rw [constArguments.eq_def]
  case adt k ts =>
    simp only [fields, List.flatMap_map]
    apply congrArg (fun f => List.flatMap f ts.attach.zipIdx)
    funext slot
    rcases slot with ⟨t, i⟩
    dsimp only [Function.comp_apply]
    split <;> rfl
  all_goals simp [fields, List.flatMap_map, readField]

-- spec: gen.impl.const
theorem sound (w : World) (fs : List Field) (xs : List Ty) (derivation : Emits w fs xs) :
    fs.flatMap (readField w) = xs := by
  induction derivation with
  | empty => rfl
  | count _ ih => simp [readField, ih]
  | nested _ _ inside tail => simp only [List.flatMap_cons, readField, layer w _, inside, tail]

-- spec: gen.impl.const
private theorem collect (w : World) (fs : List Field)
    (children : ∀ s, Field.nested s ∈ fs → Emits w (fields w s) (constArguments w s)) :
    Emits w fs (fs.flatMap (readField w)) := by
  induction fs with
  | nil => exact .empty
  | cons field rest ih =>
    have tail := ih (fun s member => children s (List.mem_cons_of_mem _ member))
    cases field with
    | count n => exact .count tail
    | nested t => exact .nested (children t (by simp)) tail

-- spec: gen.impl.const
theorem complete (w : World) (t : Ty) : Emits w (fields w t) (constArguments w t) := by
  rw [layer]
  apply collect
  intro s found
  exact complete w s
termination_by sizeOf t
decreasing_by
  cases t
  case adt =>
    obtain ⟨⟨v, i⟩, _, eq⟩ := List.mem_map.mp found
    dsimp only at eq
    split at eq
    · contradiction
    · cases eq
      have bound := List.sizeOf_lt_of_mem v.property
      simp_wf
      omega
  all_goals simp [fields] at found
  case arrow => rcases found with h | h <;> subst s <;> simp_wf <;> omega
  case fnPtr | any =>
    rcases found with h | h
    · have bound := List.sizeOf_lt_of_mem h; simp_wf; omega
    · subst s; simp_wf <;> omega
  all_goals first
    | (subst s; simp_wf <;> omega)
    | (have bound := List.sizeOf_lt_of_mem found; simp_wf <;> omega)

-- spec: gen.impl.const
theorem occurrences (w : World) (t : Ty) (xs : List Ty) :
    constArguments w t = xs ↔ Emits w (fields w t) xs := by
  constructor
  · rintro rfl; exact complete w t
  · intro h
    exact (layer w t).trans (sound w _ _ h)

/-- The two resolved const forms in this fragment. The literal may have
any natural value, including zero. -/
-- spec: gen.impl.const
inductive Argument where
  | parameter (id : Nat)
  | literal (value : Nat)

-- spec: gen.impl.const
def typeOf : Argument → Ty
  | .parameter n => .param n
  | .literal n => .number n

/-- A written const must name a parameter fresh for this entire head. -/
-- spec: gen.impl.const
inductive Valid : List Nat → List Argument → List Nat → Prop where
  | empty : Valid seen [] seen
  | fresh : n ∉ seen → Valid (n :: seen) xs final → Valid seen (.parameter n :: xs) final

-- spec: gen.impl.const
theorem scan (seen : List Nat) (xs : List Argument) (final : List Nat) :
    scanConsts seen (xs.map typeOf) = (final, true) ↔ Valid seen xs final := by
  induction xs generalizing seen with
  | nil =>
    simp only [List.map_nil, scanConsts, Prod.mk.injEq, and_true]
    constructor
    · rintro rfl; exact .empty
    · intro h; cases h; rfl
  | cons x xs ih =>
    cases x with
    | literal n =>
      constructor
      · simp [typeOf, scanConsts]
      · intro h; cases h
    | parameter n =>
      by_cases present : n ∈ seen
      · constructor
        · simp [typeOf, scanConsts, present]
        · intro h; cases h with | fresh absent _ => exact (absent present).elim
      · simp only [List.map_cons, typeOf, scanConsts, present, ↓reduceIte, ih]
        exact ⟨Valid.fresh present, fun h => by cases h; assumption⟩

/-- A derivation exists exactly for a sequence of distinct parameter
identities, independent of their values. The final state is also exact. -/
-- spec: gen.impl.const
theorem parameters (seen ns final : List Nat) :
    Valid seen (ns.map Argument.parameter) final ↔
      ns.Nodup ∧ (∀ n ∈ ns, n ∉ seen) ∧ final = ns.reverse ++ seen := by
  induction ns generalizing seen with
  | nil =>
    simp only [List.map_nil, List.nodup_nil, List.not_mem_nil, false_implies,
      implies_true, true_and, List.reverse_nil, List.nil_append]
    exact ⟨fun h => by cases h; rfl, fun h => h ▸ .empty⟩
  | cons n ns ih =>
    constructor
    · intro h
      cases h with
      | fresh free tail =>
        obtain ⟨unique, unused, state⟩ := (ih (n :: seen)).mp tail
        refine ⟨List.nodup_cons.mpr ⟨?_, unique⟩, ?_, ?_⟩
        · exact fun inside => unused n inside (by simp)
        · intro p m
          rcases List.mem_cons.mp m with rfl | inside
          · exact free
          · exact fun old => unused p inside (List.mem_cons_of_mem _ old)
        · simpa [List.reverse_cons, List.append_assoc] using state
    · rintro ⟨unique, unused, state⟩
      obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
      apply Valid.fresh (unused n (by simp))
      apply (ih (n :: seen)).mpr
      refine ⟨tail, ?_, by simpa [List.reverse_cons, List.append_assoc] using state⟩
      intro p inside member
      rcases List.mem_cons.mp member with rfl | old
      · exact absent inside
      · exact unused p (List.mem_cons_of_mem _ inside) old

/-- Concatenating two portions retains the discoveries made in the first
portion and stops at its first violation. -/
-- spec: gen.impl.const
theorem append (seen : List Nat) (xs ys : List Ty) :
    scanConsts seen (xs ++ ys) =
      if (scanConsts seen xs).2 then scanConsts (scanConsts seen xs).1 ys else scanConsts seen xs := by
  induction xs generalizing seen with
  | nil => simp [scanConsts]
  | cons x xs ih =>
    cases x <;> try { exact ih seen }
    case number => simp [scanConsts]
    case param n => by_cases h : n ∈ seen <;> simp [scanConsts, h, ih]

/-- No component receives a diagnostic exactly when scanning the whole
receiver and its trait arguments as a single list succeeds. -/
-- spec: gen.impl.const
theorem groups (seen : List Nat) (parts : List (Nat × List Ty)) :
    constGroupErrors seen parts = [] ↔ (scanConsts seen (parts.flatMap Prod.snd)).2 = true := by
  induction parts generalizing seen with
  | nil => simp [constGroupErrors, scanConsts]
  | cons part parts ih =>
    rcases part with ⟨pos, ts⟩
    simp only [constGroupErrors, List.flatMap_cons, append]
    cases result : scanConsts seen ts with
    | mk next ok => cases ok <;> simp [ih]

/-- On resolved const inputs the checker has an exact acceptance and
rejection judgment. No interpretation of a parameter's value is needed. -/
-- spec: gen.impl.const
def stage (seen : List Nat) : Stage (List Argument) (List Nat) Unit :=
  Stage.ofDecision (fun xs =>
    let (final, accepted) := scanConsts seen (xs.map typeOf)
    if accepted then .ok final else .error ()) (Valid seen) (by
      intro xs final
      rw [← scan]
      cases result : scanConsts seen (xs.map typeOf) with
      | mk visited ok => cases ok <;> simp)

/-- Apply the stateful judgment to the receiver and every trait argument
of a single declaration. Boundaries between the components cannot make a
previously written parameter fresh again. -/
-- spec: gen.impl.const
theorem declaration (w : World) (fi n : Nat) (args : List Argument)
    (formed : (writtenConstGroups w fi n).flatMap Prod.snd = args.map typeOf) :
    constGroupErrors [] (writtenConstGroups w fi n) = [] ↔ ∃ final, Valid [] args final := by
  rw [groups, formed]
  simp only [← scan]
  cases scanConsts [] (args.map typeOf) with
  | mk final ok => cases ok <;> simp

/-- The roots of all type occurrences in a source declaration, before
any occurrence has been classified as a const or type. -/
-- spec: gen.impl.const
def roots (w : World) (fi n : Nat) : List Field :=
  ((writtenConstRoots w fi n).flatMap Prod.snd).map .nested

-- spec: gen.impl.const
theorem root_inputs (w : World) (fi n : Nat) :
    (writtenConstGroups w fi n).flatMap Prod.snd =
      (roots w fi n).flatMap (readField w) := by
  simp [roots, writtenConstGroups, List.flatMap_map, List.flatMap_assoc, readField]

/-- Each declared const is a fresh parameter, with its occurrence
justified by a derivation starting at a written receiver or argument. -/
-- spec: gen.impl.const
def SourceValid (w : World) (fi n : Nat) : Prop :=
  ∃ (args : List Argument) (final : List Nat), Emits w (roots w fi n) (args.map typeOf) ∧ Valid [] args final

-- spec: gen.impl.const
theorem source (w : World) (fi n : Nat)
    (formed : ∃ args : List Argument, Emits w (roots w fi n) (args.map typeOf)) :
    constGroupErrors [] (writtenConstGroups w fi n) = [] ↔ SourceValid w fi n := by
  constructor
  · intro clear
    obtain ⟨args, justified⟩ := formed
    have inputs := (root_inputs w fi n).trans (sound w _ _ justified)
    obtain ⟨final, good⟩ := (declaration w fi n args inputs).mp clear
    exact ⟨args, final, justified, good⟩
  · rintro ⟨args, final, justified, good⟩
    have inputs := (root_inputs w fi n).trans (sound w _ _ justified)
    exact (declaration w fi n args inputs).mpr ⟨final, good⟩

/-- The declaration stage ranges over source positions whose const
occurrences resolved to a numeral or parameter. -/
-- spec: gen.impl.const
def sourceStage (w : World) : Stage
    { site : Nat × Nat // ∃ args : List Argument, Emits w (roots w site.1 site.2) (args.map typeOf) } Unit Unit :=
  Stage.ofDecision
    (fun site => if (constGroupErrors [] (writtenConstGroups w site.val.1 site.val.2)).isEmpty
                 then .ok () else .error ())
    (fun site _ => SourceValid w site.val.1 site.val.2) (by
      intro site u
      cases u
      rw [← source w site.val.1 site.val.2 site.property]
      cases constGroupErrors [] (writtenConstGroups w site.val.1 site.val.2) <;> simp)

-- spec: gen.impl.const
theorem array (w : World) (t n : Ty) :
    constArguments w (.array t n) = constArguments w t ++ [n] := by
  rw [constArguments.eq_def]

/-- A fixed length fails the declaration check for every element and
every prefix of the head, even if the length also occurs in another type. -/
-- spec: gen.impl.const
theorem fixed_length (w : World) (seen : List Nat) (t : Ty) (n : Nat) :
    (scanConsts seen (constArguments w (.array t (.number n)))).2 = false := by
  rw [array, append]
  cases scanConsts seen (constArguments w t) with
  | mk prior ok => cases ok <;> simp [scanConsts]

/-- An array's parameter must be fresh after the element's arguments
have been checked. Admitted lengths cannot distinguish otherwise equal
array heads in the actual coherence check. -/
-- spec: gen.impl.const gen.impl.coherence
theorem fresh_lengths (w : World) (seen : List Nat) (t : Ty) (n m : Nat) :
    ((scanConsts seen (constArguments w (.array t (.param n)))).2 = true ∧
     (scanConsts seen (constArguments w (.array t (.param m)))).2 = true ∧
     headPatternFor w .coherence (.array t (.param n)) =
       headPatternFor w .coherence (.array t (.param m))) ↔
    ∃ prior, scanConsts seen (constArguments w t) = (prior, true) ∧ n ∉ prior ∧ m ∉ prior := by
  simp only [array, append, SourceHead.array_pattern]
  cases scanConsts seen (constArguments w t) with
  | mk prior ok =>
    cases ok <;> by_cases hn : n ∈ prior <;> by_cases hm : m ∈ prior <;> simp [scanConsts, hn, hm]

/-- Exact source locations of this declaration check, before formatting
its P0295 diagnostic at the source line. -/
-- spec: gen.impl.const
theorem reported (w : World) (fi pos : Nat) :
    (fi,pos) ∈ (constHeadErrors w).toList ↔ ∃ n, (fi,n) ∈ topLevelSites w ∧
      w.files[fi]!.src.kind n = "ImplItem" ∧ w.completions.contains (fi,n) = false ∧
      pos ∈ constGroupErrors [] (writtenConstGroups w fi n) := by
  unfold constHeadErrors
  simp only [List.mem_flatMap, Prod.exists]
  constructor
  · rintro ⟨f, n, site, emitted⟩
    split at emitted
    · simp at emitted
    · rename_i included
      obtain ⟨p, err, eq⟩ := List.mem_map.mp emitted
      cases eq
      have ok : w.files[fi]!.src.kind n = "ImplItem" ∧ w.completions.contains (fi,n) = false := by
        simpa using included
      exact ⟨n, site, ok.1, ok.2, err⟩
  · rintro ⟨n, site, impl, kept, err⟩
    exact ⟨fi, n, site, by simp [impl, kept, err]⟩

end Reference.Validity.ConstHead
