import Reference.Check
import Reference.Validity.Equivalence
import Reference.Validity.Stage

/-! The production reference check at the required-method gate of
`memberErrors`. Its input is two concrete syntax trees. Elided examples
and traits with defaults or associated types have different rules. -/
namespace Reference.Validity.EquivalenceSource
open Reference Reference.Validity.Equivalence

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
def FnNamed (f : SFile) (n : Nat) (name : String) : Prop :=
  f.kind n = "FnItem" ∧ (f.child n "Ident").map f.text = some name

/-- These premises describe the trait declaration, independently of which
methods the implementation supplies and of the checker result. -/
-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
structure Interface where
  level : Level
  traitFile : SFile
  traitNode : Nat
  implFile : SFile
  items : Nat
  required : Nat
  listFound : traitFile.child traitNode "ItemList" = some required
  unelided : implFile.has items "Elided" = false
  methods : ∀ d ∈ traitFile.nodes required,
    traitFile.has d "Block" = false ∧ ∃ name, FnNamed traitFile d name
  signature : ∀ name, name ∈ level.signature.2.2 ↔
    ∃ d ∈ traitFile.nodes required, FnNamed traitFile d name

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
def methodName (f : SFile) (n : Nat) : Option String :=
  if f.kind n = "FnItem" then (f.child n "Ident").map f.text else none

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
theorem named_iff (f : SFile) (n : Nat) (name : String) :
    methodName f n = some name ↔ FnNamed f n name := by
  by_cases fn : f.kind n = "FnItem" <;> simp [methodName, FnNamed, fn]

/-- Construct the stage input from selected CST nodes. Failure indicates a
different interface or an elided example. Only presenceStage rejects missing
methods. The trait signature can be written in any order. -/
-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
def fromTrees? (level : Level) (t : SFile) (decl : Nat) (f : SFile) (items : Nat) : Option Interface :=
  match h : t.child decl "ItemList" with
  | none => none
  | some required =>
    let ds := (t.nodes required).toList
    if good : f.has items "Elided" = false ∧
        ds.all (fun d => !t.has d "Block" && (methodName t d).isSome) = true ∧
        (ds.filterMap (methodName t)).Perm level.signature.2.2 then
      some ⟨level, t, decl, f, items, required, h, good.1, by
        intro d mem
        have one := List.all_eq_true.mp good.2.1 d (by simpa [ds] using mem)
        obtain ⟨block, name⟩ := Bool.and_eq_true_iff.mp one
        obtain ⟨n, named⟩ := Option.isSome_iff_exists.mp name
        exact ⟨by simpa using block, n, (named_iff ..).mp named⟩, by
        intro name
        rw [← good.2.2.mem_iff, List.mem_filterMap]
        simp only [ds, Array.mem_toList_iff, named_iff]⟩
    else none

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
def Covers (i : Interface) : Prop :=
  ∀ name ∈ i.level.signature.2.2, ∃ m ∈ i.implFile.nodes i.items, FnNamed i.implFile m name

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
theorem source_members (i : Interface) :
    Types.missingMember i.traitFile i.traitNode i.implFile i.items = false ↔ Covers i := by
  let t := i.traitFile
  let f := i.implFile
  let has (m : Nat) (name : String) := f.kind m == "FnItem" && (f.child m "Ident").map f.text == some name
  suffices scan : Types.missingMember t i.traitNode f i.items = false ↔
      ∀ d ∈ t.nodes i.required, ∀ name, FnNamed t d name →
        ∃ m ∈ f.nodes i.items, FnNamed f m name by
    constructor
    · intro done name required
      obtain ⟨d, mem, named⟩ := (i.signature name).mp required
      exact scan.mp done d mem name named
    · intro covered
      exact scan.mpr (fun d mem name named => covered name ((i.signature name).mpr ⟨d, mem, named⟩))
  have methods : ∀ d ∈ t.nodes i.required, t.has d "Block" = false ∧ ∃ name, FnNamed t d name := i.methods
  unfold Types.missingMember
  simp only [show f.has i.items "Elided" = false from i.unelided,
    show t.child i.traitNode "ItemList" = some i.required from i.listFound, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.forIn_toList]
  simp only [← Array.mem_toList_iff] at methods ⊢
  generalize hx : (t.nodes i.required).toList = xs at methods ⊢
  clear hx
  induction xs with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨block, name, kind, named⟩ := methods d (by simp)
    have next := ih (fun e mem => methods e (List.mem_cons_of_mem _ mem))
    have found : ((f.nodes i.items).find? (has · name)).isSome = true ↔
        ∃ m ∈ f.nodes i.items, FnNamed f m name := by
      simp [has, FnNamed, Array.find?_isSome]
    have head : (∀ other, FnNamed t d other → ∃ m ∈ (f.nodes i.items).toList, FnNamed f m other) ↔
        ∃ m ∈ f.nodes i.items, FnNamed f m name := by
      constructor
      · intro all; simpa using all name ⟨kind, named⟩
      · intro one other ⟨_, atName⟩
        have eq := Option.some.inj (named.symm.trans atName)
        simpa [← eq] using one
    simp only [List.forall_mem_cons, head]
    cases selected : (f.nodes i.items).find? (has · name) with
    | none =>
      have no : ¬ ∃ m ∈ f.nodes i.items, FnNamed f m name := fun yes => by
        simpa [selected] using found.mpr yes
      unfold has at selected
      simp only [List.forIn_cons, kind, named, block, selected, bne_self_eq_false, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.not_false, Bool.and_true,
        Option.isNone_none, no, false_and, pure_bind]
      decide
    | some m =>
      have yes := found.mp (by simp [selected])
      unfold has at selected
      simpa only [List.forIn_cons, kind, named, block, selected, bne_self_eq_false, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.not_false, Bool.and_true,
        Option.isNone_some, pure_bind, yes, true_and] using next

/-- The diagnostic at this gate in memberErrors is P0225. -/
-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
def presenceStage : Stage Interface Unit Unit :=
  Stage.ofDecision
    (fun i => if Types.missingMember i.traitFile i.traitNode i.implFile i.items then .error () else .ok ())
    (fun i _ => Covers i) (by
      intro i o
      cases o
      rw [← source_members]
      cases Types.missingMember i.traitFile i.traitNode i.implFile i.items <;> simp)

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
theorem missing_name (i : Interface) : presenceStage.check i = .error () ↔
    ∃ name ∈ i.level.signature.2.2, ¬ ∃ m ∈ i.implFile.nodes i.items, FnNamed i.implFile m name := by
  rw [presenceStage.errors]
  change (¬ ∃ _ : Unit, Covers i) ↔ _
  classical
  simp [Covers]

end Reference.Validity.EquivalenceSource
