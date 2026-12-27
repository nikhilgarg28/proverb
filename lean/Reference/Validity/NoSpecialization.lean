import Proverb.GenericResolve
import Reference.Coherence
import Reference.Validity.AssociatedAdmission

/-! Implementation identity must be settled before checking obligations on
the selected implementation. Multiple occurrences matter, including two
identical declarations. -/
namespace Reference.Validity.NoSpecialization

open Proverb Proverb.Generics

-- spec: gen.impl.no-specialization
private def candidate (a : TraitApplication) (d : ImplDecl) : Option Selection :=
  (matchApplication d a).map fun m => ⟨d, m⟩

/-- A witness identifies one position. Every declaration on either side
must fail to match the same application. -/
-- spec: gen.impl.no-specialization
def Sole (ds : List ImplDecl) (a : TraitApplication) (s : Selection) : Prop :=
  ∃ before d after, ds = before ++ d :: after ∧
    (∀ x ∈ before, candidate a x = none) ∧ candidate a d = some s ∧
    (∀ x ∈ after, candidate a x = none)

-- spec: gen.impl.no-specialization
private theorem singleton (p : Program) (a : TraitApplication) (s : Selection) :
    select p a = .ok s ↔ p.impls.filterMap (candidate a) = [s] := by
  change (match p.impls.filterMap (candidate a) with
    | [v] => Except.ok v
    | [] => Except.error s!"no implementation of {a.name} matches the receiver and ordinary arguments"
    | _ => Except.error s!"ambiguous implementations of {a.name}") = .ok s ↔ _
  cases p.impls.filterMap (candidate a) with
  | nil => simp
  | cons x tail => cases tail <;> simp

-- spec: gen.impl.no-specialization
theorem selects (p : Program) (a : TraitApplication) (s : Selection) :
    select p a = .ok s ↔ Sole p.impls a s := by
  rw [singleton, List.filterMap_eq_cons_iff]
  simp only [List.filterMap_eq_nil_iff, Sole]

-- spec: gen.impl.no-specialization
def stage (a : TraitApplication) : Stage Program Selection Unit :=
  Stage.ofDecision (fun p => select p a) (fun p s => Sole p.impls a s)
    (fun p s => selects p a s)

/-- Permuting the original declarations cannot change which implementation
and substitution succeed, even if the declarations contain duplicates. -/
-- spec: gen.impl.no-specialization
theorem reorder (p q : Program) (a : TraitApplication) (s : Selection)
    (same : p.impls.Perm q.impls) : select p a = .ok s ↔ select q a = .ok s := by
  rw [singleton, singleton]
  have hits := same.filterMap (candidate a)
  constructor
  · intro h
    rw [h] at hits
    exact hits.symm.eq_singleton
  · intro h
    rw [h] at hits
    exact hits.eq_singleton

/-- Inserting two matches at arbitrary positions yields the ambiguity
diagnostic regardless of which other declarations match. -/
-- spec: gen.impl.no-specialization
theorem ambiguous (p : Program) (a : TraitApplication) (d e : ImplDecl)
    (before between after : List ImplDecl) (m n : Match)
    (decls : p.impls = before ++ d :: (between ++ e :: after))
    (left : matchApplication d a = some m) (right : matchApplication e a = some n) :
    select p a = .error s!"ambiguous implementations of {a.name}" := by
  have many : 2 ≤ (p.impls.filterMap (candidate a)).length := by
    rw [decls]
    simp [List.filterMap_append, List.filterMap_cons, candidate, left, right, List.length_append]
    <;> omega
  change (match p.impls.filterMap (candidate a) with
    | [v] => Except.ok v
    | [] => Except.error s!"no implementation of {a.name} matches the receiver and ordinary arguments"
    | _ => Except.error s!"ambiguous implementations of {a.name}") = _
  generalize p.impls.filterMap (candidate a) = hits at many ⊢
  cases hits with
  | nil => simp at many
  | cons x xs => cases xs <;> simp_all

open Reference.Types in
/-- A report contains exactly the locations with an earlier conflicting
head. An unsupported head remains visible in the separate skipped output. -/
-- spec: gen.impl.no-specialization gen.impl.coherence
theorem source (w : World) (loc : Nat × Nat) :
    loc ∈ (coherenceErrors w).1.toList ↔
      ∃ entry ∈ (implementationHeads w).1.toList.zipIdx,
        (∃ g ∈ (implementationHeads w).1.toList.take entry.2,
          g.traitId = entry.1.traitId ∧ Proverb.GenericHead.overlap g.parts entry.1.parts = true) ∧
        (entry.1.file, entry.1.node) = loc := by
  simp [coherenceErrors, List.mem_map, List.mem_filter, and_assoc]

open Proverb.CoreSpec Proverb.CoreSpec.Kernel in
-- spec: gen.impl.no-specialization core.check.trait
private theorem counted (P : CoreSpec.Kernel.Program) (ok : P.implsOk = .ok ())
    (i : CoreSpec.Kernel.Impl) (registered : i ∈ P.impls) :
    (P.impls.filter fun j => j.overlaps i).length = 1 := by
  unfold CoreSpec.Kernel.Program.implsOk at ok
  simp only [bind_ok] at ok
  obtain ⟨_, _, _, _, _, checked, _⟩ := ok
  have step := visits P.impls _ (fun x _ h => by
    obtain ⟨_, _, fail⟩ := (bind_ok _ _ _).mp h
    cases fail) checked i registered
  obtain ⟨_, body, _⟩ := (bind_ok _ _ _).mp step
  rw [observed_ok] at body
  cases found : P.traits.find? (·.name == i.trait) with
  | none => simp only [found] at body; cases body
  | some tr =>
    simp only [found] at body
    have body := (guard_success.mp body).2
    have body := (exclude_success.mp body).2
    have body := (guard_success.mp body).2
    have body := (exclude_success.mp body).2
    simpa using (exclude_success.mp body).1

open Proverb.CoreSpec Proverb.CoreSpec.Kernel in
/-- Whole-program Core admission checks every original implementation,
even when no body or associated-type projection refers to it. -/
-- spec: gen.impl.no-specialization core.check.trait
theorem admitted (P : CoreSpec.Kernel.Program) (ok : P.check = .ok ())
    (i : CoreSpec.Kernel.Impl) (registered : i ∈ P.impls) :
    (P.impls.filter fun j => j.overlaps i).length = 1 := by
  obtain ⟨Q, _, impls, _, same⟩ := AssociatedAdmission.environment P ok
  simpa only [same] using counted Q impls i (by rwa [same])

end Reference.Validity.NoSpecialization
