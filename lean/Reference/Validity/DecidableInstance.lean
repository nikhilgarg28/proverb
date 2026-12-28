import Reference.Validity.DecidableRequest

/-! Specialization reads the generated bounds and the actual field
entries before constructing a proof-carrying comparison. -/
namespace Reference.Validity.DecidableInstance
open DerivedRelation DecidableRequest DecidableMember DecidableDerive

variable {ι : Type} {A : ι → Type}

-- spec: gen.derive.decidable-eq
structure Context (A : ι → Type) where
  header : Header ι
  visible : Site → Nat → Bool
  entries : ∀ i, Option (Entry (A i))

variable (schema : Schema ι) (obligations : Value A schema.root schema.root → Prop)

-- spec: gen.derive.decidable-eq
def Ready (ctx : Context A) :=
  Eligible ctx.header ∧
    (∀ p, Mentions schema ctx.header p → ctx.visible ctx.header.site p = true) ∧
    ∀ i, ctx.entries i ≠ none

-- spec: gen.derive.decidable-eq
def specialize (ctx : Context A) : Except Unit (Entry (Subtype obligations)) :=
  match derive schema ctx.header with
  | .error _ => .error ()
  | .ok plan =>
    if plan.params.all (ctx.visible plan.site) then
      if h : schema.root.fields.all (fun i => (ctx.entries i).isSome) then
        let entries := fun i => (ctx.entries i).get ((List.all_eq_true.mp h) i (schema.compared i))
        let e := generate entries obligations
        (CheckedDerive.stage (DecidableMember.stage _ true)).check
          (.generated,.members e.same (.proved e.decides))
      else .error ()
    else .error ()

-- spec: gen.derive.decidable-eq gen.derive.checked
theorem specializes (ctx : Context A) (e : Entry (Subtype obligations)) :
    specialize schema obligations ctx = .ok e ↔ Ready schema ctx := by
  have all : schema.root.fields.all (fun i => (ctx.entries i).isSome) = true ↔
      ∀ i, ctx.entries i ≠ none := by
    simp [List.all_eq_true,schema.compared,Option.isSome_iff_ne_none]
  unfold specialize
  split
  · rename_i failure
    have bad : ¬ Eligible ctx.header := by
      intro h
      have ok := (derived schema ctx.header _).mpr ⟨h,rfl⟩
      rw [failure] at ok
      contradiction
    simp [Ready,bad]
  · rename_i ok
    obtain ⟨eligible,rfl⟩ := (derived ..).mp ok
    split
    · rename_i present
      have sat := (required ..).mp present
      split
      · rename_i found
        refine iff_of_true ?_ ⟨eligible,sat,all.mp found⟩
        rw [DecidableDerive.installed]
        exact congrArg Except.ok (DecidableMember.unique _ _)
      · rename_i no
        simp [Ready,mt all.mpr no]
    · rename_i absent
      simp [Ready,mt (required schema ctx.header ctx.visible).mpr absent]

-- spec: gen.derive.decidable-eq
theorem missing (ctx : Context A) :
    specialize schema obligations ctx = .error () ↔ ¬ Ready schema ctx := by
  constructor
  · intro failure ready
    let entries := fun i => (ctx.entries i).get (Option.isSome_iff_ne_none.mpr (ready.2.2 i))
    have ok := (specializes schema obligations ctx (generate entries obligations)).mpr ready
    rw [failure] at ok
    contradiction
  · intro notReady
    cases h : specialize schema obligations ctx with
    | error => rfl
    | ok e => exact (notReady ((specializes ..).mp h)).elim

-- spec: gen.derive.decidable-eq
def stage : Stage (Context A) (Entry (Subtype obligations)) Unit :=
  ⟨fun ctx _ => Ready schema ctx,fun ctx _ => ¬ Ready schema ctx,
   specialize schema obligations,specializes schema obligations,fun ctx _ => missing schema obligations ctx⟩

-- spec: gen.derive.decidable-eq gen.std.decidable-eq logic.decide.decider
def evaluate (ctx : Context A) (x y : Subtype obligations) : Except Unit Bool :=
  match specialize schema obligations ctx with
  | .error _ => .error ()
  | .ok e => .ok (e.same x y)

-- spec: gen.derive.decidable-eq gen.std.decidable-eq logic.decide.decider
theorem evaluated (ctx : Context A) (x y : Subtype obligations) (b : Bool) :
    evaluate schema obligations ctx x y = .ok b ↔ Ready schema ctx ∧ (b = true ↔ x = y) := by
  unfold evaluate
  split
  · rename_i failure
    simp [(missing ..).mp failure]
  · rename_i e ok
    have ready := (specializes ..).mp ok
    rw [Except.ok.injEq, and_iff_right ready]
    exact ⟨fun eq => eq ▸ e.decides x y,
      fun same => Bool.eq_iff_iff.mpr ((e.decides x y).trans same.symm)⟩

-- spec: gen.derive.decidable-eq gen.std.decidable-eq
def comparisonStage (x y : Subtype obligations) : Stage (Context A) Bool Unit :=
  Stage.ofDecision (fun ctx => evaluate schema obligations ctx x y)
    (fun ctx b => Ready schema ctx ∧ (b = true ↔ x = y))
    (fun ctx => evaluated schema obligations ctx x y)

end Reference.Validity.DecidableInstance
