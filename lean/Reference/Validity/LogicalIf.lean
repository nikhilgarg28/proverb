import Reference.Validity.DecisionFact

/-! Logical if hands the checker two branch contexts. Both have a
boolean equation. A decision also supplies a single signed fact. An
interpretation is used for the truth theorem only. -/
namespace Reference.Validity.LogicalIf
open DecisionFact

-- spec: logic.if
inductive Input where
  | boolean (condition : Guard)
  | proposition (claim : Prop)
  | other

-- spec: logic.if logic.decide.facts
structure Context where
  condition : Guard
  side : Bool
  fact : Option Fact

-- spec: logic.if logic.decide.facts
def context (g : Guard) (side : Bool) : Context := ⟨g,side,learn g (some side)⟩

-- spec: logic.if logic.decide.facts
def Valid (g : Guard) (side : Bool) (ctx : Context) : Prop :=
  ctx.condition = g ∧ ctx.side = side ∧
    ctx.fact = (statement g).map (fun p => ⟨p,side⟩)

-- spec: logic.if logic.decide.facts
theorem formed (g : Guard) (side : Bool) (ctx : Context) :
    context g side = ctx ↔ Valid g side ctx := by
  cases ctx
  cases g <;> simp [context,Valid,learn,statement,eq_comm]

-- spec: logic.if
def splitIf : Input → Except Unit (Context × Context)
  | .boolean g => .ok (context g true,context g false)
  | _ => .error ()

-- spec: logic.if logic.decide.facts
theorem branches (i : Input) (out : Context × Context) :
    splitIf i = .ok out ↔ ∃ g, i = .boolean g ∧ Valid g true out.1 ∧ Valid g false out.2 := by
  cases i <;> simp [splitIf,← formed,Prod.ext_iff]

-- spec: logic.if
theorem rejects (i : Input) :
    splitIf i = .error () ↔ (∃ p, i = .proposition p) ∨ i = .other := by
  cases i <;> simp [splitIf]
  exact ⟨_,Iff.rfl⟩

-- spec: logic.if logic.decide.facts
def stage : Stage Input (Context × Context) Unit where
  valid i out := ∃ g, i = .boolean g ∧ Valid g true out.1 ∧ Valid g false out.2
  rejects i _ := (∃ p, i = .proposition p) ∨ i = .other
  check := splitIf
  accepts := branches
  errors i _ := rejects i

-- spec: logic.if logic.decide.facts
def Context.holds (m : Interpretation) (ctx : Context) : Prop :=
  value m ctx.condition = ctx.side ∧ ∀ fact, ctx.fact = some fact → fact.holds

-- spec: logic.if logic.decide.facts
theorem correct (m : Interpretation) (g : Guard) (side : Bool) :
    (context g side).holds m ↔ value m g = side := by
  refine ⟨And.left,fun eq => ⟨eq,?_⟩⟩
  exact fun fact h => sound m g (some side) (fun _ yes => eq.trans (Option.some.inj yes)) fact h

-- spec: logic.if
theorem unique (m : Interpretation) (g : Guard) :
    ∃ side, (context g side).holds m ∧ ∀ other, (context g other).holds m → side = other :=
  ⟨value m g,(correct ..).mpr rfl,fun _ => (correct ..).mp⟩

-- spec: logic.if logic.decide.facts
def named (name : Nat) (ctx : Context) : Option (Nat × Fact) :=
  ctx.fact.map (fun f => (name,f))

-- spec: logic.if logic.decide.facts logic.classical
theorem binding (g : Guard) (p : Prop) (tag : statement g = some p) (name : Nat) (side : Bool) :
    named name (context g side) = some (name,⟨p,side⟩) ∧
    ∀ m, (context g side).holds m ↔ (Fact.mk p side).holds := by
  refine ⟨?_,fun m => (correct ..).trans (reading m g p tag side)⟩
  simp [named,context,(unsplit g p tag side).1]

-- spec: logic.if logic.decide.facts logic.classical
theorem proofs (m : Interpretation) (g : Guard) (p : Prop) (tag : statement g = some p) :
    ((context g true).holds m ↔ p) ∧ ((context g false).holds m ↔ ¬ p) :=
  ⟨(binding g p tag 0 true).2 m,(binding g p tag 0 false).2 m⟩

-- spec: logic.if logic.decide.facts
theorem eliminate {P : Prop} (m : Interpretation) (g : Guard)
    (yes : (context g true).holds m → P) (no : (context g false).holds m → P) : P := by
  cases h : value m g with
  | true => exact yes ((correct ..).mpr h)
  | false => exact no ((correct ..).mpr h)

-- spec: logic.if logic.classical
def select {R : Type} (m : Interpretation) (g : Guard) (yes no : R) : R :=
  if value m g then yes else no

-- spec: logic.if logic.classical
theorem result {R : Type} (m : Interpretation) (g : Guard) (yes no out : R) :
    select m g yes no = out ↔
      ((context g true).holds m ∧ out = yes) ∨ ((context g false).holds m ∧ out = no) := by
  simp only [correct,select]
  cases value m g <;> simp [eq_comm]

end Reference.Validity.LogicalIf
