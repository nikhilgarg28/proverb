import Reference.Validity.DecidableMember
import Reference.Validity.StructuralLibrary

/-! Primitive equality deciders and lifting visible dictionaries along
the standard library constructors. Option and Result here are logical
models, so their inputs are the payload models. -/
namespace Reference.Validity.DecidableLibrary
open DecidableMember

-- spec: gen.std.decidable-eq
def natural : Entry Nat := ⟨Nat.beq,fun _ _ => iff_of_eq Nat.beq_eq⟩

-- spec: gen.std.decidable-eq
def integer : Entry Int := ⟨fun x y => decide (x = y),fun _ _ => decide_eq_true_iff⟩

-- spec: gen.std.decidable-eq
def boolean : Entry Bool := ⟨Bool.beq,by intro a b; cases a <;> cases b <;> decide⟩

-- spec: gen.std.decidable-eq
def unit : Entry Unit := ⟨fun _ _ => true,by intro a b; cases a; cases b; exact iff_of_true rfl rfl⟩

-- spec: gen.std.decidable-eq
inductive Phantom (_ : Type) where
  | marker

-- spec: gen.std.decidable-eq
def phantom (T : Type) : Entry (Phantom T) :=
  ⟨fun _ _ => true,by intro a b; cases a; cases b; exact iff_of_true rfl rfl⟩

-- spec: gen.std.decidable-eq logic.decide.known
theorem prelude (a b : Nat) (x y : Int) (u v : Bool) :
    natural.same a b = Nat.beq a b ∧ integer.same x y = decide (x = y) ∧
    boolean.same u v = Bool.beq u v := ⟨rfl,rfl,rfl⟩

-- spec: gen.std.decidable-eq
theorem single (T : Type) (a b : Unit) (x y : Phantom T) :
    unit.same a b = true ∧ (phantom T).same x y = true := ⟨rfl,rfl⟩

variable {A B : Type}

-- spec: gen.std.decidable-eq logic.decide.known
theorem list_law (e : Entry A) : Law (StructuralLibrary.sameList e.same) := by
  intro xs ys
  induction xs generalizing ys with
  | nil => cases ys <;> simp [StructuralLibrary.sameList]
  | cons x xs ih =>
    cases ys <;> simp [StructuralLibrary.sameList, e.decides _ _, ih]

-- spec: gen.std.decidable-eq
def list (e : Entry A) : Entry (List A) :=
  ⟨StructuralLibrary.sameList e.same,list_law e⟩

-- spec: gen.std.decidable-eq logic.decide.known
def sameOption (e : Entry A) : Option A → Option A → Bool
  | none, none => true
  | some a, some b => e.same a b
  | _, _ => false

-- spec: gen.std.decidable-eq logic.decide.known
theorem option_law (e : Entry A) : Law (sameOption e) := by
  intro a b
  cases a <;> cases b <;> simp [sameOption,e.decides _ _]

-- spec: gen.std.decidable-eq
def option (e : Entry A) : Entry (Option A) := ⟨sameOption e,option_law e⟩

-- spec: gen.std.decidable-eq logic.decide.known
def sameResult (e : Entry A) (f : Entry B) : Sum A B → Sum A B → Bool
  | .inl x, .inl y => e.same x y
  | .inr x, .inr y => f.same x y
  | _, _ => false

-- spec: gen.std.decidable-eq logic.decide.known
theorem result_law (e : Entry A) (f : Entry B) : Law (sameResult e f) := by
  intro a b
  cases a <;> cases b <;> simp [sameResult,e.decides _ _,f.decides _ _]

-- spec: gen.std.decidable-eq
def result (e : Entry A) (f : Entry B) : Entry (Sum A B) :=
  ⟨sameResult e f,result_law e f⟩

-- spec: gen.std.decidable-eq
def lift (make : Entry A → Entry B) : Option (Entry A) → Except Unit (Entry B)
  | some e => .ok (make e)
  | none => .error ()

-- spec: gen.std.decidable-eq
theorem lifted (make : Entry A → Entry B) (entry : Option (Entry A)) (out : Entry B) :
    lift make entry = .ok out ↔ ∃ e, entry = some e ∧ out = make e := by
  cases entry <;> simp [lift,eq_comm]

-- spec: gen.std.decidable-eq
def unaryStage (make : Entry A → Entry B) : Stage (Option (Entry A)) (Entry B) Unit :=
  Stage.ofDecision (lift make) (fun entry out => ∃ e, entry = some e ∧ out = make e) (lifted make)

-- spec: gen.std.decidable-eq
theorem list_entry (entry : Option (Entry A)) (out : Entry (List A)) :
    (unaryStage list).check entry = .ok out ↔ ∃ e, entry = some e ∧ out = list e :=
  (unaryStage list).accepts entry out

-- spec: gen.std.decidable-eq
theorem option_entry (entry : Option (Entry A)) (out : Entry (Option A)) :
    (unaryStage option).check entry = .ok out ↔ ∃ e, entry = some e ∧ out = option e :=
  (unaryStage option).accepts entry out

-- spec: gen.std.decidable-eq
def liftResult : Option (Entry A) × Option (Entry B) → Except Unit (Entry (Sum A B))
  | (some e,some f) => .ok (result e f)
  | _ => .error ()

-- spec: gen.std.decidable-eq
theorem result_entry (entries : Option (Entry A) × Option (Entry B)) (out : Entry (Sum A B)) :
    liftResult entries = .ok out ↔ ∃ e f, entries = (some e,some f) ∧ out = result e f := by
  rcases entries with ⟨e,f⟩
  cases e <;> cases f <;> simp [liftResult,eq_comm,and_assoc]

-- spec: gen.std.decidable-eq
def resultStage (A B : Type) :
    Stage (Option (Entry A) × Option (Entry B)) (Entry (Sum A B)) Unit :=
  Stage.ofDecision liftResult
    (fun entries out => ∃ e f, entries = (some e,some f) ∧ out = result e f) result_entry

end Reference.Validity.DecidableLibrary
