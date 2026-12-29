import Reference.Validity.DueUse

/-! Classify a resolved expression with its intrinsic type, or the
contextual typing judgment for an expression that needs an expected
type. Only distinctions observable at a by slot are retained. A closure
is syntactically distinct from a reference to a closure. -/
namespace Reference.Validity.ByArgument
open DueUse
variable {N P : Type}

-- spec: logic.prove.strategy
inductive Position where
  | prove | operation

-- spec: logic.prove.strategy
inductive Form where
  | postfix
  | closure (annotated grouped : Bool)

-- spec: logic.prove.strategy
inductive Tag where
  | goal | optionProof | other
  deriving DecidableEq

-- spec: logic.prove.strategy
abbrev Proof := StrategyGoal.Goal → Option StoredProof.Term

-- spec: logic.prove.strategy
inductive Typed (N P : Type) where
  | proof (f : Proof)
  | contextual (f : Proof)
  | logical (args : List Tag) (result : Tag) (run : StrategyRun.Code N P)
  | other

-- spec: logic.prove.strategy
structure Input (N P : Type) where
  position : Position
  form : Form
  value : Typed N P

-- spec: logic.prove.strategy
def SyntaxOK (s : Input N P) : Prop :=
  ∀ a, s.form = .closure a false → s.position = .prove

-- spec: logic.prove.strategy
def Annotated (s : Input N P) : Prop :=
  ∀ b, s.form ≠ .closure false b

-- spec: logic.prove.strategy
def Valid (s : Input N P) (a : Argument N P) : Prop :=
  SyntaxOK s ∧ match a with
    | .proof f => s.value = .proof f ∨ s.value = .contextual f
    | .strategy code => s.value = .logical [.goal] .optionProof code ∧ Annotated s

-- spec: logic.prove.strategy
def choose (s : Input N P) : Except Unit (Argument N P) :=
  match s.position,s.form with
  | .operation,.closure _ false => .error ()
  | _,_ =>
    match s.value with
    | .proof f | .contextual f => .ok (.proof f)
    | .logical args result code =>
      if args = [.goal] ∧ result = .optionProof then
        match s.form with
        | .closure false _ => .error ()
        | _ => .ok (.strategy code)
      else .error ()
    | .other => .error ()

-- spec: logic.prove.strategy
theorem chosen (s : Input N P) (a : Argument N P) : choose s = .ok a ↔ Valid s a := by
  rcases s with ⟨pos,form,value⟩
  have form_cases : form = .postfix ∨ ∃ b c, form = .closure b c := by
    cases form with
    | «postfix» => exact .inl rfl
    | closure b c => exact .inr ⟨b,c,rfl⟩
  rcases form_cases with rfl|⟨_|_,_|_,rfl⟩ <;>
    cases pos <;> cases value <;> cases a <;>
    simp [choose,Valid,SyntaxOK,Annotated] <;>
    split <;> simp_all

-- spec: logic.prove.strategy
def stage (N P : Type) : Stage (Input N P) (Argument N P) Unit :=
  Stage.ofDecision choose Valid chosen

-- spec: logic.prove.strategy
theorem contextual (pos : Position) (f : Proof) :
    choose (N := N) (P := P) ⟨pos,.postfix,.contextual f⟩ = .ok (.proof f) := by
  cases pos <;> rfl

-- spec: logic.prove.strategy
theorem disjoint (s : Input N P) (f : Proof) (code : StrategyRun.Code N P)
    (explicit : Valid s (.proof f)) (runs : Valid s (.strategy code)) : False := by
  cases ((chosen s _).mpr explicit).symm.trans ((chosen s _).mpr runs)

end Reference.Validity.ByArgument
