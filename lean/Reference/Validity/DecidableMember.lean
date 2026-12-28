import Reference.Validity.DeciderSignature
import Reference.Validity.Equivalence

/-! The two typed members of std::logical::DecidableEq. Logical
supertrait evidence and proof checking are explicit inputs. A visible
entry or bound is required even when the type has mathematical equality. -/
namespace Reference.Validity.DecidableMember
open Reference.Validity.Equivalence DecisionFact

variable {A : Type}

-- spec: gen.std.decidable-eq
def Law (same : A → A → Bool) := ∀ a b, same a b = true ↔ a = b

-- spec: gen.std.decidable-eq
structure Entry (A : Type) where
  same : A → A → Bool
  decides : Law same

-- spec: gen.std.decidable-eq
inductive Declaration (A : Type) where
  | missingSame
  | invalidSame
  | members (same : A → A → Bool) (decides : Body (Law same))

-- spec: gen.std.decidable-eq
def install (logical : Bool) : Declaration A → Except Unit (Entry A)
  | .members f (.proved proof) => if logical then .ok ⟨f,proof⟩ else .error ()
  | _ => .error ()

-- spec: gen.std.decidable-eq
theorem installed (logical : Bool) (d : Declaration A) (e : Entry A) :
    install logical d = .ok e ↔ logical = true ∧ d = .members e.same (.proved e.decides) := by
  cases e
  cases d with
  | members f body => cases body <;> cases logical <;> simp [install] <;> rintro rfl <;> simp
  | _ => simp [install]

-- spec: gen.std.decidable-eq
def stage (A : Type) (logical : Bool) : Stage (Declaration A) (Entry A) Unit :=
  Stage.ofDecision (install logical)
    (fun d e => logical = true ∧ d = .members e.same (.proved e.decides)) (installed logical)

-- spec: gen.std.decidable-eq
theorem possible (logical : Bool) (f : A → A → Bool) :
    (∃ body e, install logical (.members f body) = .ok e) ↔ logical = true ∧ Law f := by
  constructor
  · rintro ⟨body,e,h⟩
    obtain ⟨parent,eq⟩ := (installed ..).mp h
    have fs : f = e.same := (Declaration.members.inj eq).1
    exact ⟨parent,fs.symm ▸ e.decides⟩
  · exact fun ⟨h,p⟩ => ⟨.proved p,⟨f,p⟩,(installed ..).mpr ⟨h,rfl⟩⟩

-- spec: gen.std.decidable-eq logic.eq
theorem unique (e f : Entry A) : e = f := by
  have same : e.same = f.same := funext fun a => funext fun b =>
    Bool.eq_iff_iff.mpr ((e.decides a b).trans (f.decides a b).symm)
  cases e; cases f; cases same; rfl

-- spec: gen.std.decidable-eq logic.decide.computes
def submit (logical : Bool) (s : DeciderSignature.Signature n) (d : Declaration A) :
    Except Unit (Entry A) :=
  match DeciderSignature.admit s with
  | .ok _ => install logical d
  | .error _ => .error ()

-- spec: gen.std.decidable-eq logic.decide.computes
theorem submitted (logical : Bool) (g : DeciderReach.Graph n) (i : Fin n)
    (d : Declaration A) (e : Entry A) :
    submit logical (DeciderSignature.summarize g i) d = .ok e ↔
      (¬ DeciderReach.Reaches g .classical i ∧ ¬ DeciderReach.Reaches g .choose i) ∧
      logical = true ∧ d = .members e.same (.proved e.decides) := by
  rw [← DeciderSignature.safe,← installed]
  unfold submit
  cases DeciderSignature.admit _ <;> simp

-- spec: gen.std.decidable-eq logic.decide.computes
def checkStage (A : Type) (logical : Bool) (g : DeciderReach.Graph n) (i : Fin n) :
    Stage (Declaration A) (Entry A) Unit :=
  Stage.ofDecision (submit logical (DeciderSignature.summarize g i))
    (fun d e => (¬ DeciderReach.Reaches g .classical i ∧ ¬ DeciderReach.Reaches g .choose i) ∧
      logical = true ∧ d = .members e.same (.proved e.decides)) (submitted logical g i)

-- spec: gen.std.decidable-eq logic.decide.forms
def call (a b : A) : Option (Entry A) → Except Unit (Decision (a = b))
  | none => .error ()
  | some e => .ok ⟨e.same a b,e.decides a b⟩

-- spec: gen.std.decidable-eq logic.decide.forms
theorem called (a b : A) (entry : Option (Entry A)) (out : Decision (a = b)) :
    call a b entry = .ok out ↔ ∃ e, entry = some e ∧ out.result = e.same a b := by
  cases entry <;> cases out <;> simp [call,eq_comm]

-- spec: gen.std.decidable-eq logic.decide.forms
theorem unavailable (a b : A) (entry : Option (Entry A)) :
    call a b entry = .error () ↔ entry = none := by cases entry <;> simp [call]

-- spec: gen.std.decidable-eq logic.decide.forms
def callStage (a b : A) : Stage (Option (Entry A)) (Decision (a = b)) Unit where
  valid entry out := ∃ e, entry = some e ∧ out.result = e.same a b
  rejects entry _ := entry = none
  check := call a b
  accepts := called a b
  errors entry _ := unavailable a b entry

-- spec: gen.std.decidable-eq logic.decide.facts logic.eq
theorem branch (m : Interpretation) (a b : A) (e : Entry A) :
    let g := Guard.decision (a = b) ⟨e.same a b,e.decides a b⟩
    ((LogicalIf.context g true).holds m ↔ a = b) ∧
    ((LogicalIf.context g false).holds m ↔ a ≠ b) :=
  LogicalIf.proofs m _ _ rfl

-- spec: gen.std.decidable-eq logic.decide.forms
theorem negative (e : Entry A) (a b : A) :
    (!e.same a b) = true ↔ a ≠ b := by
  rw [Bool.not_eq_true']
  exact both (e.decides a b) false

-- spec: gen.std.decidable-eq gen.std.exact-equiv logic.decide.forms
theorem relation (e : Entry A) (r : A → A → Prop) (laws : ExactLaws r) (a b : A) :
    (e.same a b = true ↔ r a b) ∧ (e.same a b = false ↔ ¬ r a b) := by
  have h := (e.decides a b).trans (coincides laws a b).symm
  exact ⟨h,both h false⟩

end Reference.Validity.DecidableMember
