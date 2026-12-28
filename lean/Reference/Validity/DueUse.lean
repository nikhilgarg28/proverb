import Reference.Validity.ProofDue
import Reference.Validity.StrategyStore

/-! Apply a resolved proof or strategy to exactly the goal of an
obligation. A contextual proof may use its expected type. A strategy
returns a description. Both routes must produce an ordinary checked term
at that goal. The location belongs to the expression following by. -/
namespace Reference.Validity.DueUse
open StrategyGoal StrategyTerm ProofDue StrategyStore
variable {N P : Type}

-- spec: logic.prove.strategy logic.prove.due
inductive Argument (N P : Type) where
  | proof (elaborate : Goal → Option StoredProof.Term)
  | strategy (code : StrategyRun.Code N P)

-- spec: logic.prove.strategy
structure Context (N P : Type) where
  location : Nat
  names : List N
  permissions : StrategyBody.Permissions
  graph : List StrategyCycle.Edge
  compiler : StrategyEvent.Compiler
  builder : Builder P
  place : Place

-- spec: logic.prove.strategy
def site (c : Context N P) (g : Goal) : StrategyRun.Site N :=
  ⟨c.location,g,c.names,c.permissions,c.graph⟩

-- spec: logic.prove.strategy
inductive Error where
  | interrupted (err : StrategyRun.Error)
  | invalid (location : Nat)

-- spec: logic.prove.strategy logic.strategy.erase
def applyAt (c : Context N P) (o : Obligation (Argument N P)) : Except Error Entry :=
  match o.value with
  | .proof elabTerm =>
    match elabTerm o.goal with
    | some t => if c.builder.check o.goal t then .ok ⟨c.place,t⟩ else .error (.invalid c.location)
    | none => .error (.invalid c.location)
  | .strategy code =>
    match StrategyRun.execute c.compiler (site c o.goal) code with
    | .error err => .error (.interrupted err)
    | .ok out => (write c.builder o.goal c.place out).mapError (fun _ => .invalid c.location)

-- spec: logic.prove.strategy logic.strategy.erase
def Valid (c : Context N P) (o : Obligation (Argument N P)) (e : Entry) :=
  match o.value with
  | .proof f => f o.goal = some e.term ∧ c.builder.check o.goal e.term = true ∧ c.place = e.place
  | .strategy code => ∃ out, StrategyRun.Valid c.compiler (site c o.goal) code out ∧
      StrategyStore.Valid c.builder o.goal c.place out e

-- spec: logic.prove.strategy
def Rejects (c : Context N P) (o : Obligation (Argument N P)) (err : Error) :=
  match o.value, err with
  | .proof f, .invalid loc => c.location = loc ∧ ¬ ∃ t, f o.goal = some t ∧ c.builder.check o.goal t = true
  | .proof _, .interrupted _ => False
  | .strategy code, .interrupted reason => StrategyRun.Rejects c.compiler (site c o.goal) code reason
  | .strategy code, .invalid loc => c.location = loc ∧
      ∃ out, StrategyRun.Valid c.compiler (site c o.goal) code out ∧
        ¬ ∃ e, StrategyStore.Valid c.builder o.goal c.place out e

-- spec: logic.prove.strategy logic.strategy.erase
theorem accepted (c : Context N P) (o : Obligation (Argument N P)) (e : Entry) :
    applyAt c o = .ok e ↔ Valid c o e := by
  rcases o with ⟨g,f|code⟩
  · cases e
    simp only [applyAt,Valid]
    cases h : f g with
    | none => simp
    | some t =>
      rename_i place term
      cases b : c.builder.check g t <;> simp [b]
      · rintro rfl yes
        rw [b] at yes
        cases yes
      · constructor
        · rintro ⟨rfl,rfl⟩
          exact ⟨rfl,b,rfl⟩
        · rintro ⟨rfl,_,rfl⟩
          exact ⟨rfl,rfl⟩
  · simp only [applyAt,Valid,← StrategyRun.executed,← written]
    cases StrategyRun.execute c.compiler (site c g) code with
    | error => simp
    | ok out =>
      simp only [Except.ok.injEq,exists_eq_left']
      cases write c.builder g c.place out <;> simp [Except.mapError]

-- spec: logic.prove.strategy
theorem rejected (c : Context N P) (o : Obligation (Argument N P)) (err : Error) :
    applyAt c o = .error err ↔ Rejects c o err := by
  rcases o with ⟨g,f|code⟩
  · cases err <;> simp only [applyAt,Rejects] <;>
      cases h : f g <;> simp <;> split <;> simp_all
  · cases err <;> simp only [applyAt,Rejects,← StrategyRun.failed,← StrategyRun.executed,← written] <;>
      cases StrategyRun.execute c.compiler (site c g) code with
      | error => simp
      | ok out =>
        simp only [Except.ok.injEq,exists_eq_left']
        cases write c.builder g c.place out <;> simp [Except.mapError]

-- spec: logic.prove.strategy
def stage (c : Context N P) : Stage (Obligation (Argument N P)) Entry Error :=
  ⟨Valid c,Rejects c,applyAt c,accepted c,rejected c⟩

-- spec: logic.prove.due logic.prove.strategy
def inferred (c : Context N P) (policy : Priority) :=
  (ProofDue.stage (Argument N P) policy).thenDo (stage c)

-- spec: logic.prove.due logic.prove.strategy
theorem elaborated (c : Context N P) (policy : Priority) (r : Request (Argument N P)) (e : Entry) :
    (inferred c policy).check r = .ok e ↔
      ∃ o, ProofDue.Valid r o ∧ Valid c o e :=
  (inferred c policy).accepts r e

-- spec: logic.prove.due logic.prove.strategy logic.strategy.goal
theorem equivalent (c : Context N P) (policy : Priority) (p : Source) (facts : List Fact)
    (a : Argument N P) :
    (inferred c policy).check ⟨.proof p,facts,.written a⟩ =
      (applyAt c (explicit p facts a)).mapError Sum.inr := by
  simp only [inferred,Stage.thenDo,ProofDue.stage,expand,stage]
  cases applyAt c (explicit p facts a) <;> rfl

-- spec: logic.prove.due logic.prove.strategy logic.strategy.erase
theorem checked (c : Context N P) (policy : Priority) (r : Request (Argument N P)) (e : Entry)
    (ok : (inferred c policy).check r = .ok e) :
    ∃ p, r.expected = .proof p ∧ c.builder.check (present ⟨p,r.facts⟩) e.term = true ∧
      e.place = c.place := by
  obtain ⟨⟨⟨p,fs⟩,a⟩,⟨eq,order,_⟩,valid⟩ := (elaborated ..).mp ok
  have sameFacts := (StrategyGoal.order ..).mpr order
  change r.facts.reverse = fs at sameFacts
  subst fs
  refine ⟨p,eq,?_⟩
  cases a with
  | proof => exact ⟨valid.2.1,valid.2.2.symm⟩
  | strategy =>
    obtain ⟨_,_,_,yes,loc⟩ := valid
    exact ⟨yes,loc.symm⟩

end Reference.Validity.DueUse
