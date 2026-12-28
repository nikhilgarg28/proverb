import Reference.Validity.DecisionUses

/-! A use of the current decision is recursion in the boolean body.
In the correctness argument it is recursion in that proof. Check the
two definitions at their respective result kinds. A written recursive
call in the original predicate has its own ordinary termination check
before this additional dependency check. -/
namespace Reference.Validity.DecisionRecursion
open DecisionUses Smaller RecursiveCall CallTree
open StructuralCalls (Call)

variable {n : Nat} {X V B : Type} {arg : X → Fin n → V} {run : Invokes X}

-- spec: logic.decide.itself
def header (ps : Fin n → Parameter) : Role → Header n
  | .body => ⟨false,ps⟩
  | .proof => ⟨true,ps⟩

-- spec: logic.decide.itself logic.fn.total.prop
theorem proof_position (ps : Fin n → Parameter) (role : Role) (i : Fin n)
    (r : Nat) (param : ps i = .proof r) (s : Step) :
    Direct (header ps role).returnsProof ((header ps role).parameters i) s ↔
      role = .proof ∧ Direct true (.proof r) s := by
  cases role with
  | proof => simp [header,param]
  | body =>
    simp only [header,param]
    constructor
    · intro h; cases h with | proof bad => contradiction
    · rintro ⟨eq,_⟩; contradiction

-- spec: logic.decide.itself
theorem parameters (ps : Fin n → Parameter) (role : Role) :
    (header ps role).parameters = ps ∧
    ((header ps role).returnsProof = true ↔ role = .proof) := by
  cases role <;> simp [header]

-- spec: logic.decide.itself
structure Plan (n : Nat) where
  target : Role
  calls : List (Call n)
  basis : Option (Basis n)

-- spec: logic.decide.itself logic.fn.total
def schedule (ps : Fin n → Parameter) (role : Role) (method : Method arg run) :
    List (Call n) → Except Error (Plan n)
  | [] => .ok ⟨role,[],none⟩
  | c :: cs =>
    match decideCalls (header ps role) c cs method with
    | .ok basis => .ok ⟨role,c :: cs,some basis⟩
    | .error _ => .error .P0326

-- spec: logic.decide.itself
def Valid (ps : Fin n → Parameter) (role : Role) (method : Method arg run)
    (calls : List (Call n)) (out : Plan n) : Prop :=
  match calls with
  | [] => out = ⟨role,[],none⟩
  | c :: cs => ∃ basis, Permitted (header ps role) (c :: cs) method basis ∧
      out = ⟨role,c :: cs,some basis⟩

-- spec: logic.decide.itself
def Circular (ps : Fin n → Parameter) (role : Role) (method : Method arg run) :
    List (Call n) → Prop
  | [] => False
  | c :: cs => Refused (header ps role) (c :: cs) method

-- spec: logic.decide.itself logic.fn.total
theorem scheduled (ps : Fin n → Parameter) (role : Role) (method : Method arg run)
    (calls : List (Call n)) (out : Plan n) :
    schedule ps role method calls = .ok out ↔ Valid ps role method calls out := by
  cases calls with
  | nil => simp [schedule,Valid,eq_comm]
  | cons c cs =>
    simp only [schedule,Valid,← decided]
    cases decideCalls (header ps role) c cs method <;> simp [eq_comm]

-- spec: logic.decide.itself
theorem circular (ps : Fin n → Parameter) (role : Role) (method : Method arg run)
    (calls : List (Call n)) :
    schedule ps role method calls = .error .P0326 ↔ Circular ps role method calls := by
  cases calls with
  | nil => simp [schedule,Circular]
  | cons c cs =>
    rw [schedule,Circular,← refused]
    cases decideCalls (header ps role) c cs method <;> simp

-- spec: logic.decide.itself
def verify (key : Key) (ps : Fin n → Parameter) (role : Role)
    (method : Method arg run) (e : Uses n) : Except Error (Plan n) :=
  match gather key e with
  | .error err => .error err
  | .ok calls => schedule ps role method calls

-- spec: logic.decide.itself
theorem verified (key : Key) (ps : Fin n → Parameter) (role : Role)
    (method : Method arg run) (e : Uses n) (out : Plan n) :
    verify key ps role method e = .ok out ↔
      ∃ cs, Calls key e cs ∧ Valid ps role method cs out := by
  simp only [verify,← gathered,← scheduled]
  cases gather key e <;> simp

-- spec: logic.decide.itself
theorem denied (key : Key) (ps : Fin n → Parameter) (role : Role)
    (method : Method arg run) (e : Uses n) :
    verify key ps role method e = .error .P0326 ↔
      Cycle key e ∨ ∃ cs, Calls key e cs ∧ Circular ps role method cs := by
  simp only [verify,← cycle,← gathered,← circular]
  cases gather key e <;> simp

-- spec: logic.decide.itself
def stage (key : Key) (ps : Fin n → Parameter) (role : Role) (method : Method arg run) :
    Stage (Uses n) (Plan n) Error :=
  ⟨fun e out => ∃ cs, Calls key e cs ∧ Valid ps role method cs out,
   fun e _ => Cycle key e ∨ ∃ cs, Calls key e cs ∧ Circular ps role method cs,
   verify key ps role method,verified key ps role method,fun e err => by
     cases err; exact denied key ps role method e⟩

-- spec: logic.decide.itself
theorem opened (key : Key) (ps : Fin n → Parameter) (role : Role)
    (method : Method arg run) (e : Uses n) :
    verify key ps role method (.opened e) = verify key ps role method e := rfl

-- spec: logic.decide.itself logic.fn.total
theorem terminates (key : Key) (ps : Fin n → Parameter) (role : Role)
    (method : Method arg run) (e : Uses n) (out : Plan n)
    (ok : verify key ps role method e = .ok out)
    (projection : method = .inferred →
      ∃ tree : X → Fin n → Tree B, Projects (header ps role) out.calls run tree) :
    out.target = role ∧ Calls key e out.calls ∧ WellFounded (Next out.calls run) := by
  obtain ⟨_|⟨c,cs⟩,uses,valid⟩ := (verified ..).mp ok
  · rw [Valid] at valid
    subst out
    exact ⟨rfl,uses,⟨fun _ => .intro _ fun _ edge => by
      obtain ⟨_,mem,_⟩ := edge; contradiction⟩⟩
  · obtain ⟨basis,admitted,rfl⟩ := valid
    exact ⟨rfl,uses,RecursiveCall.founded _ c cs method basis
      ((decided ..).mpr admitted) projection⟩

end Reference.Validity.DecisionRecursion
