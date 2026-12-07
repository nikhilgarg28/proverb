import Proverb.LogicalWitness

/-! Typed primitive token steps. For this fragment the bindings stay local to
the straight-line Core body, so ordinary code cannot manufacture, mutate,
or transfer them. The resource ledger justifies issuing a fresh location
and validating a held contribution. Neither step has a runtime action. -/
namespace Proverb.TokenSteps

private structure Owned where
  location : Nat
  value : ProofKernel.Term
  depth : Nat

private structure State where
  locations : Array Ty := #[]
  tokens : List (String × Owned) := []
  names : List String := []
  proofs : List ProofKernel.Term := []

private def declare (s : State) (names : List String) : Except String State := do
  let names := names ++ s.names
  unless names.eraseDups.length == names.length do throw "token step result name is already bound"
  return {s with names}

private def valueIn (s : State) (owned : Owned) : ProofKernel.Term :=
  LogicalWitness.liftTerm (s.proofs.length - owned.depth) owned.value

private def bindToken (s : State) (token : String) (location : Nat) (value : ProofKernel.Term) : State :=
  {s with tokens := (token, {location,value,depth := s.proofs.length}) :: s.tokens}

private def prove (env : Lean.Environment) (p : Program) (domains : List ProofKernel.Term)
    (term goal : ProofKernel.Term) : Except String Unit :=
  ProofKernel.check env {
    definitions := p.logicalDefinitions
    term := domains.foldr .lam term
    type := domains.foldr .pi goal }

private def step (env : Option Lean.Environment) (p : Program) (scope : Generics.Scope)
    (s : State) (operation : TokenStep) : Except String State := do
  let some env := env | throw "token steps require the proof kernel environment"
  match operation with
  | .create carrier value validity location token =>
    let s ← declare s [location,token]
    let (domains,required) ← LogicalWitness.createRequirement p scope s.proofs carrier value
    prove env p domains validity required
    return bindToken {s with locations := s.locations.push carrier} token s.locations.size value
  | .split token left right first second =>
    let some owned := s.tokens.lookup token | throw "Split needs a live resource token"
    let some carrier := s.locations[owned.location]? | throw "invalid resource location"
    let (domains,model,joined) ← LogicalWitness.joinedContribution p scope s.proofs carrier left right
    let current := valueIn s owned
    let eq := [model,current,joined].foldl ProofKernel.Term.app (.constant "Eq" [1])
    let refl := [model,current].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
    prove env p domains refl eq
    let s ← declare s [first,second]
    let s := {s with tokens := s.tokens.filter (·.1 != token)}
    return bindToken (bindToken s first owned.location left) second owned.location right
  | .join first second token =>
    if first == second then throw "Join needs two owned resource tokens"
    let some a := s.tokens.lookup first | throw "Join needs two owned resource tokens"
    let some b := s.tokens.lookup second | throw "Join needs two owned resource tokens"
    unless a.location == b.location do throw "Join needs tokens of the same location"
    let some carrier := s.locations[a.location]? | throw "invalid resource location"
    let (_,_,joined) ← LogicalWitness.joinedContribution p scope s.proofs carrier (valueIn s a) (valueIn s b)
    let s ← declare s [token]
    let s := {s with tokens := s.tokens.filter (fun (name,_) => name != first && name != second)}
    return bindToken s token a.location joined
  | .validate token proof =>
    let some owned := s.tokens.lookup token | throw "Validate needs a live resource token"
    let some carrier := s.locations[owned.location]? | throw "invalid resource location"
    let s ← declare s [proof]
    let value := valueIn s owned
    let (_,required) ← LogicalWitness.createRequirement p scope s.proofs carrier value
    return {s with proofs := s.proofs ++ [required]}
  | .update token value frame result =>
    let some owned := s.tokens.lookup token | throw "Update needs a live resource token"
    let some carrier := s.locations[owned.location]? | throw "invalid resource location"
    let (domains, required) ← LogicalWitness.updateRequirement p scope s.proofs carrier (valueIn s owned) value
    prove env p domains frame required
    let s ← declare s [result]
    let s := {s with tokens := s.tokens.filter (·.1 != token)}
    return bindToken s result owned.location value
  | .validateTwo first second distinct proof =>
    let some a := s.tokens.lookup first | throw "Validate-two needs two live resource tokens"
    let some b := s.tokens.lookup second | throw "Validate-two needs two live resource tokens"
    unless a.location == b.location do throw "Validate-two needs tokens of the same location"
    let some carrier := s.locations[a.location]? | throw "invalid resource location"
    let (domains, required, conclusion) ← LogicalWitness.borrowedValidation p scope s.proofs carrier (valueIn s a) (valueIn s b)
    prove env p domains distinct required
    let s ← declare s [proof]
    return {s with proofs := s.proofs ++ [conclusion]}

mutual
  private def visit (env : Option Lean.Environment) (p : Program) (scope : Generics.Scope)
      (nested : Bool) (s : State) : Stmt → Except String State
    | .tokenStep operation => do
      if nested then throw "token steps in branches and loops are not represented yet"
      step env p scope s operation
    | .seq a b => do
      let s ← visit env p scope nested s a
      visit env p scope nested s b
    | .loop _ body => do
      let _ ← visit env p scope true s body
      return s
    | .caseE _ arms | .casePlace _ _ arms => do
      visitArms env p scope s arms
      return s
    | _ => pure s
  private def visitArms (env : Option Lean.Environment) (p : Program) (scope : Generics.Scope)
      (s : State) : Arms → Except String Unit
    | .nil => pure ()
    | .cons _ _ body rest => do
      let _ ← visit env p scope true s body
      visitArms env p scope s rest
end

def check (env : Option Lean.Environment) (p : Program) (scope : Generics.Scope) (body : Stmt) :
    Except String Unit := do
  let _ ← visit env p scope false {} body

end Proverb.TokenSteps
