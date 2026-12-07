import Proverb.LogicalWitness

/-! Typed primitive token steps. For this fragment the bindings stay local to
the Core body, so ordinary code cannot manufacture, mutate, or transfer
them. The resource ledger justifies issuing a fresh location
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
  domains : List ProofKernel.Term := []

private def declare (s : State) (names : List String) : Except String State := do
  let names := names ++ s.names
  unless names.eraseDups.length == names.length do throw "token step result name is already bound"
  return {s with names}

private def valueIn (s : State) (owned : Owned) : ProofKernel.Term :=
  LogicalWitness.liftTerm (s.domains.length - owned.depth) owned.value

private def bindToken (s : State) (token : String) (location : Nat) (value : ProofKernel.Term) : State :=
  {s with tokens := (token, {location,value,depth := s.domains.length}) :: s.tokens}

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
    let (domains, required, locType) ← LogicalWitness.createResult p scope s.domains carrier value
    prove env p domains validity required
    let result := bindToken {s with locations := s.locations.push carrier} token s.locations.size value
    return {result with domains := s.domains ++ [locType]}
  | .split token left right first second =>
    let some owned := s.tokens.lookup token | throw "Split needs a live resource token"
    let some carrier := s.locations[owned.location]? | throw "invalid resource location"
    let (domains,model,joined) ← LogicalWitness.joinedContribution p scope s.domains carrier left right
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
    let (_,_,joined) ← LogicalWitness.joinedContribution p scope s.domains carrier (valueIn s a) (valueIn s b)
    let s ← declare s [token]
    let s := {s with tokens := s.tokens.filter (fun (name,_) => name != first && name != second)}
    return bindToken s token a.location joined
  | .validate token proof =>
    let some owned := s.tokens.lookup token | throw "Validate needs a live resource token"
    let some carrier := s.locations[owned.location]? | throw "invalid resource location"
    let s ← declare s [proof]
    let value := valueIn s owned
    let (_,required) ← LogicalWitness.createRequirement p scope s.domains carrier value
    return {s with domains := s.domains ++ [required]}
  | .update token value frame result =>
    let some owned := s.tokens.lookup token | throw "Update needs a live resource token"
    let some carrier := s.locations[owned.location]? | throw "invalid resource location"
    let (domains, required) ← LogicalWitness.updateRequirement p scope s.domains carrier (valueIn s owned) value
    prove env p domains frame required
    let s ← declare s [result]
    let s := {s with tokens := s.tokens.filter (·.1 != token)}
    return bindToken s result owned.location value
  | .validateTwo first second distinct proof =>
    let some a := s.tokens.lookup first | throw "Validate-two needs two live resource tokens"
    let some b := s.tokens.lookup second | throw "Validate-two needs two live resource tokens"
    unless a.location == b.location do throw "Validate-two needs tokens of the same location"
    let some carrier := s.locations[a.location]? | throw "invalid resource location"
    let (domains, required, conclusion) ← LogicalWitness.borrowedValidation p scope s.domains carrier (valueIn s a) (valueIn s b)
    prove env p domains distinct required
    let s ← declare s [proof]
    return {s with domains := s.domains ++ [conclusion]}

/-- Leaving a control-flow region forgets its local proofs, locations and
affine tokens. An inherited token is immutable while live, and declaring a
new token cannot reuse its name even after consuming it. Project onto the
entry state to keep exactly those inherited tokens that survive the edge. -/
private def surviving (entry exit : State) : State :=
  {entry with tokens := entry.tokens.filter fun (name, _) => (exit.tokens.lookup name).isSome}

private def sameTokens (left right : State) : Bool :=
  (left.tokens.map Prod.fst) == (right.tokens.map Prod.fst)

private def join (entry : State) (paths : List State) : Except String (Option State) := do
  let first :: rest := paths | return none
  let result := surviving entry first
  unless rest.all (fun path => sameTokens result (surviving entry path)) do
    throw "paths disagree on live primitive tokens"
  return some result

private structure Transfer where
  label : String
  back : Bool
  state : State

private structure Flow where
  next : Option State := none
  transfers : List Transfer := []

mutual
  private def visit (env : Option Lean.Environment) (p : Program) (scope : Generics.Scope)
      (s : State) : Stmt → Except String Flow
    | .tokenStep operation => do
      return {next := some (← step env p scope s operation)}
    | .seq a b => do
      let first ← visit env p scope s a
      let some next := first.next | return first
      let rest ← visit env p scope next b
      return {rest with transfers := first.transfers ++ rest.transfers}
    | .loop label body => do
      let flow ← visit env p scope s body
      let (edges, outer) := flow.transfers.partition (·.label == label)
      let backedges := flow.next.toList ++ (edges.filter (·.back)).map (·.state)
      unless backedges.all (fun path => sameTokens s (surviving s path)) do
        throw "loop backedge changes live primitive tokens"
      let exits := (edges.filter fun edge => !edge.back).map (·.state)
      return {next := ← join s exits, transfers := outer}
    | .caseE _ arms | .casePlace _ _ arms => do
      let (paths, transfers) ← visitArms env p scope s arms
      return {next := ← join s paths, transfers}
    | .brk label => pure {transfers := [{label, back := false, state := s}]}
    | .cont label => pure {transfers := [{label, back := true, state := s}]}
    | .ret .. | .returnPlace .. | .abort | .eliminateFalse => pure {}
    | _ => pure {next := some s}
  private def visitArms (env : Option Lean.Environment) (p : Program) (scope : Generics.Scope)
      (s : State) : Arms → Except String (List State × List Transfer)
    | .nil => pure ([], [])
    | .cons _ _ body rest => do
      let arm ← visit env p scope s body
      let (paths, transfers) ← visitArms env p scope s rest
      return (arm.next.toList ++ paths, arm.transfers ++ transfers)
end

mutual
  private def containsStep : Stmt → Bool
    | .tokenStep .. => true
    | .seq first rest => containsStep first || containsStep rest
    | .loop _ body => containsStep body
    | .caseE _ arms | .casePlace _ _ arms => armsContainStep arms
    | _ => false
  private def armsContainStep : Arms → Bool
    | .nil => false
    | .cons _ _ body rest => containsStep body || armsContainStep rest
end

def check (env : Option Lean.Environment) (p : Program) (scope : Generics.Scope) (body : Stmt) :
    Except String Unit := do
  unless containsStep body do return
  unless env.isSome && p.traits.any (·.resource) do
    throw "token steps require the checked Resource interface and body"
  let _ ← visit env p scope {} body

end Proverb.TokenSteps
