import Proverb.LinearCertificate
import Reference.FinishImport

/-! Check evidence for one natural-number obligation in the shared sample.
The caller supplies neither the goal nor a list of permitted premises. -/
namespace Reference.Shared.LinearEvidence
open Lean JsonInput

inductive Expr where
  | num (n : Nat)
  | atom (x : String)
  | add (a b : Expr)
  | mul (k : Nat) (a : Expr)
  deriving BEq, Repr

def Expr.atoms : Expr → List String
  | .atom x => [x]
  | .num _ => []
  | .add a b => a.atoms ++ b.atoms
  | .mul _ a => a.atoms

def Expr.eval (env : String → Nat) : Expr → Nat
  | .atom x => env x
  | .num n => n
  | .add a b => a.eval env + b.eval env
  | .mul k a => k * a.eval env

abbrev Row := Expr × Expr
abbrev Facts := List (String × Row)
structure Problem where
  goal : Option Row
  facts : Facts
  explicitOnly : Bool := false
  unequal : Facts := []
  -- Core Nat.sub atoms with their operands. Source subtraction can be signed.
  differences : List (String × Row) := []
  arrays : List (String × Nat) := []
  deriving Repr

def names (r : Row) := r.1.atoms ++ r.2.atoms

-- spec: logic.hole.linear.facts
-- Find the connected component before denying a goal or splitting it.
-- A branch proving False must not regain disconnected facts.
def Problem.restrict (p : Problem) : Problem := Id.run do
  let mut seen := (p.goal.toList.flatMap names).eraseDups
  if seen.isEmpty then return p
  let groups := (p.facts ++ p.unequal).map (names ·.2) ++
    p.differences.map fun (x,r) => x :: names r
  for _ in groups do
    let more := groups.filter (fun xs => xs.any seen.contains)
    let next := (seen ++ more.flatten).eraseDups
    if next.length == seen.length then break
    seen := next
  let keep := fun (f : String × Row) => (names f.2).any seen.contains
  return {p with facts := p.facts.filter keep, unequal := p.unequal.filter keep,
    differences := p.differences.filter fun d => seen.contains d.1}

def Problem.atoms (p : Problem) :=
  (p.goal.toList.flatMap names ++ (p.facts ++ p.unequal).flatMap (names ·.2) ++
    p.differences.flatMap fun (x,r) => x :: names r).eraseDups

def lengthKey (x : String) := "len:" ++ x

-- Array snapshots carry the length of the underlying list. Mapping
-- each snapshot to its model preserves it, by recursion on the list.
theorem snapshotLength {α β : Type} (model : α → β) (xs : List α) (n : Nat)
    (h : xs.length = n) : (xs.map model).length = n := by
  subst n
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

def Expr.atLengths (arrays : List (String × Nat)) : Expr → Expr
  | .atom x => match arrays.lookup x with
    | some n => .num n
    | none => .atom x
  | .add a b => .add (a.atLengths arrays) (b.atLengths arrays)
  | .mul k a => .mul k (a.atLengths arrays)
  | .num n => .num n

-- spec: logic.hole.length
-- Rebuild the required snapshot projections from this goal alone.
-- Each attempt computes relevance separately, using the original premises.
def Problem.lengths (p : Problem) : List (String × Nat) :=
  let used := p.goal.toList.flatMap names
  p.arrays.filter fun (x,_) => used.contains (lengthKey x)

def Problem.atLengths (p : Problem) : Problem :=
  let sizes := p.lengths.map fun (x,n) => (lengthKey x,n)
  {p with goal := p.goal.map fun (a,b) => (a.atLengths sizes,b.atLengths sizes)}

structure Certificate where
  statement : String
  steps : String
  args : List String
  deriving FromJson, ToJson, Repr

def succExpr : Expr → Expr
  | .num n => .num (n+1)
  | e => .add e (.num 1)

def readSum (xs : List String) : Lin.Sum → Option Expr
  | .num n => some (.num n)
  | .atom i => Expr.atom <$> xs[i]?
  | .succ a => return succExpr (← readSum xs a)
  | .add a b => return .add (← readSum xs a) (← readSum xs b)
  | .mul k a | .mulr a k => return .mul k (← readSum xs a)

-- spec: logic.hole.linear.certificate
def replay (p : Problem) (c : Certificate) : Bool := (go.getD false) where
  go : Option Bool := do
    let s ← c.statement.toNat?
    let steps ← c.steps.toNat?
    let st ← Lin.Statement.read s
    guard (c.args.length == st.atoms + st.facts.length)
    let xs := c.args.take st.atoms
    guard (xs.Nodup && xs.all p.atoms.contains)
    let row := fun (a,b) => Prod.mk <$> readSum xs a <*> readSum xs b
    let goal ← st.goal.mapM row
    guard (goal == p.goal)
    for (f, key) in st.facts.zip (c.args.drop st.atoms) do
      guard (p.facts.lookup key == some (← row f))
    return Lin.ok s steps

def holds (env : String → Nat) (r : Row) := decide (r.1.eval env ≤ r.2.eval env)

def counterexample (p : Problem) (values : List Nat) : Bool :=
  let xs := p.atoms
  let env := fun x => ((xs.zip values).lookup x).getD 0
  xs.length == values.length && p.facts.all (holds env ·.2) &&
    p.unequal.all (fun (_,a,b) => a.eval env != b.eval env) &&
    p.differences.all (fun (x,a,b) => env x == a.eval env - b.eval env) &&
    !p.goal.any (holds env)

-- For an implicit hole the direct fact and closed computation steps come first.
def direct (p : Problem) : Bool :=
  !p.explicitOnly && p.goal.any fun g =>
    p.facts.any (·.2 == g) || g.1 == g.2 || ((names g).isEmpty && holds (fun _ => 0) g)

inductive Evidence where
  | missing
  | leaf (c : Certificate)
  | split (key : String) (left right : Evidence)
  deriving Repr

inductive Checked where
  | proved | missing | invalid
  deriving BEq, Repr

-- A split refutes the denied goal. Subsequent splits already target False.
def Problem.deny (p : Problem) : Problem :=
  match p.goal with
  | none => p
  | some (a,b) => {p with goal := none, facts := ("deny",succExpr b,a) :: p.facts}

-- spec: logic.hole.linear.split
-- Only the key is proposed. The checker supplies the two assumptions
-- and, for Nat.sub, the two directions of each defining equation.
def Problem.branches (p : Problem) (key label : String) : Option (Problem × Problem) := do
  let q := p.deny
  let branch := fun (extra : Facts) => {q with facts := extra ++ q.facts}
  if let some (a,b) := p.unequal.lookup key then
    return (branch [(label,succExpr a,b)], branch [(label,succExpr b,a)])
  let (a,b) ← p.differences.lookup key
  let d := Expr.atom key
  let equality := fun (x y : Expr) => [("le:" ++ label,x,y), ("ge:" ++ label,y,x)]
  return (branch ((label,b,a) :: equality (.add d b) a),
          branch ((label,succExpr a,b) :: equality d (.num 0)))

def checkTree (p : Problem) (used : List String) : Evidence → Checked
  | .missing => .missing
  | .leaf c => if replay p c then .proved else .invalid
  | .split key left right =>
    if used.length >= 3 || used.contains key then .invalid else
    match p.branches key ("case:" ++ toString used.length) with
    | none => .invalid
    | some (a,b) =>
      match checkTree a (key :: used) left, checkTree b (key :: used) right with
      | .proved, .proved => .proved
      | .invalid, _ | _, .invalid => .invalid
      | _, _ => .missing

structure Proposal where
  tree : Evidence := .missing
  lengths : List (String × Nat) := []

-- spec: logic.hole.linear
-- Evidence may prove the rewritten goal or the original one. Refusal
-- needs a counterexample for every available attempt.
def decideEvidence (p : Problem) (candidate : Proposal)
    (written rewritten : Option (List Nat)) : String := Id.run do
  let original := p.restrict
  let atSize := p.atLengths.restrict
  let useSize := !candidate.lengths.isEmpty
  if useSize && (candidate.lengths.length != p.lengths.length ||
      !p.lengths.all candidate.lengths.contains) then return "invalid-certificate"
  let target := if useSize then atSize else original
  let checked := checkTree target [] candidate.tree
  let yes := match candidate.tree with
    | .missing => direct target
    | _ => checked == .proved
  let no := written.any (counterexample original) &&
    (p.lengths.isEmpty || rewritten.any (counterexample atSize))
  if yes && no then return "conflicting-evidence"
  if checked == .invalid then return "invalid-certificate"
  if yes then return "accept"
  if no then return "reject"
  return "gap"

abbrev Env := List (String × Expr)

def op (f : File) (n : Nat) : String :=
  String.join (((f.children n).filter f.isToken).toList.map f.text)

-- spec: logic.hole.linear.never
def arithmetic (f : File) (env : Env) : Nat → Nat → Except String Expr
  | 0, _ => throw "expression depth"
  | fuel+1, n => do
    match f.kind n with
    | "PathExpr" => (env.lookup (← simplePath f n)).require "unknown atom"
    | "Lit" => return .num (← literalNat (f.text (← child f n "Int")))
    | "ParenExpr" => arithmetic f env fuel (← node f n 0)
    | "CallExpr" =>
      let ("len", #[arg]) ← callParts f n | throw "other call in arithmetic"
      let x ← simplePath f arg
      let some len := env.lookup (lengthKey x) | throw "expected an array parameter"
      return len
    | "BinExpr" =>
      let a ← arithmetic f env fuel (← node f n 0)
      let b ← arithmetic f env fuel (← node f n 1)
      match op f n, a, b with
      | "+", _, _ => return .add a b
      | "*", .num k, x | "*", x, .num k => return .mul k x
      | "*", .atom x, .atom y =>
        if x.startsWith "len:" || y.startsWith "len:" then throw "product of lengths"
        return .atom (x ++ "*" ++ y)
      | _, _, _ => throw "outside natural affine sums"
    | _ => throw "unsupported arithmetic"

-- spec: logic.hole.linear.goal
def comparison (f : File) (env : Env) (n : Nat) (diseq := false) : Except String Row := do
  unless f.kind n == "BinExpr" do throw "expected comparison"
  let a ← arithmetic f env f.elems.size (← node f n 0)
  let b ← arithmetic f env f.elems.size (← node f n 1)
  match op f n with
  | "<=" | "===" => return (a,b)
  | "!==" => if diseq then return (a,b) else throw "disequality goal"
  | ">=" => return (b,a)
  | "<" => return (succExpr a,b)
  | ">" => return (succExpr b,a)
  | _ => throw "unsupported comparison"

def unparen (f : File) (n : Nat) : Except String Nat := do
  node f (← child f n "ParenExpr") 0

def premise (f : File) (env : Env) (key : String) (ty : Nat) : Except String (Facts × Facts) := do
  let n ← unparen f ty
  if op f n == "||" then return ([],[])
  if f.kind n == "PrefixExpr" && op f n == "!" then
    let inner ← unparen f n
    unless op f inner == "===" do throw "unsupported negation"
    return ([],[(key,← comparison f env inner)])
  let r ← comparison f env n true
  if op f n == "!==" then return ([],[(key,r)])
  if op f n == "===" then return ([("le:" ++ key,r), ("ge:" ++ key,r.swap)],[])
  return ([(key,r)],[])

def contract (f : File) (item : Nat) (kind : String) : List Nat :=
  ((f.child item kind).map fun n => (f.nodes n).toList).getD []

def obligation (f : File) : Except String Problem := do
  let items := (f.nodes 0).toList
  let fs := items.filter (fun i => f.kind i == "FnItem")
  unless items.all (fun i => f.kind i == "FnItem" || f.kind i == "UseItem") do throw "other item"
  let some fn := fs.getLast? | throw "missing function"
  let logical := f.has fn "Logic"
  let params := f.nodes (← child f fn "Params")
  let mut env : Env := []
  let mut facts : Facts := []
  let mut unequal : Facts := []
  let mut arrays : List (String × Nat) := []
  for (p,i) in params.toList.zipIdx do
    let x ← ident f p
    let key := if logical then "#" ++ toString (params.size - i - 1) else x
    let ty ← node f p 0
    if f.kind ty == "ProofType" && logical then
      let (rows,ne) ← premise f env key ty
      facts := facts ++ rows
      unequal := unequal ++ ne
    else if !logical && f.kind ty == "ArrayType" then
      unless (← simplePath f (← node f ty 0)) == "u8" do throw "other array element"
      let size ← lengthAtom f [] (← node f ty 1)
      arrays := (x,size) :: arrays
      env := (lengthKey x,.atom (lengthKey x)) :: env
    else
      let t ← simplePath f ty
      let v := Expr.atom key
      unless t == "Nat" && logical do
        unless !logical && ["u8","u32"].contains t do throw "unsupported parameter"
        let bound := if t == "u8" then 255 else 4294967295
        facts := (t ++ ":" ++ x, v, .num bound) :: facts
      env := (x,v) :: env
  for (p,i) in (contract f fn "Needs").zipIdx do
    let key := if i == 0 then "_" else "_'" ++ toString i
    let (rows,ne) ← premise f env key (← node f p 0)
    facts := facts ++ rows
    unequal := unequal ++ ne
  let stmts := (f.nodes (← child f fn "Block")).toList
  let some tail := stmts.getLast? | throw "empty body"
  let e ← node f tail 0
  if !arrays.isEmpty then
    -- Limit the array fragment to the standard length on unchanged parameters.
    let [item] := items.filter (fun i => f.kind i == "UseItem") | throw "expected std length"
    let path := f.useParts item
    unless path.alias.isNone && path.list.isNone &&
        path.segs.toList.map (f.text ·) == ["std","logical","len"] &&
        fs.length == 1 &&
        stmts.length == 1 && f.kind e == "ProveExpr" do throw "other array context"
  let problem := fun goal explicitOnly => Problem.mk goal facts explicitOnly unequal [] arrays
  if logical then
    unless fs.length == 1 do throw "multiple logic declarations"
    let n ← unparen f (← node f (← child f fn "Ret") 0)
    let goal ← if f.kind n == "PathExpr" then do
        unless (← simplePath f n) == "False" do throw "unsupported goal"
        pure none
      else do
        if op f n == "===" then throw "equality goal"
        pure (some (← comparison f env n))
    unless stmts.length == 1 do throw "multiple logical statements"
    if f.kind e == "Hole" then return problem goal false
    unless f.kind e == "ProveExpr" && (f.text e).endsWith "linear" do throw "expected linear"
    let written ← unparen f e
    if op f written == "===" then throw "equality goal"
    let proof ← comparison f env written
    unless some proof == goal do throw "different goal"
    return problem goal true
  -- A postcondition sees the parameters at entry. Only the returned
  -- expression is evaluated with the body's bindings.
  let entry := env
  -- The reassignment probe asks about the final assertion only. A local
  -- denotes its current value, never the slot it copied before the write.
  for st in stmts.dropLast do
    if f.kind st == "LetStmt" then
      let x ← ident f (← child f st "IdentPat")
      env := (x,← arithmetic f env f.elems.size (← node f st 1)) :: env
    else
      let a ← node f st 0
      if f.kind a == "AssignExpr" then
        let x ← simplePath f (← node f a 0)
        env := (x,← arithmetic f env f.elems.size (← node f a 1)) :: env
      else unless f.kind a == "ProveExpr" do throw "unsupported statement"
  let ar := arithmetic f env f.elems.size
  match f.kind e with
  | "ProveExpr" =>
    let n ← unparen f e
    if op f n == "===" then throw "equality goal"
    return problem (some (← comparison f env n)) ((f.text e).endsWith "linear")
  | "BinExpr" =>
    unless op f e == "+" && (← simplePath f (← node f (← child f fn "Ret") 0)) == "u32" do
      throw "expected u32 addition"
    return problem (some (.add (← ar e) (.num 1), .num (2^32))) false
  | "CallExpr" =>
    let [callee,_] := fs | throw "expected one callee"
    unless (← ident f callee) == (← simplePath f (← node f e 0)) do throw "wrong callee"
    let #[p] := f.nodes (← child f callee "Params") | throw "callee arity"
    let #[a] := f.nodes (← child f e "Args") | throw "call arity"
    let [need] := contract f callee "Needs" | throw "expected one need"
    let ctx := [(← ident f p,← ar a)]
    let n ← unparen f (← node f need 0)
    if op f n == "===" then throw "equality goal"
    return problem (some (← comparison f ctx n)) false
  | "PathExpr" =>
    let [give] := contract f fn "Gives" | throw "expected one postcondition"
    let ret ← node f (← child f fn "Ret") 0
    let result ← ident f (← node f ret 0)
    let n ← unparen f (← node f give 0)
    if op f n == "===" then throw "equality goal"
    return problem (some (← comparison f ((result,← ar e)::entry) n)) false
  | _ => throw "unsupported obligation"

end Reference.Shared.LinearEvidence
