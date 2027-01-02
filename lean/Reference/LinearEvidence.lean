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
  deriving Repr

def names (r : Row) := r.1.atoms ++ r.2.atoms

-- spec: logic.hole.linear.facts
-- Close over shared atoms. Like the compiler, False seeds every fact.
def Problem.reached (p : Problem) : Facts := Id.run do
  let some g := p.goal | return p.facts
  let mut seen := (names g).eraseDups
  if seen.isEmpty then return p.facts
  for _ in [:p.facts.length] do
    let more := p.facts.flatMap fun (_, r) =>
      if (names r).any seen.contains then names r else []
    let next := (seen ++ more).eraseDups
    if next.length == seen.length then break
    seen := next
  return p.facts.filter fun (_, r) => (names r).any seen.contains

def Problem.atoms (p : Problem) :=
  (p.goal.toList.flatMap names ++ p.reached.flatMap (names ·.2)).eraseDups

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
      guard (p.reached.lookup key == some (← row f))
    return Lin.ok s steps

def holds (env : String → Nat) (r : Row) := decide (r.1.eval env ≤ r.2.eval env)

def counterexample (p : Problem) (values : List Nat) : Bool :=
  let xs := p.atoms
  let env := fun x => ((xs.zip values).lookup x).getD 0
  xs.length == values.length && p.reached.all (holds env ·.2) && !p.goal.any (holds env)

-- For an implicit hole the direct fact and closed computation steps come first.
def direct (p : Problem) : Bool :=
  !p.explicitOnly && p.goal.any fun g =>
    p.facts.any (·.2 == g) || g.1 == g.2 || ((names g).isEmpty && holds (fun _ => 0) g)

-- spec: logic.hole.linear
def decideEvidence (p : Problem) (c : Option Certificate) (w : Option (List Nat)) : String :=
  let yes := c.any (replay p) || (c.isNone && direct p)
  let no := w.any (counterexample p)
  if yes && no then "conflicting-evidence"
  else if c.isSome && !yes then "invalid-certificate"
  else if yes then "accept"
  else if no then "reject"
  else "gap"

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
    | "BinExpr" =>
      let a ← arithmetic f env fuel (← node f n 0)
      let b ← arithmetic f env fuel (← node f n 1)
      match op f n, a, b with
      | "+", _, _ => return .add a b
      | "*", .num k, x | "*", x, .num k => return .mul k x
      | "*", .atom x, .atom y => return .atom (x ++ "*" ++ y)
      | _, _, _ => throw "outside natural affine sums"
    | _ => throw "unsupported arithmetic"

-- spec: logic.hole.linear.goal
def comparison (f : File) (env : Env) (n : Nat) : Except String Row := do
  unless f.kind n == "BinExpr" do throw "expected comparison"
  let a ← arithmetic f env f.elems.size (← node f n 0)
  let b ← arithmetic f env f.elems.size (← node f n 1)
  match op f n with
  | "<=" | "===" => return (a,b)
  | ">=" => return (b,a)
  | "<" => return (succExpr a,b)
  | ">" => return (succExpr b,a)
  | _ => throw "unsupported comparison"

def unparen (f : File) (n : Nat) : Except String Nat := do
  node f (← child f n "ParenExpr") 0

def premise (f : File) (env : Env) (key : String) (ty : Nat) : Except String Facts := do
  let n ← unparen f ty
  if op f n == "||" then return []
  let r ← comparison f env n
  if op f n == "===" then return [("le:" ++ key,r), ("ge:" ++ key,r.swap)]
  return [(key,r)]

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
  for (p,i) in params.toList.zipIdx do
    let x ← ident f p
    let key := if logical then "#" ++ toString (params.size - i - 1) else x
    let ty ← node f p 0
    if f.kind ty == "ProofType" && logical then
      facts := facts ++ (← premise f env key ty)
    else
      let t ← simplePath f ty
      let v := Expr.atom key
      unless t == "Nat" && logical do
        unless !logical && ["u8","u32"].contains t do throw "unsupported parameter"
        let bound := if t == "u8" then 255 else 4294967295
        facts := (t ++ ":" ++ x, v, .num bound) :: facts
      env := (x,v) :: env
  for (p,i) in (contract f fn "Needs").zipIdx do
    facts := facts ++ (← premise f env (if i == 0 then "_" else "_'" ++ toString i) (← node f p 0))
  let stmts := (f.nodes (← child f fn "Block")).toList
  let some tail := stmts.getLast? | throw "empty body"
  let e ← node f tail 0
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
    if f.kind e == "Hole" then return ⟨goal,facts,false⟩
    unless f.kind e == "ProveExpr" && (f.text e).endsWith "linear" do throw "expected linear"
    let written ← unparen f e
    if op f written == "===" then throw "equality goal"
    let proof ← comparison f env written
    unless some proof == goal do throw "different goal"
    return ⟨goal,facts,true⟩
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
    return ⟨some (← comparison f env n), facts, (f.text e).endsWith "linear"⟩
  | "BinExpr" =>
    unless op f e == "+" && (← simplePath f (← node f (← child f fn "Ret") 0)) == "u32" do
      throw "expected u32 addition"
    return ⟨some (.add (← ar e) (.num 1), .num (2^32)),facts,false⟩
  | "CallExpr" =>
    let [callee,_] := fs | throw "expected one callee"
    unless (← ident f callee) == (← simplePath f (← node f e 0)) do throw "wrong callee"
    let #[p] := f.nodes (← child f callee "Params") | throw "callee arity"
    let #[a] := f.nodes (← child f e "Args") | throw "call arity"
    let [need] := contract f callee "Needs" | throw "expected one need"
    let ctx := [(← ident f p,← ar a)]
    let n ← unparen f (← node f need 0)
    if op f n == "===" then throw "equality goal"
    return ⟨some (← comparison f ctx n),facts,false⟩
  | "PathExpr" =>
    let [give] := contract f fn "Gives" | throw "expected one postcondition"
    let ret ← node f (← child f fn "Ret") 0
    let result ← ident f (← node f ret 0)
    let n ← unparen f (← node f give 0)
    if op f n == "===" then throw "equality goal"
    return ⟨some (← comparison f ((result,← ar e)::entry) n),facts,false⟩
  | _ => throw "unsupported obligation"

end Reference.Shared.LinearEvidence
