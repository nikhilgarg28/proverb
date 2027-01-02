import Reference.FinishImport
import Reference.LogicFunctions

namespace Reference.Shared.JsonInput
open LogicFunctions

private def scalar (f : File) (n : Nat) : Except String Scalar := do
  unless f.kind n == "PathType" do throw "expected a scalar type"
  match ← simplePath f n with
  | "Nat" => pure .nat
  | "bool" => pure .bool
  | _ => throw "unsupported logical scalar"

private def expression (f : File) : Nat → Nat → Except String Expr
  | 0, _ => throw "logical expression depth"
  | fuel+1, n => do
    match f.kind n with
    | "PathExpr" => return .var (← simplePath f n)
    | "Lit" =>
      if f.has n "True" then return .boolean true
      if f.has n "False" then return .boolean false
      let some k := (f.text (← child f n "Int")).toNat? | throw "unsupported logical numeral"
      return .numeral k
    | "ParenExpr" => expression f fuel (← node f n 0)
    | "CallExpr" | "UnfoldExpr" =>
      let opening := f.kind n == "UnfoldExpr"
      let call ← if opening then node f n 0 else pure n
      if f.kind call == "PathExpr" then return .unfoldVariable (← simplePath f call)
      unless f.kind call == "CallExpr" do throw "unsupported opening"
      let #[callee, args] := f.nodes call | throw "unsupported logical call"
      unless f.kind callee == "PathExpr" && f.kind args == "Args" do throw "indirect call"
      let xs ← (f.nodes args).toList.mapM (expression f fuel)
      return .call (← simplePath f callee) xs opening
    | _ => throw "unsupported logical expression"

private def equality (f : File) (n : Nat) : Except String (Expr × Expr) := do
  let #[par] := f.nodes n | throw "expected one equality"
  let e ← child f par "BinExpr"
  unless f.kind par == "ParenExpr" && f.has e "EqEqEq" do throw "expected logical equality"
  let #[a,b] := f.nodes e | throw "expected two sides"
  return (← expression f f.elems.size a, ← expression f f.elems.size b)

private def declaration (f : File) (item : Nat) : Except String Decl := do
  unless f.kind item == "FnItem" && f.has item "Logic" &&
      (f.children item).all (fun i => ["Logic","Fn","Ident","Params","Arrow","Ret","Block"].contains (f.kind i))
    do throw "expected a plain free logic function"
  let params ← (f.nodes (← child f item "Params")).toList.mapM fun p => do
    unless (f.children p).map f.kind == #["Ident","Colon","PathType"] do
      throw "expected a simple logical parameter"
    pure (← ident f p, ← scalar f (← node f p 0))
  let name ← ident f item
  let ret ← node f (← child f item "Ret") 0
  let #[st] := f.nodes (← child f item "Block") | throw "expected one logical expression"
  unless f.kind st == "ExprStmt" && !f.has st "Semi" do throw "expected a tail expression"
  let body ← node f st 0
  if f.kind ret != "ProofType" then
    return ⟨name, params, .compute (← scalar f ret) (← expression f f.elems.size body)⟩
  let (a,b) ← equality f ret
  if f.kind body == "Hole" then return ⟨name, params, .equalityHole a b⟩
  unless f.kind body == "ProveExpr" && f.has body "Bang" do throw "expected prove!"
  let (x,y) ← equality f body
  return ⟨name, params, .prove a b x y⟩

def logicalProgram (kinds : Array String) (tokens : Array Bool) (j : Lean.Json) :
    Except String (List Decl) := do
  let f ← isolatedFile kinds tokens j
  let items := (f.nodes 0).toList
  if items.isEmpty then throw "no logic functions"
  items.mapM (declaration f)

end Reference.Shared.JsonInput
