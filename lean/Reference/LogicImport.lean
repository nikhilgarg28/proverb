import Reference.FinishImport
import Reference.LogicFunctions

namespace Reference.Shared.JsonInput
open LogicFunctions

private def scalar (f : File) (n : Nat) : Except String Scalar := do
  unless f.kind n == "PathType" do throw "expected a scalar type"
  match ← simplePath f n with
  | "Nat" => pure .nat
  | "bool" => pure .bool
  | x => pure (.named x)

private def constructorPath (f : File) (n : Nat) : Except String (String × String) := do
  let #[a,b] := f.nodes n | throw "expected an enum constructor"
  unless (f.nodes a).isEmpty && (f.nodes b).isEmpty do throw "generic logical constructor"
  let ty ← ident f a
  return (ty, ty ++ "::" ++ (← ident f b))

private def logicalPattern (f : File) (n : Nat) : Except String (String × List String) := do
  if f.kind n == "LitPat" then
    if f.has n "True" then return ("true", [])
    if f.has n "False" then return ("false", [])
  unless ["TupleStructPat","PathPat"].contains (f.kind n) do throw "unsupported logical pattern"
  let #[a,b] := (f.children n).filter (fun i => f.kind i == "Ident")
    | throw "expected an enum variant"
  let names ← (f.nodes n).toList.mapM fun pat => do
    if f.kind pat == "WildPat" then return "$unused." ++ toString pat
    unless f.kind pat == "IdentPat" && (f.children pat).size == 1 do throw "expected field binder"
    ident f pat
  return (f.text a ++ "::" ++ f.text b, names)

private def tailExpr (f : File) (n : Nat) : Except String Nat := do
  let #[st] := f.nodes n | throw "expected one logical expression"
  unless f.kind st == "ExprStmt" && !f.has st "Semi" do throw "expected a tail expression"
  node f st 0

private def expression (f : File) : Nat → Nat → Except String Expr
  | 0, _ => throw "logical expression depth"
  | fuel+1, n => do
    match f.kind n with
    | "PathExpr" =>
      if (f.nodes n).size == 2 then
        let (ty,k) ← constructorPath f n
        return .ctor ty k []
      return .var (← simplePath f n)
    | "Block" => expression f fuel (← tailExpr f n)
    | "IfExpr" =>
      let #[src,a,b] := f.nodes n | throw "expected both branches"
      return .cases true (← expression f fuel src) [("true",[]),("false",[])]
        [← expression f fuel a, ← expression f fuel b]
    | "MatchExpr" =>
      let src :: arms := (f.nodes n).toList | throw "missing scrutinee"
      let branches ← arms.mapM fun arm => do
        let #[pat,body] := f.nodes arm | throw "expected an unguarded arm"
        return (← logicalPattern f pat, ← expression f fuel body)
      return .cases false (← expression f fuel src) (branches.map Prod.fst) (branches.map Prod.snd)
    | "Lit" =>
      if f.has n "True" then return .boolean true
      if f.has n "False" then return .boolean false
      let some k := (f.text (← child f n "Int")).toNat? | throw "unsupported logical numeral"
      return .numeral k
    | "ParenExpr" => expression f fuel (← node f n 0)
    | "BinExpr" =>
      unless ((f.children n).filter f.isToken).map f.kind == #["Plus"] do
        throw "unsupported logical operator"
      let #[a,b] := f.nodes n | throw "expected two operands"
      return .add (← expression f fuel a) (← expression f fuel b)
    | "CallExpr" | "UnfoldExpr" =>
      let opening := f.kind n == "UnfoldExpr"
      let call ← if opening then node f n 0 else pure n
      if f.kind call == "PathExpr" then return .unfoldVariable (← simplePath f call)
      unless f.kind call == "CallExpr" do throw "unsupported opening"
      let #[callee, args] := f.nodes call | throw "unsupported logical call"
      unless f.kind callee == "PathExpr" && f.kind args == "Args" do throw "indirect call"
      let xs ← (f.nodes args).toList.mapM (expression f fuel)
      if !opening && (f.nodes callee).size == 2 then
        let (ty,k) ← constructorPath f callee
        return .ctor ty k xs
      return .call (← simplePath f callee) xs opening
    | _ => throw "unsupported logical expression"

private def equality (f : File) (n : Nat) : Except String (Expr × Expr) := do
  let #[par] := f.nodes n | throw "expected one equality"
  let e ← child f par "BinExpr"
  unless f.kind par == "ParenExpr" && f.has e "EqEqEq" do throw "expected logical equality"
  let #[a,b] := f.nodes e | throw "expected two sides"
  return (← expression f f.elems.size a, ← expression f f.elems.size b)

private def declaration (f : File) (item : Nat) : Except String Decl := do
  if f.kind item == "EnumItem" then
    let name ← ident f item
    let #[attr,vs] := f.nodes item | throw "expected a logical enum"
    unless f.kind attr == "Bounds" && f.kind vs == "VariantList" &&
        (f.text attr).trimAscii.toString == "#[derive(Logical)]" do throw "expected derive(Logical)"
    let entries ← (f.nodes vs).toList.mapM fun v => do
      let fields ← match f.nodes v with
        | #[] => pure []
        | #[payload] => do
          unless f.kind payload == "TupleType" do throw "expected tuple variant"
          (f.nodes payload).toList.mapM (scalar f)
        | _ => throw "unsupported variant"
      return (name ++ "::" ++ (← ident f v), fields)
    return ⟨name, [], .variants entries⟩
  if f.kind item == "FnItem" && f.has item "Logic" then
    if let some a := f.child item "Attr" then
      if (← ident f a) == "decreases" then return ⟨← ident f item, [], .measure⟩
  unless f.kind item == "FnItem" && f.has item "Logic" &&
      (f.children item).all (fun i => ["Logic","Fn","Ident","Params","Arrow","Ret","Block"].contains (f.kind i))
    do throw "expected a plain free logic function"
  let params ← (f.nodes (← child f item "Params")).toList.mapM fun p => do
    unless (f.children p).map f.kind == #["Ident","Colon","PathType"] do
      throw "expected a simple logical parameter"
    pure (← ident f p, ← scalar f (← node f p 0))
  let name ← ident f item
  let ret ← node f (← child f item "Ret") 0
  let body ← tailExpr f (← child f item "Block")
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
  unless items.any (fun n => f.kind n == "FnItem" && f.has n "Logic") do
    throw "no logic functions"
  let decls ← items.mapM (declaration f)
  -- Do not turn an unsupported type (for example Prop) into a refusal
  -- just because the reader can now parse the name of a logical enum.
  let enums := decls.filterMap fun d => match d.body with
    | .variants _ => some d.name
    | _ => none
  for d in decls do
    let types := match d.body with
      | .compute result _ => result :: d.params.map Prod.snd
      | _ => d.params.map Prod.snd
    for t in types do
      if let .named x := t then
        unless enums.contains x do throw "unsupported logical scalar"
  return decls

end Reference.Shared.JsonInput
