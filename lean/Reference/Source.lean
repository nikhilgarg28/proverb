import Reference.Parse.Grammar
import Reference.Resolve
import Reference.Check
import Proverb.CoreSpec.IRRun

/-!
A second route from **source** to an observable result. Unlike the isolated
stage comparisons there is no input from the compiler, including for names,
inferred types or the choice of operands. Start with a single module of
first-order functions on scalars. Fail on every unsupported shape, partial
check, invalid translation or stuck run. Only the front end can reject a
source program. This is executable test tooling, outside the trust base.
-/
namespace Reference.Source

open Proverb.CoreSpec Proverb.CoreSpec.Kernel

abbrev Body := Stmt KTm KTy
abbrev Value := Operand KTm KTy
abbrev Signature := FnSig KTm KTy

structure Input where
  file : SFile
  names : Std.HashMap Nat Types.RDef
  facts : Std.HashMap Nat String

structure Translation where
  primitives : List (String × Signature) := []
  steps : Array String := #[]

abbrev M := StateT Translation (Except String)

-- plumbing: records execution for the comparison
def mark (step : String) : M Unit :=
  modify fun s => { s with steps := s.steps.push step }

-- spec: types.primitive
def scalar (t : String) : M Ty := do
  if t == "bool" then return .bool
  unless ["u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"].contains t do
    throw s!"unsupported type {t}"
  return .int (t.drop 1).toString.toNat! (t.startsWith "i") false

-- spec: types.primitive
def inferred (p : Input) (n : Nat) (kind := "expr") : M Ty := do
  let some fact := p.facts[n]? | throw s!"missing {kind} type at {n}"
  let [k, t] := fact.splitOn " " | throw s!"unsupported type fact {fact}"
  unless k == kind do throw s!"expected {kind}, got {fact}"
  scalar t

-- spec: mod.names.lookup
def ref (p : Input) (n : Nat) : M Types.RDef := do
  let f := p.file
  let #[seg] := f.nodes n | throw "qualified path"
  let #[id] := f.children seg | throw "generic path"
  let some d := p.names[id]? | throw "unresolved path"
  return d

-- Keep the continuation explicit. A call's arguments execute left to right,
-- once, and a branch gets its own continuation only in tail position.
structure Expr where
  value : Value
  before : Body → Body := id

instance : Inhabited Expr := ⟨⟨.const (.bool false), id⟩⟩

-- spec: core.check.call
def call (n : Nat) (t : Ty) (callee : String) (args : Array Expr) : Expr :=
  let tmp := s!"tmp{n}"
  let r := RVal.call { callee := .fn callee } (args.toList.map fun a => .val a.value) [] [] []
  { value := .copy (.loc tmp)
    before := fun k => args.foldr (fun a b => a.before b) (.var tmp t (.assign (.loc tmp) r k)) }

-- spec: core.check.prim
def comparison (p : Input) (n a b : Nat) (x y : Expr) : M Expr := do
  let op := String.join (((p.file.children n).filter p.file.isToken).map p.file.text).toList
  let cmp ← match op with
    | "<" => pure CmpOp.lt
    | "<=" => pure .le
    | ">" => pure .gt
    | ">=" => pure .ge
    | "==" => pure .eq
    | "!=" => pure .ne
    | _ => throw s!"unsupported operator {op}"
  mark s!"compare {op}"
  let name := s!"cmp{n}"
  let sig : Signature := { params := [("x", .val, ← inferred p a), ("y", .val, ← inferred p b)],
                           ret := .owned .bool, intrinsic := some (.cmp cmp) }
  modify fun s => { s with primitives := (name, sig) :: s.primitives }
  return call n .bool name #[x, y]

-- spec: types.literal.range core.check.literal syntax.lex.numbers
def integer (ty : Ty) (text : String) (negative : Bool) : M Expr := do
  let .int w signed false := ty | throw "expected fixed-width integer"
  let text := text.replace "_" ""
  let digits := (text.takeWhile Char.isDigit).toString
  let some v := digits.toNat? | throw "expected decimal integer"
  unless text == digits || text == digits ++ (if signed then "i" else "u") ++ toString w do
    throw s!"unsupported literal {text}"
  mark (if negative then "negative" else "integer")
  return ⟨.const (.int (if negative then -Int.ofNat v else Int.ofNat v) w signed false), id⟩

-- spec: types.primitive mod.names.lookup core.check.copy core.check.call core.check.prim
partial def expr (p : Input) (n : Nat) : M Expr := do
  let f := p.file
  let ty ← inferred p n
  match f.kind n, f.nodes n with
  | "Lit", #[] =>
    let text := f.text n
    match ty with
    | .bool =>
      unless text == "true" || text == "false" do throw "expected bool"
      mark "boolean"
      return ⟨.const (.bool (text == "true")), id⟩
    | .int .. => integer ty text false
    | _ => throw "unsupported literal"
  | "PrefixExpr", #[lit] =>
    unless f.has n "Minus" && f.kind lit == "Lit" do throw "expected a negated literal"
    integer ty (f.text lit) true
  | "PathExpr", _ =>
    let .loc d _ ← ref p n | throw "expected local"
    mark "read"
    return ⟨.copy (.loc s!"local{d}"), id⟩
  | "CallExpr", #[fn, args] =>
    unless f.kind fn == "PathExpr" && f.kind args == "Args" do throw "indirect call"
    let .item target ← ref p fn | throw "expected function"
    mark "call"
    return call n ty target (← (f.nodes args).mapM (expr p))
  | "BinExpr", #[a, b] => comparison p n a b (← expr p a) (← expr p b)
  | _, _ => throw s!"unsupported expression {f.kind n}"

-- spec: core.check.case
def branchOn (n : Nat) (cond : Expr) (yes no : Body) : Body :=
  cond.before (.case cond.value s!"h{n}" [("true", none, yes), ("false", none, no)])

-- spec: core.check.assign core.check.return core.check.case values.local values.local.scope syntax.expr.if ops.precedence.chain logic.facts.flow
partial def tailBody (p : Input) (n : Nat) : M Body := do
  let f := p.file
  match f.kind n, f.nodes n with
  | "Block", stmts =>
    let some last := stmts.back? | throw "empty block"
    let #[tail] := f.nodes last | throw "expected tail expression"
    unless f.kind last == "ExprStmt" && !f.has last "Semi" do throw "expected result"
    let mut body ← tailBody p tail
    for stmt in stmts.pop.reverse do
      let #[pat, rhs] := f.nodes stmt | throw "expected let"
      let #[d] := f.children pat | throw "expected a simple binding"
      unless f.kind stmt == "LetStmt" && f.kind pat == "IdentPat" && f.kind d == "Ident" do
        throw "unsupported statement"
      mark "let"
      let e ← expr p rhs
      let x := s!"local{d}"
      body := e.before (.var x (← inferred p d "local") (.assign (.loc x) (.use e.value) body))
    return body
  | "IfExpr", #[c, yes, no] =>
    mark "if"
    return branchOn n (← expr p c) (← tailBody p yes) (← tailBody p no)
  | "BinExpr", #[a, b] =>
    let op := ((f.children n).filter f.isToken).map f.kind
    if op == #["Amp", "Amp"] then
      mark "and"
      return branchOn n (← expr p a) (← tailBody p b) (.ret (.const (.bool false)) [])
    if op == #["Pipe", "Pipe"] then
      mark "or"
      return branchOn n (← expr p a) (.ret (.const (.bool true)) []) (← tailBody p b)
  | _, _ => pure ()
  mark "return"
  let e ← expr p n
  return e.before (.ret e.value [])

-- spec: fn.decl core.syntax.functions
def translate (env : Lean.Environment) (p : Input) : M Program := do
  let f := p.file
  let mut program : Program := { env }
  for item in f.nodes 0 do
    let #[ps, ret, body] := f.nodes item | throw "expected plain function"
    unless f.kind item == "FnItem" && f.kind ps == "Params" && f.kind ret == "Ret" &&
        f.kind body == "Block" && ((f.children item).filter f.isToken).map f.kind == #["Fn","Ident","Arrow"] do
      throw "unsupported declaration"
    let some name := f.child item "Ident" | throw "missing name"
    let key := if f.text name == "main" then "main" else s!"example/{f.path}#{item}"
    let mut args := #[]
    for param in f.nodes ps do
      let #[d, _, ty] := f.children param | throw "expected value parameter"
      unless f.kind param == "Param" && f.kind d == "Ident" && f.kind ty == "PathType" do
        throw "unsupported parameter"
      args := args.push (s!"local{d}", Mode.val, ← inferred p d "local")
    let sig : Signature := { params := args.toList, ret := .owned (← inferred p body) }
    mark "function"
    let code ← tailBody p body
    program := { program with fns := (key, sig) :: program.fns, bodies := (key, code) :: program.bodies }
  return { program with fns := (← get).primitives ++ program.fns }

end Reference.Source
