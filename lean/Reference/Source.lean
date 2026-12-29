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
  if t == "()" then return .tuple []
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
-- once, and only the selected branch executes its continuation.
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

/-- The source judgment for two already evaluated integers. A constructor
specifies the mathematical relation, without mentioning an IR operation. -/
-- spec: ops.precedence core.check.prim
inductive IntegerComparison (a b : Int) : String → Bool → Prop where
  | lt : IntegerComparison a b "<" (decide (a < b))
  | le : IntegerComparison a b "<=" (decide (a ≤ b))
  | gt : IntegerComparison a b ">" (decide (b < a))
  | ge : IntegerComparison a b ">=" (decide (b ≤ a))
  | eq : IntegerComparison a b "==" (decide (a = b))
  | ne : IntegerComparison a b "!=" (decide (a ≠ b))

-- spec: ops.precedence core.check.prim
def comparisonOp : String → Option CmpOp
  | "<" => some .lt
  | "<=" => some .le
  | ">" => some .gt
  | ">=" => some .ge
  | "==" => some .eq
  | "!=" => some .ne
  | _ => none

/-- For every spelling and pair of integers the chosen Core primitive
produces precisely the permitted result. This covers the operator choice,
not parsing, operand evaluation, or execution of the enclosing statement. -/
-- spec: ops.precedence core.check.prim
theorem comparison_valid (token : String) (a b : Int) (result : Bool) :
    (∃ op, comparisonOp token = some op ∧ Prim.cmp op a b = result) ↔
    IntegerComparison a b token result := by
  constructor
  · rintro ⟨op, h, rfl⟩
    unfold comparisonOp at h
    split at h <;> cases h <;> simp [Prim.cmp] <;> constructor
  · intro h
    cases h <;> simp [comparisonOp, Prim.cmp] <;> apply Bool.eq_iff_iff.mpr <;> simp

-- spec: core.check.prim
def comparison (p : Input) (n a b : Nat) (x y : Expr) : M Expr := do
  let op := String.join (((p.file.children n).filter p.file.isToken).map p.file.text).toList
  let some cmp := comparisonOp op | throw s!"unsupported operator {op}"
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

/-- Discarding a scalar with an explicit wildcard still evaluates the
chosen path, including all calls. Only the scalar types of this fragment
can reach this function. -/
-- spec: ops.statement.value core.check.assign core.check.case
partial def discardValue (p : Input) (n : Nat) (k : Body) : M Body := do
  let f := p.file
  match f.kind n, f.nodes n with
  | "IfExpr", #[c, yes, no] =>
    return branchOn n (← expr p c) (← discardValue p yes k) (← discardValue p no k)
  | "Block", #[stmt] =>
    let #[e] := f.nodes stmt | throw "expected one discarded expression"
    unless f.kind stmt == "ExprStmt" && !f.has stmt "Semi" do throw "expected block result"
    discardValue p e k
  | _, _ =>
    let e ← expr p n
    let tmp := s!"discard{n}"
    return e.before (.var tmp (← inferred p n) (.assign (.loc tmp) (.use e.value) k))

/-- Lower a statement before a continuation. A branch runs the rest of
the block with the values assigned along that path. The Core checker
independently checks initialization and use of the places on both paths. -/
-- spec: values.local values.local.scope core.check.assign core.check.case syntax.expr.if
partial def statement (p : Input) (n : Nat) (k : Body) : M Body := do
  let f := p.file
  match f.kind n, f.nodes n with
  | "Block", stmts =>
    let mut rest := k
    for stmt in stmts.reverse do rest ← statement p stmt rest
    return rest
  | "ExprStmt", #[e] => statement p e k
  | "IfExpr", #[c, yes, no] =>
    mark "branch statement"
    return branchOn n (← expr p c) (← statement p yes k) (← statement p no k)
  | "AssignExpr", #[lhs, rhs] =>
    unless f.kind lhs == "PathExpr" && ((f.children n).filter f.isToken).map f.kind == #["Eq"] do
      throw "expected assignment to a local"
    let .loc d _ ← ref p lhs | throw "expected local"
    mark "assign"
    let e ← expr p rhs
    return e.before (.assign (.loc s!"local{d}") (.use e.value) k)
  | "LetStmt", parts =>
    let some pat := parts[0]? | throw "expected let pattern"
    if f.kind pat == "WildPat" then
      let #[_, rhs] := parts | throw "expected wildcard initializer"
      mark "discard"
      return ← discardValue p rhs k
    let #[d] := f.children pat | throw "expected a simple binding"
    unless f.kind pat == "IdentPat" && f.kind d == "Ident" do throw "unsupported binding"
    let x := s!"local{d}"
    let ty ← inferred p d "local"
    if parts.size == 1 then
      mark "declare"
      return .var x ty k
    let #[_, rhs] := parts | throw "expected unannotated let"
    mark "let"
    let e ← expr p rhs
    return e.before (.var x ty (.assign (.loc x) (.use e.value) k))
  | _, _ => throw s!"unsupported statement {f.kind n}"

-- spec: core.check.return ops.statement.result core.check.case syntax.expr.if ops.precedence.chain logic.facts.flow
partial def tailBody (p : Input) (n : Nat) : M Body := do
  let f := p.file
  match f.kind n, f.nodes n with
  | "Block", stmts =>
    if let some last := stmts.back? then
      if f.kind last == "ExprStmt" && !f.has last "Semi" then
        let #[tail] := f.nodes last | throw "expected tail expression"
        let mut body ← tailBody p tail
        for stmt in stmts.pop.reverse do body ← statement p stmt body
        return body
    mark "unit"
    return ← statement p n (.ret (.const .unit) [])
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
    let tokens := ((f.children item).filter f.isToken).map f.kind
    let (ps, body) ← match f.nodes item, tokens with
      | #[ps, ret, body], #["Fn", "Ident", "Arrow"] =>
        unless f.kind ret == "Ret" do throw "expected result type"
        pure (ps, body)
      | #[ps, body], #["Fn", "Ident"] => pure (ps, body)
      | _, _ => throw "expected plain function"
    unless f.kind item == "FnItem" && f.kind ps == "Params" && f.kind body == "Block" do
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
