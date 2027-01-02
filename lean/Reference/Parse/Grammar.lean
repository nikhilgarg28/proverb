import Reference.Parse.Lex

/-!
# The grammar, as a reference for the compiler's parser

Tokens to a syntax tree, for a source file of a package (explicit modules:
`mod`, `use` trees, `pub(..)` paths, attributes on expressions, types and
patterns). Written from the grammar chapter (`spec/30`, `syntax.*`); the
tree it builds has the compiler's shape, so that the two can be compared
node for node: a node kind is named as the compiler names it in a printed
tree (`FnItem`, `BinExpr`, ...).

A text is read up to its first error. `cargo xtask lean-compare parse`
then checks:

* a text the compiler parses with no error gives the same tree here, every
  node and token with the same kind and bytes;
* a text the compiler reports an error in gets an error here too, and the
  code and place of this one are among the compiler's.

Error recovery, and everything said after the first error, is the
compiler's own and not modelled.

This is tooling. It is not part of what is proved, and its functions need
not be total.
-/

namespace Reference.Parse.Grammar

open Reference.Parse

/-- What reading records, in order. `op` starts a node; if `parent` is not
zero, the node that starts that many events later is its parent, opened
after this one was finished, to wrap it. -/
inductive Ev where
  | op (kind : String) (parent : Nat)
  | cl
  | tk
  | skip
  deriving Inhabited

/-- The first error: its code (`P0010` is 10) and the byte its first label
starts at. -/
structure PErr where
  code : Nat
  at_ : Nat
  deriving Inhabited, Repr

structure PS where
  src : ByteArray
  toks : Array Tok
  pos : Nat := 0
  evs : Array Ev := #[]
  /-- in the head of `if`, `while`, `for`, `match` and `using`, a `{` after
  a path opens the body, not a struct literal -/
  noStruct : Bool := false
  /-- in the head of a `using` block, an `as` ends the expression and begins
  the pattern (`ops.using.as`) -/
  noCast : Bool := false
  /-- a `by` at this depth belongs to the construct around the expression
  being read: after a proof that `by` gave (`ops.by.where`) -/
  outerBy : Bool := false
  /-- whether a type is read that ends the result of a function or of a
  function pointer type, whose contract a `needs` or `gives` after it is -/
  inResult : Bool := false
  /-- elements read in the innermost list that counts them -/
  count : Nat := 0
  /-- whether the innermost list of positional patterns has had its `..` -/
  restSeen : Bool := false
  /-- elements of the innermost list of positional patterns, and whether a
  `,` follows the last -/
  patCount : Nat := 0
  patTrailing : Bool := false
  /-- whether the expression about to be read is a link of the condition
  of `if` or `while`, where `let p = e` may stand (`ops.match.if-let`) -/
  link : Bool := false
  /-- whether the path type about to be read is the trait of a bound,
  whose type arguments may fix its associated types (`N = U`) -/
  boundArgs : Bool := false
  /-- whether the innermost type arguments have fixed an associated type -/
  bindingSeen : Bool := false
  /-- whether the expression read last is a `let` link, or links joined by
  `&&` one of which is -/
  hadLet : Bool := false
  /-- The written result or local annotation determines the grammar
  between backquotes (`macro.template`). -/
  macroResult : Option String := none
  inQuote : Bool := false
  /-- Simple locals and their written categories, newest first. -/
  codeLocals : List (String × Option String) := []
  /-- Only a fill at the start of a statement can omit its false arm. -/
  statementFill : Option Nat := none

abbrev P := ExceptT PErr (StateM PS)

/-- One element of the tree: a node or a token. -/
structure Elem where
  kind : String
  token : Bool
  start : Nat
  stop : Nat
  next : Nat
  deriving Inhabited, Repr

-- Codes (`diagnostics/`).
def EXPECTED := 10
def UNCLOSED := 11
def STRAY := 12
def MISSING_SEMI := 13
def CHAINED := 14
def CHAINED_RANGE := 19
def TURBOFISH := 15
def RUST_WORD := 16
def OLD_SPELLING := 17
def BAD_CONFIGURATION := 18
def PROOF_ENDS := 21
def BINDING_PLACE := 22
def BAD_FORMAT := 7

-- Reading.

def tok (k : Nat) : P Tok := do
  let s ← get
  return s.toks[min (s.pos + k) (s.toks.size - 1)]!

def nth (k : Nat) : P String := return (← tok k).kind
def at_ (kind : String) : P Bool := return (← nth 0) == kind
def atAny (ks : List String) : P Bool := return ks.contains (← nth 0)

def textOf (k : Nat) : P String := do
  let t ← tok k
  let s ← get
  return (String.fromUTF8? (s.src.extract t.start t.stop)).getD ""

def atWord (k : Nat) (w : String) : P Bool := do
  return (← nth k) == "Ident" && (← textOf k) == w

/-- Whether the token `k` ahead touches the one after it. -/
def joint (k : Nat) : P Bool := do
  return (← tok k).stop == (← tok (k + 1)).start && (← nth (k + 1)) != "Eof"

def tokBefore : P Tok := do
  let s ← get
  return s.toks[s.pos - 1]!

def prevEnd : P Nat := do
  let s ← get
  return if s.pos == 0 then 0 else s.toks[s.pos - 1]!.stop

/-- The index of the token that closes the bracket at the token `i`. A closer
pairs with the nearest open bracket of its kind; the brackets left open
inside it have no pair. -/
def closerOf (toks : Array Tok) (i : Nat) : Option Nat := Id.run do
  let mut opened : List (Nat × String) := []
  for j in [0:toks.size] do
    let kind := toks[j]!.kind
    if ["LParen", "LBracket", "LBrace", "TemplateOpen"].contains kind then
      opened := (j, kind) :: opened
    let opener := match kind with
      | "RParen" => "LParen"
      | "RBracket" => "LBracket"
      | "RBrace" => "LBrace"
      | "TemplateClose" => "TemplateOpen"
      | _ => ""
    match opened.dropWhile (·.2 != opener) with
    | (k, _) :: rest =>
      if k == i then return some j
      opened := rest
    | [] => pure ()
  return none

def setNoStruct (b : Bool) : P Unit := modify fun s => { s with noStruct := b }
def noStruct : P Bool := return (← get).noStruct

/-- Whether the current token is the word that begins a closure's `needs(..)`
(`syntax.closure.needs`): the body's `{` follows the list, and is not the one
that begins the block of a `match` or an `if`. -/
def atClosureNeeds : P Bool := do
  if (← noStruct) || !(← atWord 0 "needs") || (← nth 1) != "LParen" then return false
  let s ← get
  match closerOf s.toks (s.pos + 1) with
  | some close => return s.toks[close + 1]!.kind == "LBrace"
  | none => return false

/-- Inside brackets of their own, `{` after a path is a struct literal, `as`
a cast, `by` a proof slot, and a contract after a function pointer type its
own again. What was in force before. -/
def enterBrackets : P (Bool × Bool × Bool × Bool) := do
  let s ← get
  set { s with noStruct := false, noCast := false, outerBy := false, inResult := false }
  return (s.noStruct, s.noCast, s.outerBy, s.inResult)

def leaveBrackets (b : Bool × Bool × Bool × Bool) : P Unit :=
  modify fun s =>
    { s with noStruct := b.1, noCast := b.2.1, outerBy := b.2.2.1, inResult := b.2.2.2 }

def outerBy : P Bool := return (← get).outerBy

/-- Reads with `by` belonging to the construct around what `read` reads. -/
def withOuterBy (read : P α) : P α := do
  let before ← outerBy
  modify fun s => { s with outerBy := true }
  let out ← read
  modify fun s => { s with outerBy := before }
  return out

-- Building.

def openN : P Nat :=
  modifyGet fun s => (s.evs.size, { s with evs := s.evs.push (.op "Error" 0) })

def close (m : Nat) (kind : String) : P Nat := do
  modify fun s =>
    let e := match s.evs[m]! with
      | .op _ p => Ev.op kind p
      | e => e
    { s with evs := (s.evs.set! m e).push .cl }
  return m

def abandon : P Unit := modify fun s => { s with evs := s.evs.pop }

/-- Start a node that will contain the finished node `c`. -/
def openBefore (c : Nat) : P Nat := do
  let m ← openN
  modify fun s =>
    let e := match s.evs[c]! with
      | .op k _ => Ev.op k (m - c)
      | e => e
    { s with evs := s.evs.set! c e }
  return m

def bump : P Unit := do
  if !(← at_ "Eof") then
    modify fun s => { s with evs := s.evs.push .tk, pos := s.pos + 1 }

def bumpN : Nat → P Unit
  | 0 => pure ()
  | n + 1 => do bump; bumpN n

def eat (kind : String) : P Bool := do
  if ← at_ kind then bump; return true
  return false

-- Errors.

def fail (code at_ : Nat) : P α := throw { code, at_ }

/-- Something is missing where the current token is. -/
def expected : P α := do fail EXPECTED (← tok 0).start

def expect (kind : String) : P Unit := do
  if !(← eat kind) then expected

/-- A mark that ends or separates something, missing just after the last
token. -/
def expectAfter (kind : String) : P Unit := do
  if !(← eat kind) then fail EXPECTED (← prevEnd)

/-- A bracket opened at `o` is never closed. -/
def unclosed (o : Tok) : P α := fail UNCLOSED o.start

/-- The current token in an `Error` node: a step that the parser takes
without reporting anything (a list element that read nothing). -/
def skip : P Unit := do
  let m ← openN
  bump
  discard <| close m "Error"

-- Which tokens start what.

def itemStart : List String :=
  ["Fn", "Struct", "Enum", "Union", "Trait", "Impl", "Use", "Static", "Pub", "Logic",
   "Trusted", "Prop"]

def atAttribute : P Bool := return (← at_ "Hash") && (← nth 1) == "LBracket"

/-- `mod` or `unsafe`: words that start a declaration in Rust. -/
def wordFromRust : P (Option String) := do
  if !(← at_ "Ident") || !["Ident", "LBrace", "Fn", "Impl"].contains (← nth 1) then
    return none
  let w ← textOf 0
  return if w == "mod" || w == "unsafe" then some w else none

/-- `open logic`: `open` is a word only before `logic`
(`syntax.lex.contextual`, `logic.fn.open`). -/
def atOpenLogic : P Bool := do
  return (← atWord 0 "open") && (← nth 1) == "Logic"

/-- `spec mod name`: `spec` is a word only here (`syntax.lex.contextual`). -/
def atSpecMod : P Bool := do
  return (← atWord 0 "spec") && (← atWord 1 "mod") && (← nth 2) == "Ident"

/-- `impl mod name`: a module's implementation block (`mod.spec.syntax`). -/
def atImplMod : P Bool := do
  return (← at_ "Impl") && (← atWord 1 "mod") && (← nth 2) == "Ident"

def atDeriveItem : P Bool := do
  return (← atWord 0 "derive") && ["Ident", "ColonColon"].contains (← nth 1)

def atItemStart : P Bool := do
  return (← atAny itemStart)
    || (← atAny ["Type", "Const", "Extern", "OldInterface", "Import"])
    || (← atAttribute)
    || (← atDeriveItem)
    || ((← atWord 0 "derive") && (← nth 1) == "Impl")
    || ((← atWord 0 "perm") && (← nth 1) == "Ident")
    || (← atOpenLogic)
    || (← atSpecMod)
    || ((← atWord 0 "macro") && (← nth 1) == "Fn")
    || (← wordFromRust).isSome

def atItemInBlock : P Bool := do
  return ((← atWord 0 "macro") && (← nth 1) == "Fn") || (← atAny ["Fn", "Trusted", "Struct", "Enum", "Union", "Trait", "Impl", "Use",
      "Static", "Const", "Pub", "OldInterface", "Import"])
    || ((← at_ "Logic") && (← nth 1) == "Fn")
    || ((← atOpenLogic) && (← nth 2) == "Fn")

/-- Whether attributes stand here, and a declaration after them. -/
partial def attributePrecedesItem : P Bool := do
  let rec scan (off : Nat) : P (Option Nat) := do
    if (← nth off) == "Hash" && (← nth (off + 1)) == "LBracket" then
      let rec inner (off depth : Nat) : P (Option Nat) := do
        if depth == 0 then return some off
        match ← nth off with
        | "LBracket" => inner (off + 1) (depth + 1)
        | "RBracket" => inner (off + 1) (depth - 1)
        | "Eof" => return none
        | _ => inner (off + 1) depth
      match ← inner (off + 2) 1 with
      | none => return none
      | some o => scan o
    else return some off
  match ← scan 0 with
  | none => return true
  | some off =>
    let k ← nth off
    return off != 0 && (itemStart.contains k
      || ["Type", "Const", "Extern", "OldInterface", "Import"].contains k)

def anchored : P Bool := do
  return ((← at_ "ColonColon") && (← nth 1) == "Ident")
    || ((← at_ "SelfLower") && (← nth 1) == "ColonColon")

/-- `const` before a pointer type in a C import block (`trust.import.types`):
a mark on the path type that follows; name resolution says where it may stand. -/
def atConstMark : P Bool := do
  return (← at_ "Const") && ["Ident", "SelfUpper", "ColonColon"].contains (← nth 1)

def atTypeStart : P Bool := do
  return (← atAny ["Ident", "SelfUpper", "Bang", "Amp", "At", "LBracket", "LParen", "Fn", "Dollar",
      "Extern", "Pipe", "Lt"]) || (← anchored) || (← atConstMark)

def atTypeElement : P Bool := return (← atTypeStart) || (← atAttribute)

/-- Whether a component of a tuple type begins here: a type element, or
`name:` (`syntax.type.tuple.dependent`). -/
def atTupleComponent : P Bool := do
  return (← atTypeElement) || ((← at_ "Ident") && (← nth 1) == "Colon")

/-- Whether the token `n` ahead can begin the end of a range pattern
(`ops.pat.range`). -/
def atRangeEndStart (n : Nat) : P Bool := do
  match ← nth n with
  | "Int" | "Float" | "Char" | "Ident" | "SelfUpper" => pure true
  | "Minus" => return ["Int", "Float"].contains (← nth (n + 1))
  | "ColonColon" => return (← nth (n + 1)) == "Ident"
  | _ => pure false

def atPatStart : P Bool := do
  return (← atAny ["Ident", "Underscore", "Int", "Float", "Str", "Char", "True", "False", "Dollar",
      "Minus", "Mut", "Amp", "LParen", "LBracket", "SelfUpper", "DotDotEq"])
    || ((← at_ "DotDot") && (← atRangeEndStart 1)) || (← anchored)

def atPatternElement : P Bool :=
  return (← atPatStart) || (← at_ "DotDot") || (← atAttribute)

def atExprStart : P Bool := do
  return (← atAny ["Ident", "Int", "Float", "Str", "FormatStart", "Char", "Underscore",
      "LParen", "LBrace", "LBracket", "Minus", "Bang", "Star", "Amp", "Pipe", "DotDot", "True",
      "False", "If", "Match", "While", "Loop", "For", "Return", "Break", "Continue", "Move",
      "Forall", "Exists", "Prove", "Unfold", "Using", "Try", "Asm", "SelfLower", "SelfUpper", "Lt"])
    || (← atAttribute) || ((← at_ "ColonColon") && (← nth 1) == "Ident")
    || (← atAny ["TemplateOpen", "Dollar"])

def atGenericArg : P Bool := do
  return (← atTypeStart) || (← atAny ["Int", "Str", "Char", "True", "False", "Minus", "LBrace"])

def atBlockLike : P Bool := atAny ["If", "Match", "While", "Loop", "For", "LBrace", "Using", "Try", "Asm"]

/-- `h: let`, a named `let .. else` (`ops.match.named.let`). -/
def namedLet : P Bool := do
  return (← at_ "Ident") && (← nth 1) == "Colon" && (← nth 2) == "Let"

def atStmtStart : P Bool := do
  return (← atAny ["Let", "OldRewrite"]) || (← namedLet) || (← atItemInBlock) || (← atExprStart)

/-- Whether the current token cannot be inside a list closed by `c`. -/
def givesUpList (c : String) : P Bool := do
  let k ← nth 0
  return k == "Eof"
    || (k != c && ["RParen", "RBracket", "RBrace"].contains k)
    || (k == "Semi" && c != "RBrace")
    || itemStart.contains k
    || ["Let", "Return", "While", "For", "Loop"].contains k

/-- Whether the `(` here opens a list with an entry `name: T`: the indices of
a permission, not the fields of a tuple struct. -/
partial def atIndexedList : P Bool := do
  let rec go (k depth : Nat) (prev : String) : P Bool := do
    let here ← nth k
    if ["LParen", "LBracket", "LBrace", "Lt"].contains here then go (k + 1) (depth + 1) here
    else if ["RParen", "RBracket", "RBrace", "Gt"].contains here then
      let d := depth - 1
      if d == 0 then return false
      go (k + 1) d here
    else if here == "Eof" || here == "Semi" then return false
    else if here == "Ident" && depth == 1 && (prev == "LParen" || prev == "Comma")
        && (← nth (k + 1)) == "Colon" then return true
    else go (k + 1) depth here
  go 0 0 "Eof"

-- Operators.

structure Infix where
  left : Nat
  right : Nat
  tokens : Nat
  /-- `Assign`, `Range`, `Compare`, `Cast` or `Other` -/
  cls : String

def infixOp : P (Option Infix) := do
  -- two of `<`, `>`, `&`, `|` that touch are one operator
  let joined (n : Nat) (k : String) : P Bool := do
    for i in [0:n] do
      if !(← joint i) then return false
    return (← nth n) == k
  let op (l r t : Nat) (c : String) : Option Infix := some ⟨l, r, t, c⟩
  match ← nth 0 with
  | "Eq" | "PlusEq" | "MinusEq" | "StarEq" | "SlashEq" | "PercentEq" | "CaretEq" =>
    return op 2 1 1 "Assign"
  | "DotDot" | "DotDotEq" => return op 4 5 1 "Range"
  | "Implies" => return op 9 8 1 "Other"
  | "EqEq" | "Ne" | "EqEqEq" | "NeEq" => return op 14 15 1 "Compare"
  | "Lt" =>
    if (← joined 1 "Lt") && (← joined 2 "Eq") then return op 2 1 3 "Assign"
    if ← joined 1 "Lt" then return op 22 23 2 "Other"
    if ← joined 1 "Implies" then return op 6 7 2 "Other"
    if ← joined 1 "Eq" then return op 14 15 2 "Compare"
    return op 14 15 1 "Compare"
  | "Gt" =>
    if (← joined 1 "Gt") && (← joined 2 "Eq") then return op 2 1 3 "Assign"
    if ← joined 1 "Gt" then return op 22 23 2 "Other"
    if ← joined 1 "Eq" then return op 14 15 2 "Compare"
    return op 14 15 1 "Compare"
  | "Pipe" =>
    if ← joined 1 "Pipe" then return op 10 11 2 "Other"
    if ← joined 1 "Eq" then return op 2 1 2 "Assign"
    return op 16 17 1 "Other"
  | "Amp" =>
    if ← joined 1 "Amp" then return op 12 13 2 "Other"
    if ← joined 1 "Eq" then return op 2 1 2 "Assign"
    return op 20 21 1 "Other"
  | "Caret" => return op 18 19 1 "Other"
  | "Plus" | "Minus" => return op 24 25 1 "Other"
  | "Star" | "Slash" | "Percent" => return op 26 27 1 "Other"
  | "As" => return op 28 28 1 "Cast"
  | _ => return none

def PREFIX := 29

-- Built-in forms (`builtin.syntax`).

/-- What a form takes in its parentheses: `none`, `exprs min max`, `format`
or `predicate`, `offset` (a type and field), or `matchArgs` (an expression,
a pattern, a guard). -/
inductive Args where
  | none
  | exprs (min max : Nat)
  | format
  | predicate
  | offset
  | matchArgs

def forms : List (String × String × Args) :=
  [("offset_of", "OffsetExpr", .offset),
   ("snap", "SnapExpr", .exprs 1 1), ("model", "ModelExpr", .exprs 1 1),
   ("final", "FinalExpr", .exprs 1 1), ("held", "HeldExpr", .exprs 1 1),
   ("assume", "AssumeExpr", .exprs 1 1), ("decide", "DecideExpr", .exprs 1 1),
   ("classical", "ClassicalExpr", .exprs 1 1),
   -- counted where the names are resolved (`logic.strategy.names`)
   ("names", "NamesExpr", .exprs 0 1000000000),
   ("cfg", "CfgExpr", .predicate),
   ("abort", "AbortExpr", .none), ("debug", "DebugExpr", .format),
   ("assert", "AssertExpr", .exprs 1 2), ("assert_eq", "AssertEqExpr", .exprs 2 3),
   ("matches", "MatchesExpr", .matchArgs)]

def isBuiltin (name : String) : Bool :=
  forms.any (·.1 == name) || name == "prove" || name == "unfold"

/-- `text.fmt.holes`: `[[fill] align] [+] [#] [0] [width] [.precision] [type]`. -/
def validFormat (spec : String) : Bool := Id.run do
  let align (c : Char) := c == '<' || c == '^' || c == '>'
  let mut rest := spec.toList
  match rest with
  | fill :: a :: tl =>
    if align a && fill != '{' && fill != '}' then rest := tl
    else if align fill then rest := a :: tl
  | [a] => if align a then rest := []
  | [] => pure ()
  for mark in ['+', '#', '0'] do
    match rest with
    | c :: tl => if c == mark then rest := tl
    | [] => pure ()
  rest := rest.dropWhile Char.isDigit
  match rest with
  | '.' :: tl =>
    let n := (tl.takeWhile Char.isDigit).length
    if n == 0 then return false
    rest := tl.drop n
  | _ => pure ()
  return rest == [] || rest == ['?'] || rest == ['x'] || rest == ['X'] || rest == ['b']
    || rest == ['e']

/-- A configuration predicate (`cfg.helpers`) in tokens from `i`: the index
after it, or `none` if it is not one. -/
partial def cfgPredicate (src : ByteArray) (ts : Array Tok) (i depth : Nat) : Option Nat := do
  let kind (j : Nat) := if h : j < ts.size then ts[j].kind else "Eof"
  if depth ≥ 128 then none
  if kind i == "True" || kind i == "False" then return i + 1
  if kind i != "Ident" then none
  let name := (String.fromUTF8? (src.extract ts[i]!.start ts[i]!.stop)).getD ""
  let i := i + 1
  if kind i == "Eq" then
    if kind (i + 1) != "Str" then none
    return i + 2
  if kind i != "LParen" then return i
  let mut j := i + 1
  let mut count := 0
  while kind j != "RParen" do
    j ← cfgPredicate src ts j (depth + 1)
    count := count + 1
    if kind j == "Comma" then j := j + 1 else break
  if kind j != "RParen" then none
  if name == "all" || name == "any" || (name == "not" && count == 1) then return j + 1
  none

/-- The arguments of `cfg!(..)`: one predicate, perhaps a `,` after it. -/
def cfgArguments (text : ByteArray) : Bool :=
  let (ts, _, _) := lex text
  let kind (j : Nat) := if h : j < ts.size then ts[j].kind else "Eof"
  match cfgPredicate text ts 0 0 with
  | none => false
  | some j =>
    let j := if kind j == "Comma" then j + 1 else j
    kind j == "Eof"


def atItemMacro : P Bool := do
  return (← at_ "Ident") && (← nth 1) == "Bang" && (← nth 2) == "LParen" &&
    !isBuiltin (← textOf 0)

def templateCategory (name : String) : Option String :=
  if ["Expr", "Stmts", "Type", "Pat", "Impl", "Items", "Struct", "Enum", "Fn", "Elems", "Field", "Fields", "Inits", "Variant", "Variants", "Generics"].contains name
  then some name else none

inductive FillPosition where
  | expression | statements | members
  deriving BEq

mutual

-- Declarations.

partial def itemMacro : P Unit := do
  let m ← openN
  let call ← openN
  discard <| close call (← bangForm)
  expectAfter "Semi"
  discard <| close m "MacroInvocation"

partial def file : P Unit := do
  let m ← openN
  discard <| eat "Shebang"
  discard <| eat "Frontmatter"
  while !(← at_ "Eof") do
    if ← atItemStart then item true
    else if ← atItemMacro then itemMacro
    else if ← atAny ["RBrace", "RParen", "RBracket"] then fail STRAY (← tok 0).start
    else expected
  discard <| close m "File"

partial def moduleVisibility : P Unit := do
  let v ← openN
  bump
  if ← eat "LParen" then
    if ← eat "In" then
      if (← atWord 0 "crate") || (← atWord 0 "super") || (← at_ "SelfLower") then
        bump
        while ← eat "ColonColon" do expect "Ident"
      else expected
    else if (← atWord 0 "crate") || (← atWord 0 "super") || (← at_ "SelfLower") then bump
    else expected
    expect "RParen"
  discard <| close v "Vis"

partial def item (moduleScope : Bool) : P Unit := do
  let m ← openN
  -- where the declaration's derive list starts
  let mut derives : Option Nat := none
  while ← atAttribute do
    if (← atWord 2 "derive") && (← nth 3) == "LParen" then
      if derives.isSome then expected
      derives := some (← tok 0).start
      derive
    else attr false
  let vis ← at_ "Pub"
  if vis then moduleVisibility
  if (← at_ "Extern")
      && (["Struct", "Enum", "Union", "Type", "Prop"].contains (← nth 1) || (← atWord 1 "perm")) then
    bump
  let kind ← match ← nth 0 with
    | "Use" =>
      if (← nth 1) == "Str" then fail OLD_SPELLING (← tok 0).start else useItem
    | "Import" =>
      if (← nth 1) == "Ident" && ["Str", "LBrace"].contains (← nth 2) then
        if vis then expected
        bump
        foreignBlock
      else fail OLD_SPELLING (← tok 0).start
    | "OldInterface" => fail OLD_SPELLING (← tok 0).start
    | "Trusted" =>
      if (← nth 1) == "Struct" || (← nth 2) == "Struct" then trustedNote; structure_
      else function
    | "Logic" | "Extern" | "Fn" => function
    | "Struct" => structure_
    | "Enum" | "Union" => enumeration
    | "Trait" => interface
    | "Impl" =>
      if ← atImplMod then
        if vis then expected
        bumpN 2
        moduleRest
        pure "ImplModItem"
      else implementation
    | "Type" => typeItem
    | "Const" => if (← nth 1) == "Fn" then function else constant
    | "Static" => constant
    | "Prop" => proposition
    | "Ident" =>
      if (← atWord 0 "derive") && (← nth 1) == "Impl" then
        if ← atWord 0 "derive" then expected
        bump
        implementation
      else if ← atDeriveItem then
        let w ← openN
        bump
        discard <| close w "DeriveWord"
        discard tyNoArrow
        expect "Using"
        discard tyNoArrow
        expect "Semi"
        pure "DeriveItem"
      else if (← atWord 0 "perm") && (← nth 1) == "Ident" then proposition
      else if (← atWord 0 "macro") && (← nth 1) == "Fn" then
        if !moduleScope || (← get).inQuote then fail EXPECTED (← tok 0).start
        -- `macro fn`: the word, then a function (`macro.fn`)
        let w ← openN
        bump
        discard <| close w "MacroWord"
        discard <| namedFunction true
        pure "MacroItem"
      else if ← atOpenLogic then function
      else if ← atWord 0 "mod" then
        bump
        moduleRest
        pure "ModItem"
      else if ← atSpecMod then
        bumpN 2
        moduleRest
        pure "SpecModItem"
      else if (← wordFromRust).isSome then fail RUST_WORD (← tok 0).start
      else expected
    | _ => expected
  -- only a type has a derive list (`gen.derive`)
  if let some start := derives then
    if !["StructItem", "EnumItem", "UnionItem"].contains kind then fail EXPECTED start
  discard <| close m kind

/-- The name and the inline body or `;` of a module declaration. -/
partial def moduleRest : P Unit := do
  expect "Ident"
  if ← at_ "LBrace" then discard (itemList true) else expect "Semi"

/-- `#[...]`: its contents are kept as tokens, but for the measure of
`#[decreases(e)]`, for `#[decidable(p)]`, for the alignment of
`#[repr(align(e))]`, and for the value of a named field attribute. -/
partial def attr (field : Bool) : P Unit := do
  let m ← openN
  bump
  let o ← tok 0
  bump
  -- A proof field's check sees the preceding fields, in declaration order.
  if ← atWord 0 "check" then
    let d ← openN
    bump
    expect "LParen"
    expr
    expect "RParen"
    discard <| close d "FieldCheck"
    expect "RBracket"
    discard <| close m "Attr"
    return
  if field && (← atWord 0 "attr") && (← nth 1) == "LParen" then
    bumpN 2
    expr
    expect "RParen"
  -- `#[decreases(e)]`: the measure is an expression (logic.fn.total).
  if (← atWord 0 "decreases") && (← nth 1) == "LParen" then
    bumpN 2
    expr
    expect "RParen"
  -- `#[repr(align(e))]`: a const argument, an expression of the struct's
  -- const parameters (layout.repr.align)
  let pos := if (← atWord 2 "C") && (← nth 3) == "Comma" then 4 else 2
  if (← atWord 0 "repr") && (← nth 1) == "LParen" && (← atWord pos "align") && (← nth (pos+1)) == "LParen" then
    bumpN pos
    let align ← openN
    bumpN 2
    expr
    expect "RParen"
    discard <| close align "ReprAlign"
  -- `#[decidable(p)]`: `p` names a function (logic.decide.fn.proof).
  if ← atWord 0 "decidable" then
    let d ← openN
    bump
    if ← eat "LParen" then
      expr
      expect "RParen"
    discard <| close d "Decidable"
  let mut depth := 1
  while depth > 0 do
    match ← nth 0 with
    | "LBracket" => depth := depth + 1
    | "RBracket" => depth := depth - 1
    | "Eof" => unclosed o
    | _ => pure ()
    bump
  discard <| close m "Attr"

partial def attributes : P Unit := do
  while ← atAttribute do attr false

/-- `#[derive(A, !B)]`, the declaration's `Bounds`. -/
partial def derive : P Unit := do
  let m ← openN
  bump
  let o ← tok 0
  bumpN 3
  deriveList
  if !(← eat "RBracket") then unclosed o
  discard <| close m "Bounds"

/-- The derives of a list and its `)`. A derive named by a path may take
arguments (`gen.derive.args`). -/
partial def deriveList : P Unit := do
  repeat
    if ← atAny ["RParen", "RBracket", "Eof"] then break
    let b ← openN
    discard <| eat "Bang"
    if (← atAny ["Ident", "SelfUpper"]) || (← anchored) then
      let t ← openN
      pathTypeHere false
      discard <| close t "PathType"
      if ← at_ "LParen" then deriveArgs
    else discard tyNoArrow
    discard <| close b "Bound"
    if !(← eat "Comma") then break
  expect "RParen"

/-- `(derive(A, B))`: each argument a name with an optional list of derives. -/
partial def deriveArgs : P Unit := do
  let m ← openN
  bump
  repeat
    if !(← atExprStart) then break
    let a ← openN
    if (← at_ "Ident") && ["Eq", "LParen", "RParen", "Comma"].contains (← nth 1) then
      bump
      if ← eat "Eq" then expr
      else if ← at_ "LParen" then
        bump
        deriveList
    else expr
    discard <| close a "DeriveArg"
    if !(← eat "Comma") then break
  expect "RParen"
  discard <| close m "DeriveArgs"

/-- `import c "x.h" { .. }`, from its language on (`mod.import`). -/
partial def foreignBlock : P String := do
  expect "Ident"
  expect "Str"
  if ← at_ "LBrace" then discard (itemList false) else expected
  return "ForeignBlock"

partial def useItem : P String := do
  bump
  useTree 0 false
  expectAfter "Semi"
  return "UseItem"

partial def useTree (depth : Nat) (hasParent : Bool) : P Unit := do
  let m ← openN
  if depth ≥ 128 then expected
  if (← at_ "ColonColon") && hasParent then expected
  let mut hasPrefix := hasParent || (← at_ "ColonColon")
  discard <| eat "ColonColon"
  while ← atAny ["Ident", "SelfLower"] do
    hasPrefix := true
    bump
    if !(← eat "ColonColon") then
      if ← eat "As" then
        if !(← eat "Underscore") then expect "Ident"
      discard <| close m "UseTree"
      return
  if ← at_ "LBrace" then
    let hp := hasPrefix
    list "RBrace" "ImportList" (atAny ["Ident", "SelfLower", "ColonColon", "LBrace", "Star"])
      (useTree (depth + 1) hp)
    if ← at_ "As" then expected
  else if !(← eat "Star") then expected
  discard <| close m "UseTree"

/-- `{ declarations }`. -/
partial def itemList (moduleItems : Bool) : P String := do
  let m ← openN
  let o ← tok 0
  bump
  repeat
    if ← eat "RBrace" then break
    if ← at_ "Eof" then unclosed o
    if ← atItemStart then item moduleItems
    else if moduleItems && (← atItemMacro) then itemMacro
    else if (← at_ "Dollar") && (← nth 1) == "For" then
      let hole ← openN
      let fill ← openN
      bumpN 2
      patTop
      expect "In"
      headExpr
      let branch ← openN
      unless ← at_ "LBrace" do expected
      discard (itemList false)
      discard <| close branch "TemplateExpr"
      discard <| close fill "ForExpr"
      discard <| close hole "Splice"
    else if !moduleItems && (← get).macroResult.isSome && (← at_ "Dollar") && (← nth 1) == "If" then
      let hole ← openN
      let fill ← openN
      fillIf .members
      discard <| close fill "IfExpr"
      discard <| close hole "Splice"
    else if !moduleItems && (← get).macroResult.isSome && (← at_ "Dollar") then
      discard splice
    else if ← at_ "DotDot" then
      let e ← openN
      bump
      discard <| close e "Elided"
    else if ← atAny ["RParen", "RBracket"] then fail STRAY (← tok 0).start
    else expected
  discard <| close m "ItemList"
  return "ItemList"

/-- `trusted "reason"`, before a function or a struct of an `import`. -/
partial def trustedNote : P Unit := do
  let m ← openN
  bump
  expect "Str"
  discard <| close m "TrustedNote"

partial def function : P String := namedFunction false

partial def namedFunction (entry : Bool) : P String := do
  -- a template is read by the result this function writes; a function
  -- inside it starts over
  let outer := (← get).macroResult
  let locals := (← get).codeLocals
  modify fun s => { s with macroResult := none, codeLocals := [] }
  let kind ← functionParts entry
  modify fun s => { s with macroResult := outer, codeLocals := locals }
  return kind

partial def functionParts (entry : Bool) : P String := do
  if ← at_ "Trusted" then trustedNote
  if ← atOpenLogic then
    let m ← openN
    bump
    discard <| close m "OpenMark"
  if !(← eat "Const") then
    if !(← eat "Logic") then discard <| eat "Extern"
  expect "Fn"
  if ← at_ "Dollar" then discard splice else expect "Ident"
  if !entry && (← at_ "Dollar") then
    -- The second splice supplies the complete signature. A statement
    -- repetition in this block still belongs to the outer template.
    let signature ← openN
    discard splice
    discard <| close signature "Params"
    modify fun s => { s with macroResult := some "Stmts" }
    if ← at_ "LBrace" then discard block else expected
    return "FnItem"
  if ← at_ "Lt" then generics
  let hasInput := (← at_ "LParen") && (← nth 1) != "RParen"
  if ← at_ "LParen" then functionParams "RParen" entry else expected
  if ← eat "Arrow" then
    -- a written result of a code type gives the templates in the body
    -- their category, in a `macro fn` or in a function that builds code
    let name ← textOf 0
    let category := templateCategory name
    modify fun s => { s with macroResult := category }
    if (entry || hasInput) && (← atWord 0 "Impl") && (← nth 1) == "Lt" &&
        (← nth 2) == "Ident" && (← nth 3) == "Colon" then
      -- An ordinary helper can also receive the subject of an indexed result.
      let result ← openN
      let path ← openN
      let seg ← openN
      bump
      let args ← openN
      bump
      let pred ← openN
      discard tyNoArrow
      expect "Colon"
      bounds
      discard <| close pred "WherePred"
      expect "Gt"
      discard <| close args "GenericArgs"
      discard <| close seg "PathSeg"
      discard <| close path "PathType"
      discard <| close result "Ret"
    else ret
  repeat
    if ← at_ "Where" then whereClause
    else if (← atAttribute) && ((← atWord 2 "cfg") || (← atWord 2 "cfg_attr")) then
      let saved ← get
      let start := (← tok 0).start
      attributes
      if !(← atWord 0 "needs") && !(← atWord 0 "gives") then
        set saved
        break
      fail BAD_CONFIGURATION start
    else if (← nth 1) == "LParen" && ((← atWord 0 "needs") || (← atWord 0 "gives")) then
      contract
    else break
  if ← at_ "LBrace" then discard block
  else if !(← eat "Semi") then fail EXPECTED (← prevEnd)
  return "FnItem"

partial def ret : P Unit := do
  let m ← openN
  if (← at_ "LParen") && (← nth 1) == "Ident" && (← nth 2) == "Colon" then
    list "RParen" "NamedRet" atTupleComponent do
      -- a part may be left unnamed after the first, as in any tuple type
      -- (`syntax.type.tuple.dependent`)
      let m ← openN
      if (← at_ "Ident") && (← nth 1) == "Colon" then
        bump
        bump
      ty
      discard <| close m "Param"
  else resultTy
  discard <| close m "Ret"

/-- The type that a function's or a function pointer type's result is. -/
partial def resultTy : P Unit := do
  let before := (← get).inResult
  modify fun s => { s with inResult := true }
  ty
  modify fun s => { s with inResult := before }

/-- `needs(..)` or `gives(..)`. -/
partial def contract : P Unit := do
  let m ← openN
  let kind := if ← atWord 0 "needs" then "Needs" else "Gives"
  bump
  listHere "RParen" (return (← at_ "DotDot") || (← atTypeStart)
      || ((← at_ "Mut") && (← nth 1) == "Ident")) do
    if ← at_ "DotDot" then
      let m ← openN
      bump
      discard <| close m "Elided"
      return
    let m ← openN
    -- `mut own: Alive(k)`: an entry its body may lend by `&mut`
    if (← at_ "Mut") && (← nth 1) == "Ident" && (← nth 2) == "Colon" then bump
    if (← at_ "Ident") && (← nth 1) == "Colon" then bumpN 2
    ty
    if ← at_ "If" then fail OLD_SPELLING (← tok 0).start
    discard <| close m "ContractItem"
  discard <| close m kind

/-- `(` parameters `)`, or between bars for a closure's type. -/
partial def params (c : String) : P Unit := functionParams c false

partial def functionParams (c : String) (entry : Bool) : P Unit := do
  let quoted := !entry && c == "RParen"
  list c "Params" (return (← atAny ["Ident", "SelfLower", "Amp", "Mut"]) ||
      (quoted && (← at_ "Dollar")) || (entry && (← at_ "DotDot")) || (← atAttribute)) do
    let m ← openN
    attributes
    if ← at_ "Amp" then
      bump
      discard <| eat "Mut"
      if quoted && (← at_ "Dollar") then discard splice else expect "SelfLower"
      discard <| close m "SelfParam"
      return
    if ← at_ "SelfLower" then
      bump
      if ← eat "Colon" then ty
      discard <| close m "SelfParam"
      return
    if !entry || !(← at_ "DotDot") then discard <| eat "Mut"
    else bump
    if quoted && (← at_ "Dollar") then
      discard splice
      if !(← at_ "Colon") then
        discard <| close m "SelfParam"
        return
    else expect "Ident"
    expect "Colon"
    ty
    -- `gen.param.default`: only a generic parameter has a default
    if ← at_ "Eq" then expected
    discard <| close m "Param"

partial def generics : P Unit := do
  let m ← openN
  listEntries "Gt" atGenericEntry genericEntry
  discard <| close m "Generics"

partial def atGenericEntry : P Bool := do
  return (← atAny ["Ident", "Const"]) || (← atAttribute) ||
    ((← get).inQuote && (← at_ "Dollar"))

partial def genericEntry : P Bool := do
  let mut m := 0
  if (← get).inQuote && (← at_ "Dollar") then
    let name ← splice
    unless ← atAny ["Colon", "Eq"] do return true
    m ← openBefore name
  else
    m ← openN
    attributes
    if ← eat "Const" then
      expect "Ident"
      expect "Colon"
      ty
      genericDefault
      discard <| close m "ConstParam"
      return false
    expect "Ident"
  if ← eat "Colon" then bounds
  genericDefault
  discard <| close m "GenericParam"
  return false

partial def genericDefault : P Unit := do
  if ← eat "Eq" then
    if ← atGenericArg then genericArg else expected

/-- `A + ?B` -/
partial def bounds : P Unit := do
  let m ← openN
  repeat
    bound
    if !(← eat "Plus") then break
  discard <| close m "Bounds"

/-- One bound: `A` or `?A`. -/
partial def bound : P Unit := do
  let b ← openN
  if ← at_ "Bang" then expected
  discard <| eat "Question"
  -- the trait of a bound may fix its associated types
  let isPath ← atAny ["Ident", "SelfUpper", "ColonColon"]
  modify fun s => { s with boundArgs := isPath }
  discard tyNoArrow
  modify fun s => { s with boundArgs := false }
  discard <| close b "Bound"

partial def whereClause : P Unit := do
  let m ← openN
  bump
  repeat
    let w ← openN
    discard tyNoArrow
    expect "Colon"
    bounds
    discard <| close w "WherePred"
    if !(← eat "Comma") then break
    if !(← atTypeStart) then break
  discard <| close m "WhereClause"

/-- What follows the name of a struct, enum, union or trait, up to its body.
Whether it read the fields of a tuple struct. -/
partial def header (indices : Bool) : P Bool := do
  let mut tuple := false
  let cls := !(← at_ "Trait") && !(← at_ "OldInterface")
  let keyword ← tok 0
  bump
  if (← at_ "Dollar") && ["Struct", "Enum"].contains keyword.kind then
    discard splice
  else expect "Ident"
  if ← at_ "Lt" then generics
  if indices && (← at_ "LParen") && keyword.kind == "Struct" && !(← atIndexedList) then
    tupleFields
    tuple := true
  else if indices && (← at_ "LParen") then
    -- `struct Name(index: T) { .. }`: indices go among the generic parameters
    if keyword.kind == "Struct" then fail OLD_SPELLING keyword.start
    params "RParen"
  if ← at_ "Colon" then
    if cls then fail OLD_SPELLING (← tok 0).start
    bump
    bounds
  if ← at_ "Where" then whereClause
  return tuple

partial def structure_ : P String := do
  let tuple ← header true
  if tuple && (← at_ "LBrace") then expected
  else if ← at_ "LBrace" then fields
  else if tuple then expectAfter "Semi"
  else if !(← eat "Semi") then expected
  return "StructItem"

/-- `(V T, ..)`: the fields of a tuple struct. -/
partial def tupleFields : P Unit := do
  let o ← tok 0
  let m ← openN
  let before := (← get).evs.size
  listHere "RParen" (return (← at_ "Pub") || (← atTypeStart) || (← atAttribute)) do
    let f ← openN
    attributes
    fieldVisibility
    ty
    discard <| close f "TupleField"
  -- no field: the list is `(` then `)`
  if (← get).evs.size == before + 2 && (← tokBefore).kind == "RParen" then
    fail EXPECTED o.start
  discard <| close m "TupleFieldList"

partial def fieldVisibility : P Unit := do
  if ← at_ "Pub" then moduleVisibility

/-- `{ name: Type, .. }` -/
partial def fields : P Unit := dataList "Field"

partial def enumeration : P String := do
  let kind := if ← at_ "Enum" then "EnumItem" else "UnionItem"
  discard <| header false
  if ← at_ "LBrace" then dataList "Variant" else expected
  return kind

partial def dataList (entry : String) : P Unit := do
  if entry == "FieldInit" then
    listEntries "RBrace" (atDataEntry entry) (dataEntry entry)
    return
  let m ← openN
  listEntries "RBrace" (atDataEntry entry) (dataEntry entry)
  discard <| close m (if entry == "Field" then "FieldList" else "VariantList")

partial def atDataEntry (entry : String) : P Bool := do
  if entry == "FieldInit" then
    return (← at_ "Ident") || (← atAttribute) || ((← get).inQuote && (← at_ "Dollar"))
  if (← at_ "Ident") || ((← at_ "Dollar") && (← get).macroResult.isSome) then return true
  if entry == "Field" && (← atAny ["Pub", "DotDot"]) then return true
  atAttribute

partial def repeatEntries (body : P Unit) : P Unit := do
  let hole ← openN
  let fill ← openN
  bumpN 2
  patTop
  expect "In"
  headExpr
  let branch ← openN
  unless ← at_ "LBrace" do expected
  body
  discard <| close branch "TemplateExpr"
  discard <| close fill "ForExpr"
  discard <| close hole "Splice"

partial def elementEntry : P Bool := do
  if (← get).inQuote && (← at_ "Dollar") && (← nth 1) == "For" then
    repeatEntries (listEntries "RBrace" atExprStart elementEntry)
    return true
  expr
  return false

partial def dataEntry (entry : String) : P Bool := do
  let mut m := 0
  if (← at_ "Dollar") && (← nth 1) == "For" then
    repeatEntries (dataList entry)
    return true
  else if entry == "FieldInit" then
    let f ← openN
    attributes
    let hole := (← get).inQuote && (← at_ "Dollar")
    if hole then discard splice else expect "Ident"
    let hasValue ← eat "Colon"
    if hasValue then expr
    discard <| close f "FieldInit"
    return hole && !hasValue
  else if ← at_ "Dollar" then
    let name ← splice
    unless ← at_ (if entry == "Field" then "Colon" else "LParen") do return true
    m ← openBefore name
  else
    m ← openN
    if entry == "Field" then
      if ← eat "DotDot" then
        discard <| close m "Elided"
        return false
      while ← at_ "Hash" do attr true
      fieldVisibility
    else attributes
    if (← at_ "Dollar") && (← get).macroResult.isSome then discard splice
    else expect "Ident"
  if entry == "Field" then
    expect "Colon"
    ty
  else if ← at_ "LParen" then list "RParen" "TupleType" atTypeElement typeElement
  if entry == "Variant" && (← eat "Eq") then
    discard <| eat "Minus"
    expect "Int"
  discard <| close m entry
  return false

partial def interface : P String := do
  discard <| header false
  if ← at_ "LBrace" then discard (itemList false) else expected
  return "TraitItem"

partial def implementation : P String := do
  bump
  if ← at_ "Lt" then generics
  discard tyNoArrow
  if ← eat "For" then discard tyNoArrow
  if ← at_ "Where" then whereClause
  if ← at_ "LBrace" then discard (itemList false) else expected
  return "ImplItem"

partial def typeItem : P String := do
  bump
  expect "Ident"
  if ← at_ "Lt" then generics
  if ← eat "Colon" then bounds
  if ← eat "Eq" then ty
  expectAfter "Semi"
  return "TypeItem"

partial def constant : P String := do
  let kind := if ← at_ "Const" then "ConstItem" else "StaticItem"
  bump
  if kind == "StaticItem" then discard <| eat "Mut"
  expect "Ident"
  expect "Colon"
  ty
  expect "Eq"
  expr
  expectAfter "Semi"
  return kind

/-- `prop P(..) { Ctor(..) => { .. } .. }`, `perm K(..);` or the permission
record `perm K(..) { fields }`, which is a `StructItem`. -/
partial def proposition : P String := do
  let kind := if ← at_ "Prop" then "PropItem" else "PermItem"
  -- `perm` declarations are gone (RFC 0080 D12): the old form is one error
  if kind == "PermItem" then fail OLD_SPELLING (← tok 0).start
  if kind == "PermItem" then
    if ← atPermRecord then
      let w ← openN
      bump
      discard <| close w "PermWord"
      expect "Ident"
      if ← at_ "Lt" then generics
      params "RParen"
      fields
      return "StructItem"
  bump
  expect "Ident"
  if ← at_ "Lt" then generics
  if ← at_ "LParen" then params "RParen"
  if kind == "PropItem" && (← at_ "LBrace") then
    let o ← tok 0
    bump
    repeat
      if ← eat "RBrace" then break
      if !(← at_ "Ident") then
        if (← at_ "Eof") || (← atAny itemStart) then unclosed o
        expected
      let m ← openN
      bump
      if ← at_ "LParen" then params "RParen"
      expect "FatArrow"
      if ← at_ "LBrace" then discard block else expected
      discard <| eat "Comma"
      discard <| close m "PropCtor"
  else expectAfter "Semi"
  return kind

/-- Whether the `perm` here declares a record: indices, then `{`. A broken
head says no; it is reported when read for real. -/
partial def atPermRecord : P Bool := do
  let saved ← get
  let record ← tryCatch (do
      bump
      discard <| eat "Ident"
      if ← at_ "Lt" then generics
      if ← at_ "LParen" then
        params "RParen"
        at_ "LBrace"
      else return false)
    (fun _ => return false)
  set saved
  return record

-- Lists.

/-- A bracketed list with commas between its elements, as a node. -/
partial def list (c kind : String) (atElem : P Bool) (elem : P Unit) : P Unit := do
  let m ← openN
  listHere c atElem elem
  discard <| close m kind

/-- The same without a node of its own. The current token is the opening
bracket. -/
partial def listHere (c : String) (atElem : P Bool) (elem : P Unit) : P Unit := do
  listEntries c atElem (do elem; return false)

partial def listEntries (c : String) (atElem : P Bool) (elem : P Bool) : P Unit := do
  let o ← tok 0
  bump
  -- inside brackets, `{` after a path is a struct literal again
  let ns ← enterBrackets
  repeat
    if ← eat c then break
    if ← atElem then
      let before := (← get).pos
      let run ← elem
      if (← get).pos == before then skip
      if ← at_ c then continue
      if ← eat "Comma" then continue
      if run then continue
      if ← atElem then fail EXPECTED (← prevEnd)
    if (← givesUpList c) || (← at_ "LBrace") then unclosed o
    expected
  leaveBrackets ns

-- Types.

partial def qualifiedPath : P Unit := do
  let o ← tok 0
  bump
  ty
  expect "As"
  ty
  if !(← eat "Gt") then unclosed o
  expect "ColonColon"
  expect "Ident"
  if ← at_ "Lt" then genericArgs

partial def typeElement : P Unit := do
  if ← atAttribute then
    let a ← openN
    attributes
    ty
    discard <| close a "AttributedForm"
  else ty

/-- A component of a tuple type: a type, or `name: type`, whose name the
later components' types may mention (`syntax.type.tuple.dependent`). The
named form is a `Param`. -/
partial def tupleComponent : P Unit := do
  if (← at_ "Ident") && (← nth 1) == "Colon" then
    let m ← openN
    bump
    bump
    typeElement
    discard <| close m "Param"
  else typeElement

/-- A type. `A -> B` binds loosest. -/
partial def ty : P Unit := do
  let start := (← get).pos
  let inner ← tyNoArrow
  if (← get).pos > start && (← at_ "Arrow") then
    let m ← openBefore inner
    bump
    ty
    discard <| close m "ArrowType"

/-- What stands between a closure type's bars after an entry's name: a
type, or bounds (`syntax.any.type`). Name resolution tells a trait value's
hidden types from a closure's parameters. -/
partial def closureEntry : P Unit := do
  if (← at_ "Question")
      || ((← at_ "Bang") && ["Ident", "SelfUpper", "ColonColon"].contains (← nth 1)) then
    bounds
    return
  let start := (← get).pos
  let isPath ← atAny ["Ident", "SelfUpper", "ColonColon"]
  modify fun s => { s with boundArgs := isPath }
  let first ← tyNoArrow
  modify fun s => { s with boundArgs := false }
  if (← get).pos == start then return
  if ← at_ "Arrow" then
    let m ← openBefore first
    bump
    ty
    discard <| close m "ArrowType"
  else if ← at_ "Plus" then
    let b ← openBefore first
    let b ← close b "Bound"
    let m ← openBefore b
    while ← eat "Plus" do bound
    discard <| close m "Bounds"

/-- The surrounding node records the required category. The operand
is a normal use or splice and has the same argument grammar. -/
partial def macroOperand : P Bool := do
  if ← at_ "Dollar" then
    discard splice
    return true
  if (← at_ "Ident") && (← nth 1) == "Bang" && (← nth 2) == "LParen" &&
      !isBuiltin (← textOf 0) then
    let inner ← openN
    discard <| close inner (← bangForm)
    return true
  return false

partial def tyNoArrow : P Nat := do
  let m ← openN
  if ← macroOperand then return ← close m "MacroType"
  let kind ← match ← nth 0 with
    | "Bang" => bump; pure "NeverType"
    | "Amp" =>
      bump
      discard <| eat "Mut"
      discard tyNoArrow
      pure "RefType"
    | "At" =>
      bump
      if ← at_ "LParen" then parenExpr
      else if ← atAny ["True", "False"] then
        let l ← openN
        bump
        discard <| close l "Lit"
      else if (← at_ "Ident") || (← anchored) then
        let p ← openN
        pathTypeHere
        discard <| close p "PathType"
      else expected
      pure "ProofType"
    | "LBracket" =>
      let o ← tok 0
      bump
      let outer ← enterBrackets
      ty
      leaveBrackets outer
      let kind ← if ← eat "Semi" then exprInBrackets; pure "ArrayType" else pure "SliceType"
      if !(← eat "RBracket") then unclosed o
      pure kind
    | "LParen" =>
      listHere "RParen" atTupleComponent tupleComponent
      pure "TupleType"
    | "Fn" | "Extern" =>
      discard <| eat "Extern"
      expect "Fn"
      if ← at_ "LParen" then listHere "RParen" atTypeElement typeElement else expected
      if ← eat "Arrow" then resultTy
      -- after a result the contract is the outer signature's
      if !(← get).inResult then
        let mut left := ["needs", "gives"]
        repeat
          let mut here := none
          for word in left do
            if (← nth 1) == "LParen" && (← atWord 0 word) then here := some word
          let some word := here | break
          left := left.erase word
          contract
      pure "FnType"
    | "Pipe" =>
      -- an entry takes no attribute (`syntax.any.type`)
      listHere "Pipe" atTypeStart do
        let p ← openN
        if (← at_ "Ident") && (← nth 1) == "Colon" then bumpN 2
        closureEntry
        discard <| close p "Param"
      if ← eat "Arrow" then ty
      pure "ClosureType"
    | "Lt" => qualifiedPath; pure "QualifiedType"
    | "ColonColon" | "SelfLower" =>
      if ← anchored then pathTypeHere; pure "PathType" else expected
    | "Ident" | "SelfUpper" => pathTypeHere; pure "PathType"
    | "Const" =>
      if ← atConstMark then bump; pathTypeHere; pure "PathType" else expected
    | _ => expected
  close m kind

/-- `a::B<T>::C(t, u)`: a path, each part with its type arguments, then the
logical indices of a permission or dependent type, if `values`. -/
partial def pathTypeHere (values : Bool := true) : P Unit := do
  let bindings := (← get).boundArgs
  modify fun s => { s with boundArgs := false }
  discard <| eat "ColonColon"
  repeat
    let seg ← openN
    bump
    if ← at_ "Lt" then genericArgsWith bindings
    discard <| close seg "PathSeg"
    if !((← at_ "ColonColon") && ["Ident", "SelfUpper", "Lt"].contains (← nth 1)) then break
    bump
    -- `::<` is Rust's spelling of type arguments
    if ← at_ "Lt" then fail TURBOFISH ((← prevEnd) - 2)
  if values && (← at_ "LParen") then args "ValueArgs"

partial def genericArgs : P Unit := genericArgsWith false

/-- Type arguments, then `N = U` fixing an associated type, which is
written only in a bound's trait (`syntax.generics`). -/
partial def genericArgsWith (bindings : Bool) : P Unit := do
  let outer := (← get).bindingSeen
  modify fun s => { s with bindingSeen := false }
  list "Gt" "GenericArgs" atGenericArg do
    if (← at_ "Ident") && (← nth 1) == "Eq" then
      modify fun s => { s with bindingSeen := true }
      typeBinding bindings
    else
      if (← get).bindingSeen then fail BINDING_PLACE (← tok 0).start
      genericArg
  modify fun s => { s with bindingSeen := outer }

/-- `N = U`: the associated type `N` of a bound's trait is `U`. -/
partial def typeBinding (allowed : Bool) : P Unit := do
  let m ← openN
  if !allowed then fail BINDING_PLACE (← tok 0).start
  bumpN 2
  ty
  discard <| close m "TypeBinding"

/-- A generic argument, or a generic parameter's default: a type, a literal
or a block. -/
partial def genericArg : P Unit := do
  if ← atAny ["Int", "Str", "Char", "True", "False", "Minus"] then literal
  else if ← at_ "LBrace" then discard block
  else ty

-- Patterns.

/-- A pattern with alternatives at its top, `p | q` (`ops.pat.or`). -/
partial def patTop : P Unit := do
  let first ← pat
  if (← at_ "Pipe") && !(← joint 0) then
    let m ← openBefore first
    while (← at_ "Pipe") && !(← joint 0) do
      bump
      if ← atPatStart then discard pat else expected
    discard <| close m "OrPat"

/-- One alternative. After a single name, `x @ p` binds the value `p`
matches (`ops.pat.bind`); after any other pattern, `@` names a proof. -/
partial def pat : P Nat := do
  let (inner, kind) ← patRange
  if !(← at_ "At") then return inner
  let m ← openBefore inner
  bump
  if kind == "IdentPat" then
    if ← atPatStart then discard pat else expected
    close m "BindPat"
  else
    -- one name for the proof, or `(h1, .., hn)`, one for each part
    -- (`logic.prop.match.parts`)
    if (← at_ "LParen") && (← nth 1) != "RParen" then
      listHere "RParen" (atAny ["Ident", "Underscore"]) bump
    else if !(← eat "Ident") then
      if !(← eat "Underscore") then expected
    close m "WitnessPat"

/-- A pattern, or a range (`ops.pat.range`), each end a literal or a path. -/
partial def patRange : P (Nat × String) := do
  if ← atAny ["DotDot", "DotDotEq"] then
    let m ← openN
    bump
    if ← atRangeEndStart 0 then rangeEnd else expected
    return (← close m "RangePat", "RangePat")
  let (start, kind) ← patInner
  if (← atAny ["DotDot", "DotDotEq"]) && ["LitPat", "IdentPat", "PathPat"].contains kind then
    let m ← openBefore start
    let inclusive ← at_ "DotDotEq"
    bump
    if ← atRangeEndStart 0 then rangeEnd
    else if inclusive then expected
    return (← close m "RangePat", "RangePat")
  return (start, kind)

partial def rangeEnd : P Unit := do
  let (_, kind) ← patInner
  if !["LitPat", "IdentPat", "PathPat"].contains kind then expected

partial def patternElement : P Unit := do
  if ← atAttribute then
    let a ← openN
    attributes
    patTop
    discard <| close a "AttributedForm"
  else patTop

/-- `<S, _>` after `::` in a pattern: a name or `_` for each hidden type
or logical value of a trait value, in order. -/
partial def anyNames : P Unit :=
  list "Gt" "AnyNames" (return (← at_ "Underscore") || (← atTypeStart)) do
    if (← atAny ["Ident", "Underscore"]) && ["Comma", "Gt"].contains (← nth 1) then bump
    else expected

/-- `(p, .., q)` or `[p, .., q]`: `..` at most once, and in a slice
`rest @ ..` binds the parts it stands for. Whether the list is one pattern
with no `,` and no `..`, which in parentheses is that pattern. -/
partial def positionalPatterns (close_ : String) : P Bool := do
  let outer := ((← get).restSeen, (← get).patCount, (← get).patTrailing)
  modify fun s => { s with restSeen := false, patCount := 0, patTrailing := false }
  listHere close_ atPatternElement do
    modify fun s => { s with patCount := s.patCount + 1 }
    let bindsRest := ((← at_ "Ident") && (← nth 1) == "At" && (← nth 2) == "DotDot")
      || ((← at_ "Mut") && (← nth 1) == "Ident" && (← nth 2) == "At" && (← nth 3) == "DotDot")
    let bareRest := (← at_ "DotDot") && !(← atRangeEndStart 1)
    if !bindsRest && !bareRest then
      patternElement
    else
      let m ← openN
      if (← get).restSeen then expected
      modify fun s => { s with restSeen := true }
      if bindsRest then
        let n ← openN
        discard <| eat "Mut"
        bump
        discard <| close n "IdentPat"
        bump
        let r ← openN
        bump
        discard <| close r "RestPat"
        discard <| close m "BindPat"
      else
        bump
        discard <| close m "RestPat"
    let trailing ← at_ "Comma"
    modify fun s => { s with patTrailing := trailing }
  let st ← get
  let paren := st.patCount == 1 && !st.patTrailing && !st.restSeen
  modify fun s => { s with restSeen := outer.1, patCount := outer.2.1, patTrailing := outer.2.2 }
  return paren

partial def patInner : P (Nat × String) := do
  let m ← openN
  if ← macroOperand then return (← close m "MacroPat", "MacroPat")
  let k ← do if ← anchored then pure "Ident" else nth 0
  let kind ← match k with
    | "Underscore" => bump; pure "WildPat"
    | "Int" | "Float" | "Str" | "Char" | "True" | "False" => bump; pure "LitPat"
    | "Minus" =>
      if ["Int", "Float"].contains (← nth 1) then bumpN 2; pure "LitPat" else expected
    | "Mut" => bump; expect "Ident"; pure "IdentPat"
    | "Amp" =>
      bump
      discard <| eat "Mut"
      discard pat
      pure "RefPat"
    | "LParen" =>
      -- `(p)` is `p` in brackets; `()`, `(p,)` and `(p, q)` are tuples
      if ← positionalPatterns "RParen" then pure "ParenPat" else pure "TuplePat"
    | "LBracket" =>
      discard <| positionalPatterns "RBracket"
      pure "SlicePat"
    | "Ident" | "SelfUpper" =>
      let absolute ← eat "ColonColon"
      -- before the body of a `using`, a `{` is the body's
      let brace := (← nth 1) == "LBrace" && !(← noStruct)
      -- in a pattern `<` after a name always begins its type arguments
      let single := !absolute && !["ColonColon", "LParen", "Lt"].contains (← nth 1) && !brace
      bump
      if single then pure "IdentPat"
      else
        if ← at_ "Lt" then genericArgs
        -- `::<S, _>` names the hidden types of a trait value (`syntax.any.pattern`)
        let mut names := false
        while ← at_ "ColonColon" do
          bump
          if ← at_ "Lt" then
            anyNames
            names := true
            break
          expect "Ident"
          if ← at_ "Lt" then genericArgs
        if names && !(← at_ "LParen") then expected
        match ← nth 0 with
        | "LParen" => discard <| positionalPatterns "RParen"; pure "TupleStructPat"
        | "LBrace" =>
          if ← noStruct then return (← close m "PathPat", "PathPat")
          listHere "RBrace" (return (← atAny ["Ident", "DotDot"]) || (← atAttribute)) do
            let f ← openN
            attributes
            if ← eat "DotDot" then
              discard <| close f "RestPat"
              return
            bump
            if ← eat "Colon" then patTop
            discard <| close f "FieldPat"
          pure "StructPat"
        | _ => pure "PathPat"
    | _ => expected
  return (← close m kind, kind)

-- Expressions.

partial def expr : P Unit := discard <| exprBp 0

/-- An expression in the head of `if`, `while`, `for`, `match`, `using`. -/
partial def headExpr : P Unit := do
  let before ← noStruct
  setNoStruct true
  expr
  setNoStruct before

/-- The condition of `if` or `while`: links joined by `&&`, each a Boolean
expression or `let p = e` (`ops.match.if-let`). -/
partial def condition : P Unit := do
  let before ← noStruct
  setNoStruct true
  modify fun s => { s with link := true }
  expr
  modify fun s => { s with link := false }
  setNoStruct before

/-- `let p = e`, which stands only as a link of a condition. -/
partial def letLink (link : Bool) : P Nat := do
  if !link then fail EXPECTED (← tok 0).start
  let m ← openN
  bump
  patTop
  -- `let p # (st) = e` names the proofs its value's call gives
  if ← eat "Hash" then entryNames
  expect "Eq"
  -- above `&&`, so that `&&` and `||` end the value
  discard <| exprBp 13
  close m "LetExpr"

partial def exprInBrackets : P Unit := do
  let before ← enterBrackets
  expr
  leaveBrackets before

partial def exprBp (min : Nat) : P Nat := do
  if ← atAttribute then
    let a ← openN
    attributes
    discard <| exprBp min
    return ← close a "AttributedForm"
  -- a range is not a bound of a range (`ops.precedence.chain`)
  let mut ranged ← atAny ["DotDot", "DotDotEq"]
  -- a `let` link stands at the top of a condition, or after `&&` there
  let link := (← get).link
  modify fun s => { s with link := false }
  let first := (← get).pos
  let mut hasLet ← at_ "Let"
  let mut lhs ← if hasLet then letLink link else prefixExpr
  repeat
    let some op ← infixOp | break
    if op.left < min || (op.cls == "Cast" && (← get).noCast) then break
    let and_ := op.cls == "Other" && (← at_ "Amp") && op.tokens == 2
    if !and_ && (hasLet || (← nth op.tokens) == "Let") then fail EXPECTED (← tok 0).start
    let m ← openBefore lhs
    if op.cls == "Cast" then
      bump
      discard tyNoArrow
      lhs ← close m "CastExpr"
      continue
    if op.cls == "Range" then
      if ranged then fail CHAINED_RANGE (← tok 0).start
      ranged := true
      bump
      if (← atExprStart) && !((← noStruct) && (← at_ "LBrace")) then
        discard <| exprBp op.right
      lhs ← close m "RangeExpr"
      continue
    ranged := false
    if op.cls == "Compare" then
      lhs ← comparisons m op min
      continue
    let plainAssign := op.cls == "Assign" && (← at_ "Eq")
    let outer := (← get).macroResult
    if op.cls == "Assign" && (← get).pos == first + 1 && (← tokBefore).kind == "Ident" &&
        (← atAny ["Eq", "PlusEq"]) then
      let t ← tokBefore
      let name := (String.fromUTF8? ((← get).src.extract t.start t.stop)).getD ""
      if let some (_, cat) := (← get).codeLocals.find? (·.1 == name) then
        modify fun s => { s with macroResult := cat <|> outer }
    bumpN op.tokens
    modify fun s => { s with link := link && and_ }
    let rhs ← exprBp op.right
    modify fun s => { s with macroResult := outer }
    hasLet := hasLet || (and_ && (← get).hadLet)
    if op.cls == "Assign" then
      -- `x = e by p` proves `e`; `x += e by p` proves the `+=` (`ops.by.target`)
      if plainAssign && !(← outerBy) && (← atWord 0 "by") then discard <| bySuffix rhs true
      lhs ← close m "AssignExpr"
      if !(← outerBy) && (← atWord 0 "by") then lhs ← bySuffix lhs true
      continue
    lhs ← close m "BinExpr"
  -- `e by p` where an expression ends (`ops.by.where`), unless the `by` is
  -- the construct's around this expression (`outerBy`)
  if min == 0 && !(← outerBy) && (← atWord 0 "by") then
    let head ← noStruct
    if head then fail PROOF_ENDS (← tok 0).start
    lhs ← bySuffix lhs true
  modify fun s => { s with hadLet := hasLet }
  return lhs

/-- `by p` after `target`: `p` a postfix expression; then `;`, `,` or a
closing bracket, where `ends` (`ops.by`). -/
partial def bySuffix (target : Nat) (ends : Bool) : P Nat := do
  let m ← openBefore target
  bump
  proofAfterBy
  let done ← close m "ByExpr"
  if ends && !(← atAny ["Semi", "Comma", "RParen", "RBracket", "RBrace", "Eof"]) then
    fail PROOF_ENDS (← tok 0).start
  return done

/-- The proof or strategy after a `by` (`ops.by`): `_` or a postfix
expression. A `prove!` that is the proof takes no `by` (`ops.by.where`). -/
partial def proofAfterBy : P Unit := do
  if ← atAny ["Minus", "Bang", "Star", "Amp", "DotDot", "DotDotEq", "Move", "Pipe"] then expected
  else discard <| withOuterBy postfixExpr

/-- The direction of the comparison at the current token: 0 up, 1 down,
2 equal, 3 unequal (`ops.compare.chain`). -/
partial def direction : P Nat := do
  match ← nth 0 with
  | "Lt" => pure 0
  | "Gt" => pure 1
  | "EqEq" | "EqEqEq" => pure 2
  | _ => pure 3

/-- A comparison, or a chain of them in one direction: a `BinExpr` for one
operator, a `ChainExpr` for more. The first wrong operator is an error:
`!=` or `!==` in a chain, or a direction against the chain's. -/
partial def comparisons (m : Nat) (first : Infix) (min : Nat) : P Nat := do
  let mut ops : Array (Nat × Nat) := #[]
  let mut op := first
  repeat
    let at_ := (← tok 0).start
    let d ← direction
    if h : 0 < ops.size then
      let (d0, at0) := ops[0]
      if d == 3 then fail CHAINED at_
      if ops.size == 1 && d0 == 3 then fail CHAINED at0
      if d < 2 && ops.any (fun (e, _) => e < 2 && e != d) then fail CHAINED at_
    ops := ops.push (d, at_)
    bumpN op.tokens
    discard <| exprBp op.right
    match ← infixOp with
    | some next => if next.cls == "Compare" && next.left >= min then op := next else break
    | none => break
  close m (if ops.size == 1 then "BinExpr" else "ChainExpr")

partial def prefixExpr : P Nat := do
  let m ← openN
  let k ← nth 0
  if k == "Minus" || k == "Bang" then
    bump
    discard <| exprBp PREFIX
    close m "PrefixExpr"
  else if k == "Star" then
    -- the value that it leads to, as `x.*` (`ops.deref.star`)
    bump
    discard <| exprBp PREFIX
    close m "DerefExpr"
  else if k == "Amp" then
    bump
    discard <| eat "Mut"
    discard <| exprBp PREFIX
    close m "RefExpr"
  else if k == "DotDot" || k == "DotDotEq" then
    bump
    if (← atExprStart) && !((← noStruct) && (← at_ "LBrace")) then discard <| exprBp 5
    close m "RangeExpr"
  else if k == "Move" || k == "Pipe" then
    closure
    close m "ClosureExpr"
  else if k == "Forall" || k == "Exists" then
    bump
    if ← at_ "Pipe" then closureParams else expected
    expr
    close m "QuantExpr"
  else if k == "Return" then
    bump
    if ← atExprStart then expr
    close m "ReturnExpr"
  else if k == "Break" then
    bump
    if (← at_ "Hash") && ["LParen", "LBrace"].contains (← nth 1) then
      -- `break # (p)`: the loop's `gives` entries alone (`ops.loop.gives`)
      let w ← openN
      bump
      if ← at_ "LBrace" then namedPermissions false else args "Args"
      discard <| close w "WithPerms"
    else if (← atExprStart) && !((← noStruct) && (← at_ "LBrace")) then expr
    close m "BreakExpr"
  else if (← atWord 0 "take") && (← nth 1) == "Ident" then
    -- `take K(..)`: the permission of that type, from the context
    bump
    discard <| exprBp PREFIX
    close m "TakeExpr"
  else
    abandon
    postfixExpr

partial def postfixExpr : P Nat := do
  let mut lhs ← atom
  repeat
    match ← nth 0 with
    | "LParen" =>
      let m ← openBefore lhs
      args "Args"
      lhs ← close m "CallExpr"
    | "LBracket" =>
      let m ← openBefore lhs
      let o ← tok 0
      bump
      exprInBrackets
      if !(← eat "RBracket") then unclosed o
      lhs ← close m "IndexExpr"
    | "Dot" =>
      let m ← openBefore lhs
      bump
      if ← at_ "Ident" then
        bump
        if (← at_ "ColonColon") && (← nth 1) == "Lt" then
          bump
          fail TURBOFISH ((← prevEnd) - 2)
        let generic ← if ← at_ "Lt" then tryGenericArgs ["LParen"] else pure false
        if generic || (← at_ "LParen") then
          if ← at_ "LParen" then args "Args"
          lhs ← close m "MethodCall"
        else lhs ← close m "FieldExpr"
      else if ← at_ "Int" then
        bump
        lhs ← close m "FieldExpr"
      else if ← at_ "Dollar" then
        discard splice
        lhs ← close m "FieldExpr"
      else expected
    | "DotStar" =>
      -- the place that the value leads to (`ops.deref`)
      let m ← openBefore lhs
      bump
      -- `.**` does not say which of its stars multiplies (`syntax.lex.tokens`)
      if ["Star", "StarEq"].contains (← nth 0) && (← tok 0).start == (← prevEnd) then
        fail EXPECTED (← tok 0).start
      lhs ← close m "DerefExpr"
    | "Question" =>
      let m ← openBefore lhs
      bump
      lhs ← close m "TryExpr"
    | "Hash" =>
      if !["LParen", "LBrace"].contains (← nth 1) then break
      -- the proofs and permissions given to this call
      let m ← openBefore lhs
      bump
      if ← at_ "LBrace" then namedPermissions false else args "Args"
      lhs ← close m "WithPerms"
    | "At" =>
      -- `Ctor(..) @ proof`
      let m ← openBefore lhs
      bump
      match ← nth 0 with
      | "LParen" => args "Args"
      | "Ident" | "Underscore" => bump
      | _ => expected
      lhs ← close m "WitnessExpr"
    | _ => break
  return lhs

partial def args (kind : String) : P Unit := list "RParen" kind atExprStart expr

partial def namedPermissions (binding : Bool) : P Unit := do
  list "RBrace" "NamedPerms" (at_ "Ident") do
    let e ← openN
    bump
    expect "Colon"
    if binding then
      if !(← eat "Ident") then
        if !(← eat "Underscore") then expected
    else expr
    discard <| close e "PermEntry"

partial def parenExpr : P Unit := do
  let m ← openN
  let o ← tok 0
  bump
  exprInBrackets
  if !(← eat "RParen") then unclosed o
  discard <| close m "ParenExpr"

partial def literal : P Unit := do
  let m ← openN
  if (← eat "Minus") && !(← atAny ["Int", "Float"]) then expected
  else bump
  discard <| close m "Lit"

partial def atom : P Nat := do
  let m ← openN
  let k ← nth 0
  match k with
  | "Int" | "Float" | "Str" | "Char" | "True" | "False" => bump; close m "Lit"
  | "Underscore" => bump; close m "Hole"
  | "FormatStart" => abandon; formatLiteral
  | "TemplateOpen" => abandon; template
  | "Dollar" => abandon; splice
  | "Ident" =>
    if (← nth 1) == "Bang" then
      let kind ← bangForm
      close m kind
    else pathExpr m
  | "ColonColon" =>
    if (← nth 1) == "Ident" then bump; pathExpr m else abandon; expected
  | "SelfLower" | "SelfUpper" => pathExpr m
  | "Lt" => qualifiedPath; close m "QualifiedExpr"
  | "LParen" =>
    -- `()`, `(e)` or `(a, b)`
    let o ← tok 0
    bump
    let ns ← enterBrackets
    let mut kind := "TupleExpr"
    -- `(h: c)`, a named condition (`logic.facts.flow.named`)
    if ((← nth 0) == "Ident" || (← nth 0) == "Underscore") && (← nth 1) == "Colon" then
      bump; bump
      expr
      kind := "NamedCond"
    else if !(← at_ "RParen") then
      let mut run ← elementEntry
      kind := if run || (← at_ "Comma") then "TupleExpr" else "ParenExpr"
      while (← eat "Comma") || run do
        if !(← atExprStart) then break
        run ← elementEntry
    if !(← eat "RParen") then
      if ← atExprStart then fail EXPECTED (← prevEnd)
      unclosed o
    leaveBrackets ns
    close m kind
  | "LBracket" =>
    -- `[a, b]` or `[a; n]`
    let o ← tok 0
    bump
    let ns ← enterBrackets
    let mut kind := "ArrayExpr"
    if !(← at_ "RBracket") then
      let mut run ← elementEntry
      if !run && (← at_ "Semi") then
        bump
        expr
        kind := "RepeatExpr"
      else
        while (← eat "Comma") || run do
          if !(← atExprStart) then break
          run ← elementEntry
    if !(← eat "RBracket") then unclosed o
    leaveBrackets ns
    close m kind
  | "LBrace" => abandon; block
  | "If" => ifExpr; close m "IfExpr"
  | "Match" =>
    bump
    headExpr
    if ← at_ "LBrace" then matchArms false else expected
    close m "MatchExpr"
  | "While" =>
    bump
    -- `while h: c` names the condition (`ops.loop.named`), `while h: let
    -- p = e` the fact of its `let` (`ops.match.named.let`)
    if (← at_ "Ident") && (← nth 1) == "Colon" then bumpN 2
    condition
    loopGives
    body
    loopElse
    close m "WhileExpr"
  | "Loop" =>
    bump
    loopGives
    body
    -- a `loop` ends only at a `break`
    if ← at_ "Else" then
      fail EXPECTED (← tok 0).start
      loopElse
    close m "LoopExpr"
  | "For" =>
    bump
    patTop
    -- `for x # (st) in ..` names each step's proof (`ops.for.place`)
    if ← eat "Hash" then entryNames
    expect "In"
    headExpr
    loopGives
    body
    loopElse
    close m "ForExpr"
  | "Using" =>
    usingHead
    -- a `using` has a body; there is no statement form
    if ← at_ "Semi" then expected
    body
    close m "UsingExpr"
  -- `try { body }`: the local destination of the `?`s in it (`ops.try.block`)
  | "Try" =>
    bump
    body
    close m "TryBlockExpr"
  -- `asm x86_64 [rax = x] { .. }` (`syntax.asm`)
  | "Asm" =>
    bump
    expect "Ident"
    if ← at_ "LBracket" then
      list "RBracket" "AsmInputs" (at_ "Ident") do
        let i ← openN
        bump
        expect "Eq"
        expr
        discard <| close i "AsmInput"
    body
    close m "AsmExpr"
  | "Continue" => bump; close m "ContinueExpr"
  | "Unfold" =>
    bump
    expect "Bang"
    expect "LParen"
    expr
    expect "RParen"
    close m "UnfoldExpr"
  | "Prove" =>
    bump
    discard <| eat "Bang"
    if ← at_ "LParen" then parenExpr else expected
    -- a `prove!` that is a proof after `by` leaves the `by` after it to that
    -- construct
    if !(← outerBy) && (← atWord 0 "by") then
      bump
      discard <| exprBp 0
    close m "ProveExpr"
  | _ => abandon; expected

/-- At the backquote that opens a template (`macro.template`). The lexer
pairs the backquotes, so one left open is its error. -/
partial def template : P Nat := do
  let m ← openN
  bump
  let b ← enterBrackets
  let nested := (← get).inQuote
  modify fun s => {s with inQuote := true}
  let fill := (← get).macroResult.isSome && (← at_ "Dollar")
  let mut kind := "TemplateExpr"
  if (← get).macroResult == some "Impl" then
    if ← at_ "Impl" then
      let decl ← openN
      let k ← implementation
      discard <| close decl k
    else
      expected
  else if (← get).macroResult == some "Generics" then
    repeat
      if ← atAny ["TemplateClose", "Eof"] then break
      unless ← atGenericEntry do expected
      let run ← genericEntry
      if !(← eat "Comma") && !run && !(← at_ "TemplateClose") then fail EXPECTED (← prevEnd)
  else if (← get).macroResult == some "Elems" then
    repeat
      if ← atAny ["TemplateClose", "Eof"] then break
      unless ← atExprStart do expected
      let run ← elementEntry
      if !(← eat "Comma") && !run && !(← at_ "TemplateClose") then fail EXPECTED (← prevEnd)
  else if ["Field", "Fields", "Inits", "Variant", "Variants"].contains ((← get).macroResult.getD "") then
    let category := (← get).macroResult.getD ""
    let entry := if category == "Inits" then "FieldInit"
      else if ["Field", "Fields"].contains category then "Field" else "Variant"
    repeat
      if ← atAny ["TemplateClose", "Eof"] then break
      unless ← atDataEntry entry do expected
      let run ← dataEntry entry
      if !(← eat "Comma") && !run && !(← at_ "TemplateClose") then fail EXPECTED (← prevEnd)
  else if (← get).macroResult == some "Items" then
    repeat
      if ← atAny ["TemplateClose", "Eof"] then break
      if ← at_ "Dollar" then discard splice
      else if ← atItemStart then item false
      else expected
  else if ["Fn", "Struct", "Enum"].contains ((← get).macroResult.getD "") then
    if ← at_ "Dollar" then discard splice
    else if ← atItemStart then item false
    else expected
  else if (← get).macroResult == some "Type" then
    ty
  else if (← get).macroResult == some "Pat" then
    patTop
  else if (← get).macroResult == some "Stmts" then
    let locals := (← get).codeLocals
    let statements ← openN
    repeat
      if ← atAny ["TemplateClose", "Eof"] then break
      let before := (← get).pos
      stmt
      if (← get).pos == before then expected
    modify fun s => { s with codeLocals := locals }
    discard <| close statements "Block"
  else if fill && (← nth 1) == "If" then
    kind := "IfExpr"
    fillIf .expression
  else if fill && (← nth 1) == "Match" then
    kind := "MatchExpr"
    fillMatch
  else if (← get).macroResult.isSome then
    if !(← at_ "TemplateClose") then expr
  else
    -- what it holds is not known here: its tokens stand as they are
    repeat
      if (← at_ "TemplateClose") || (← at_ "Eof") then break
      if ← at_ "Dollar" then discard splice
      else if ← at_ "TemplateOpen" then discard template
      else bump
  modify fun s => {s with inQuote := nested}
  leaveBrackets b
  if !(← eat "TemplateClose") then expected
  close m kind

/-- When a fill occupies a whole expression, its condition is macro code
and each branch supplies a separate expression template. Retain the actual
delimiters and token positions for diagnostics. -/
partial def fillIf (position : FillPosition) : P Unit := do
  bumpN 2
  condition
  fillBranch position
  if ← eat "Else" then
    if (← at_ "Dollar") && (← nth 1) == "If" then
      let other ← openN
      fillIf position
      discard <| close other "IfExpr"
    else fillBranch position
  else if position == .expression then expected

partial def fillMatch : P Unit := do
  bumpN 2
  headExpr
  if ← at_ "LBrace" then matchArms true else expected

partial def fillValue : P Unit := do
  let branch ← openN
  if (← at_ "Dollar") && (← nth 1) == "If" then
    fillIf (if (← get).statementFill == some (← get).pos then .statements else .expression)
    discard <| close branch "IfExpr"
  else if (← at_ "Dollar") && (← nth 1) == "Match" then
    fillMatch
    discard <| close branch "MatchExpr"
  else
    expr
    discard <| close branch "TemplateExpr"

partial def fillBranch (position : FillPosition) : P Unit := do
  let m ← openN
  if position != .expression then
    let stmt ← openN
    let branch ← openN
    if position == .members then
      unless ← at_ "LBrace" do expected
      discard (itemList false)
    else body
    discard <| close branch "TemplateExpr"
    discard <| close stmt "ExprStmt"
    discard <| close m "Block"
    return
  let o ← tok 0
  expect "LBrace"
  let ns ← enterBrackets
  let stmt ← openN
  fillValue
  discard <| close stmt "ExprStmt"
  if !(← eat "RBrace") then unclosed o
  leaveBrackets ns
  discard <| close m "Block"

/-- At `$` in a template: `$name` or `$(e)`, with nothing between `$` and
`(` (`macro.template.splice`). -/
partial def splice : P Nat := do
  let m ← openN
  if (← get).macroResult.isSome && (← at_ "Dollar") && ["If", "Match"].contains (← nth 1) then
    fillValue
    return ← close m "Splice"
  bump
  if ← at_ "Ident" then
    let path ← openN
    let seg ← openN
    bump
    discard <| close seg "PathSeg"
    discard <| close path "PathExpr"
  else if (← at_ "LParen") && (← tokBefore).stop == (← tok 0).start then
    let o ← tok 0
    bump
    let b ← enterBrackets
    expr
    leaveBrackets b
    if !(← eat "RParen") then unclosed o
  else expected
  close m "Splice"

/-- `name!(..)` with a bare name: its kind. The caller opened the node. -/
partial def bangForm : P String := do
  let name ← textOf 0
  let form := forms.find? (·.1 == name)
  if form.isNone then
    -- not a form of chapter 20: the name of a macro (`macro.use.call`), a path
    let path ← openN
    let seg ← openN
    bump
    discard <| close seg "PathSeg"
    discard <| close path "PathExpr"
    bump
  else bumpN 2
  let (kind, arguments) := match form with
    | some (_, k, a) => (k, a)
    | none => ("BangExpr", Args.exprs 0 1000000000)
  if !(← at_ "LParen") then expected
  match arguments with
  | .none =>
    bump
    expect "RParen"
  | .predicate => cfgArgs
  | .offset =>
    bump
    ty
    expect "Comma"
    if !(← eat "Int") then expect "Ident"
    expect "RParen"
  | .matchArgs =>
    -- an expression, `,`, an arm's pattern and optional guard (`logic.matches`)
    let o ← tok 0
    bump
    let ns ← enterBrackets
    expr
    expect "Comma"
    patTop
    if ← eat "If" then expr
    discard <| eat "Comma"
    leaveBrackets ns
    if !(← eat "RParen") then unclosed o
  | .format =>
    let o ← tok 0
    bump
    if ← at_ "FormatStart" then discard formatLiteral else expected
    if !(← eat "RParen") then unclosed o
  | .exprs lo hi =>
    let o ← tok 0
    let outer := (← get).count
    modify fun s => { s with count := 0 }
    listHere "RParen" atExprStart do
      modify fun s => { s with count := s.count + 1 }
      if kind == "BangExpr" && (← at_ "Ident") && (← nth 1) == "Eq" then
        let option ← openN
        bumpN 2
        expr
        discard <| close option "MacroOption"
      else expr
    let count := (← get).count
    modify fun s => { s with count := outer }
    if count < lo || count > hi then fail EXPECTED o.start
  return kind

/-- `(predicate)` of `cfg!`. -/
partial def cfgArgs : P Unit := do
  bump
  let start ← prevEnd
  let mut stop := start
  let mut depth := 1
  while depth > 0 && !(← at_ "Eof") do
    match ← nth 0 with
    | "LParen" => depth := depth + 1
    | "RParen" =>
      depth := depth - 1
      stop := (← tok 0).start
    | _ => pure ()
    bump
  if depth > 0 then expected
  if !(cfgArguments ((← get).src.extract start stop)) then fail BAD_CONFIGURATION start

/-- `f".."`. -/
partial def formatLiteral : P Nat := do
  let m ← openN
  bump
  repeat
    match ← nth 0 with
    | "FormatText" => bump
    | "FormatEnd" => bump; break
    | "LBrace" =>
      let h ← openN
      bump
      if (← at_ "RBrace") || (← at_ "FormatSpec") then fail BAD_FORMAT (← tok 0).start
      exprInBrackets
      if ← at_ "FormatSpec" then
        let spec ← tok 0
        let text := (String.fromUTF8? ((← get).src.extract (spec.start + 1) spec.stop)).getD ""
        if !validFormat text then fail BAD_FORMAT spec.start
        bump
      -- a hole holds one place
      expect "RBrace"
      discard <| close h "FormatHole"
    | _ => break
  close m "FormatLit"

/-- `using [<K>] HEAD [as PAT]`, up to the body (`ops.using`). -/
partial def usingHead : P Unit := do
  bump
  -- `<K>`, the key's names; a `<` that does not close after a pattern
  -- starts a qualified path in the head
  if ← at_ "Lt" then
    let saved ← get
    let key ← tryCatch (do
        let k ← openN
        bump
        discard pat
        if ← eat "Gt" then
          discard <| close k "UsingKey"
          return true
        return false)
      (fun _ => return false)
    if !key then set saved
  let before ← get
  modify fun s => { s with noStruct := true, noCast := true }
  discard <| exprBp 3
  -- `using x = e` is the old spelling
  if ← at_ "Eq" then expected
  if ← eat "As" then discard pat
  modify fun s => { s with noStruct := before.noStruct, noCast := before.noCast }

/-- After `#`: the names of the permissions and proofs a call, a loop or
each step of one gives (`fn.contract.explicit`). -/
partial def entryNames : P Unit := do
  let b ← openN
  if ← at_ "LBrace" then namedPermissions true
  else if ← at_ "LParen" then
    listHere "RParen"
      (return (← atAny ["Ident", "Underscore"]) || ((← at_ "Mut") && (← nth 1) == "Ident"))
      (do
        -- `mut r`: a name its scope may lend by `&mut`
        if ← at_ "Mut" then bump
        bump)
  else if (← at_ "Mut") && (← nth 1) == "Ident" then bumpN 2
  else if !(← eat "Ident") then
    if !(← eat "Underscore") then expected
  discard <| close b "PermBinds"

/-- A loop's `gives(..)` before its body (`ops.loop.gives`). -/
partial def loopGives : P Unit := do
  if (← atWord 0 "gives") && (← nth 1) == "LParen" then contract

/-- The `else` block of `while` or `for` (`ops.loop.gives`). -/
partial def loopElse : P Unit := do
  if ← eat "Else" then body

partial def body : P Unit := do
  if ← at_ "LBrace" then discard block else expected

/-- `if c { a } else { b }`, and `if h: c`, which names the proof of its
test (`ops.match.named`, `ops.match.named.let`). -/
partial def ifExpr : P Unit := do
  bump
  let named := (← at_ "Ident") && (← nth 1) == "Colon"
  let nameAt := (← tok 0).start
  if named then bumpN 2
  condition
  body
  if ← eat "Else" then
    if ← at_ "If" then
      let m ← openN
      ifExpr
      discard <| close m "IfExpr"
    else body

partial def matchArms (filling : Bool) : P Unit := do
  let o ← tok 0
  bump
  let ns ← enterBrackets
  repeat
    if ← eat "RBrace" then break
    if !(← atPatStart) && !(← atAttribute) then
      if (← at_ "Eof") || (← atAny itemStart) then unclosed o
      expected
    let m ← openN
    attributes
    -- a named proof: `h: pattern =>`
    if (← at_ "Ident") && (← nth 1) == "Colon" then bumpN 2
    patTop
    if ← eat "If" then expr
    -- `->` is a function's result; an arm has `=>`
    if ← at_ "Arrow" then expected
    expect "FatArrow"
    let blockLike ← at_ "LBrace"
    if filling then fillValue else expr
    discard <| close m "MatchArm"
    if !(← eat "Comma") then
      if !(← at_ "RBrace") && !blockLike && (← atPatStart) then fail EXPECTED (← prevEnd)
  leaveBrackets ns

/-- `move |x, y: T| -> R body`, or `|x| needs(&A) { .. }` -/
partial def closure : P Unit := do
  discard <| eat "Move"
  if ← at_ "Pipe" then closureParams else expected
  if ← eat "Arrow" then discard tyNoArrow
  if ← atClosureNeeds then
    contract
    if ← at_ "LBrace" then
      discard block
      return
  expr

partial def closureParams : P Unit := do
  list "Pipe" "Params" (return (← atPatStart) || (← atAttribute)) do
    let m ← openN
    attributes
    discard pat
    if ← eat "Colon" then ty
    discard <| close m "ClosureParam"

/-- A path, then perhaps the fields of a struct literal. -/
partial def pathExpr (m : Nat) : P Nat := do
  repeat
    let seg ← openN
    bump
    if ← at_ "Lt" then discard <| tryGenericArgs ["LParen", "ColonColon"]
    discard <| close seg "PathSeg"
    if !(← at_ "ColonColon") then break
    let n1 ← nth 1
    if !(n1 == "Ident" || n1 == "SelfUpper" || n1 == "Lt"
        || (n1 == "Prove" && (← nth 2) == "Bang")) then break
    bump
    if ← at_ "Lt" then fail TURBOFISH ((← prevEnd) - 2)
    -- a built-in form is a bare name
    if (← nth 1) == "Bang" && isBuiltin (← textOf 0) then expected
    if !(← atAny ["Ident", "SelfUpper"]) then expected
  let path ← close m "PathExpr"
  -- `Name { field: value }` and `Name {}`; not in the head of an `if` and
  -- the like
  let fieldsHere := !(← noStruct) && (← at_ "LBrace")
    && ((← nth 1) == "RBrace"
      || ((← nth 1) == "Hash" && (← nth 2) == "LBracket")
      || ((← get).inQuote && (← nth 1) == "Dollar")
      || ((← nth 1) == "Ident" && ["Colon", "Comma", "RBrace"].contains (← nth 2)))
  if !fieldsHere then return path
  let s ← openBefore path
  dataList "FieldInit"
  close s "StructExpr"

/-- At a `<` after a name: type arguments if they read as such and one of
`after` follows the `>`, as in `size_of<T>()`; otherwise a comparison, and
nothing is taken. -/
partial def tryGenericArgs (after : List String) : P Bool := do
  let saved ← get
  let ok ← tryCatch (do genericArgs; atAny after) (fun _ => return false)
  if !ok then set saved
  return ok

/-- `{ statements }` -/
partial def block : P Nat := do
  let locals := (← get).codeLocals
  let m ← openN
  let o ← tok 0
  bump
  let ns ← enterBrackets
  repeat
    if ← eat "RBrace" then break
    if ← at_ "Eof" then unclosed o
    let before := (← get).pos
    stmt
    if (← get).pos == before then
      if ← atAny ["RParen", "RBracket"] then fail STRAY (← tok 0).start
      expected
  leaveBrackets ns
  modify fun s => { s with codeLocals := locals }
  close m "Block"

partial def stmt : P Unit := do
  if ← eat "Semi" then return
  if (← atItemInBlock) || (← attributePrecedesItem) then
    item false
    return
  let m ← openN
  attributes
  -- `h: let p = e else { .. };` names the fact of the `let`
  let named ← namedLet
  let nameAt := (← tok 0).start
  if named then bumpN 2
  match ← nth 0 with
  | "Let" =>
    bump
    let offset := if ← at_ "Mut" then 1 else 0
    let binding ← textOf offset
    let simple := (← nth offset) == "Ident"
    let after := (← get).pos + offset + 1
    if (← nth offset) == "Dollar" then
      let pat ← openN
      if offset == 1 then bump
      discard splice
      discard <| close pat "IdentPat"
    else patTop
    let binds := simple && (← get).pos == after
    if ← eat "Hash" then entryNames
    let mut localCode : Option String := none
    if ← eat "Colon" then
      let name ← textOf 0
      localCode := templateCategory name
      ty
    if ← eat "Eq" then
      let outer := (← get).macroResult
      modify fun s => { s with macroResult := localCode <|> outer }
      expr
      modify fun s => { s with macroResult := outer }
      -- `let p = e else { .. };` (`ops.match.let-else`); a value ending
      -- with `}` is written in brackets
      if ← at_ "Else" then
        if (← tokBefore).kind == "RBrace" then fail EXPECTED (← tok 0).start
        bump
        body
      else if named then fail EXPECTED nameAt
    else if named then fail EXPECTED nameAt
    if binds then
      modify fun s => { s with codeLocals := (binding, localCode) :: s.codeLocals }
    endOfStmt
    discard <| close m "LetStmt"
  | "OldRewrite" => fail OLD_SPELLING (← tok 0).start
  | _ =>
    if (← at_ "Dollar") && (← get).macroResult.isSome && (← nth 1) == "For" then
      let hole ← openN
      let fill ← openN
      bumpN 2
      patTop
      expect "In"
      headExpr
      let branch ← openN
      body
      discard <| close branch "TemplateExpr"
      discard <| close fill "ForExpr"
      discard <| close hole "Splice"
      discard <| close m "ExprStmt"
    else if ← atExprStart then
      -- A discarded quote has no expected category. In particular
      -- the surrounding function result applies only to a tail.
      if (← at_ "TemplateOpen") && (← get).macroResult.isSome then
        let s ← get
        if let some last := closerOf s.toks s.pos then
          if s.toks[last + 1]?.map (·.kind) == some "Semi" then
            fail EXPECTED (← tok 0).start
      let mut blockLike ← atBlockLike
      if blockLike then discard atom
      else if (← at_ "Dollar") && (← get).macroResult.isSome then
        modify fun s => { s with statementFill := some s.pos }
        let root ← exprBp 0
        blockLike := match (← get).evs[root]! with
          | .op "Splice" _ => true
          | _ => false
      else expr
      if !(← eat "Semi") then
        if !(← at_ "RBrace") && !blockLike then endOfStmt
      discard <| close m "ExprStmt"
    else
      -- attributes with nothing after them: what follows is no statement
      if (← get).evs.size != m + 1 then expected
      abandon

partial def endOfStmt : P Unit := do
  if !(← eat "Semi") then fail MISSING_SEMI (← prevEnd)

end

/-- The events, as the tree's elements: a node, then everything inside it. -/
def finish (toks : Array Tok) (evs : Array Ev) : Array Elem := Id.run do
  let mut evs := evs
  let mut elems : Array Elem := #[]
  let mut stack : Array Nat := #[]
  let mut t := 0
  for i in [0:evs.size] do
    let e := evs[i]!
    evs := evs.set! i .skip
    match e with
    | .op kind parent =>
      -- this node, then the nodes that wrap it, innermost first
      let mut chain := #[kind]
      let mut at_ := i
      let mut step := parent
      let mut fuel := evs.size
      while step != 0 && fuel > 0 do
        fuel := fuel - 1
        at_ := at_ + step
        match evs[at_]! with
        | .op k p =>
          chain := chain.push k
          step := p
        | _ => step := 0
        evs := evs.set! at_ .skip
      for k in chain.reverse do
        stack := stack.push elems.size
        let start := toks[min t (toks.size - 1)]!.start
        elems := elems.push ⟨k, false, start, start, 0⟩
    | .cl =>
      let node := stack.back!
      stack := stack.pop
      let stop := elems.size
      if stop > node + 1 then
        let mut e := elems[node]!
        e := { e with stop := max elems[stop - 1]!.stop e.start }
        match (elems.extract (node + 1) stop).reverse.find? (·.token) with
        | some tk => e := { e with stop := tk.stop }
        | none => pure ()
        elems := elems.set! node e
      elems := elems.set! node { elems[node]! with next := stop }
    | .tk =>
      let k := toks[t]!
      t := t + 1
      elems := elems.push ⟨k.kind, true, k.start, k.stop, elems.size + 1⟩
    | .skip => pure ()
  return elems

/-- A source file of a package: its tree, or its first error. -/
def parse (src : ByteArray) (toks : Array Tok) : Except PErr (Array Elem) :=
  let (r, s) := (file.run).run { src, toks }
  match r with
  | .ok () => .ok (finish toks s.evs)
  | .error e => .error e

end Reference.Parse.Grammar
