import Reference.Foreign

/-!
The bodies of functions: what type each expression has, and whether each
value is used as its type and its mode allow (`compiler/crates/types/TYPES.md`).

Inside a body, types are inferred. What an expression is expected to be is
passed down, and what it is found to be is unified with that. A number
without a suffix is a variable of numbers, and is an `i32` or an `f64` if
nothing in the body fixes it (`types.primitive`).

This is tooling. It is not part of what is proved, and its functions need
not be total.
-/

namespace Reference.Types

open Reference

/-- What a variable of a body may be bound to. -/
inductive VKind | any | int | float
  deriving BEq, Inhabited

structure Local where
  ty : Ty
  mode : Mode
  mutable : Bool
  /-- `let x;`: assigned later, with or without `mut` -/
  later : Bool := false
  deriving Inhabited

structure BCx where
  w : World
  fi : Nat
  sig : FnSig
  sc : TyScope
  deriving Inhabited

structure BSt where
  vars : Array (Option Ty) := #[]
  vkinds : Array VKind := #[]
  locals : Std.HashMap Nat Local := {}
  exprs : Array (Nat × Ty) := #[]
  errors : Array (String × Nat) := #[]
  /-- the loops around, innermost first: for `loop`, the variable of its
  value -/
  loops : List (Option Nat) := []
  broke : List Bool := []
  /-- the expression about to be checked is the function's result: an
  accessor's may end in a borrow (`fn.accessor`) -/
  result : Bool := false
  unsupported : Option String := none

abbrev B := ReaderT BCx (StateM BSt)

def file : B SFile := do return (← read).w.files[(← read).fi]!.src

def nameOf (tok : Nat) : B RDef := do
  return ((← read).w.files[(← read).fi]!.names[tok]?).getD .unresolved

def report (code : String) (n : Nat) : B Unit := do
  let f ← file
  modify fun s => { s with errors := s.errors.push (code, f.line n) }

/-- Check the declaration's visibility region, including its package/module identity. -/
def checkVisibility (vis : Nat) (declFile : Nat) (tok : Nat) : B Unit := do
  let c ← read
  let source := c.w.files[declFile]!
  let here := c.w.files[c.fi]!
  let allowed := vis == 3 || declFile == c.fi ||
    (source.pkg == here.pkg && (vis == 2 || (vis == 1 && source.src.dirs == here.src.dirs)))
  if !allowed then report "P0204" tok

def unsupported (why : String) : B Unit :=
  modify fun s => if s.unsupported.isSome then s else { s with unsupported := some why }

def record (n : Nat) (t : Ty) : B Unit :=
  modify fun s => { s with exprs := s.exprs.push (n, t) }

def fresh (k : VKind := .any) : B Ty := do
  let s ← get
  set { s with vars := s.vars.push none, vkinds := s.vkinds.push k }
  return .var s.vars.size

partial def shallow (t : Ty) : B Ty := do
  match t with
  | .var i =>
    match (← get).vars[i]?.join with
    | some u => shallow u
    | none => return t
  | _ => return t

partial def zonk (t : Ty) : B Ty := do
  match ← shallow t with
  | .tuple ts => return .tuple (← ts.mapM zonk)
  | .array e n => return .array (← zonk e) n
  | .slice e => return .slice (← zonk e)
  | .adt k as => return .adt k (← as.mapM zonk)
  | .ptr e => return .ptr (← zonk e)
  | u => return u

def bind (i : Nat) (t : Ty) : B Unit :=
  modify fun s => { s with vars := s.vars.set! i (some t) }

def isInt : Ty → Bool | .int _ => true | _ => false
def isFloat : Ty → Bool | .float _ => true | _ => false

/-- Whether two types agree, binding variables so that they do. A type
not known here, or not found, agrees with every type. -/
partial def unify (a b : Ty) : B Bool := do
  let a ← shallow a
  let b ← shallow b
  match a, b with
  -- a variable met by a type not known, or not found, takes it
  | .var i, .unknown | .unknown, .var i =>
    bind i .unknown
    return true
  | .var i, .error | .error, .var i =>
    bind i .error
    return true
  | .unknown, _ | _, .unknown | .error, _ | _, .error => return true
  | .var i, .var j =>
    if i == j then return true
    let (ki, kj) := ((← get).vkinds[i]!, (← get).vkinds[j]!)
    if ki == .any then
      bind i b
      return true
    if kj == .any || ki == kj then
      bind j a
      return true
    return false
  | .var i, t | t, .var i =>
    match (← get).vkinds[i]! with
    | .any =>
      bind i t
      return true
    | .int =>
      if isInt t then
        bind i t
        return true
      return false
    | .float =>
      if isFloat t then
        bind i t
        return true
      return false
  | .int x, .int y => return x == y
  | .float x, .float y => return x == y
  | .bool, .bool | .char, .char | .str, .str | .never, .never => return true
  | .tuple xs, .tuple ys =>
    if xs.length != ys.length then return false
    let mut ok := true
    for (x, y) in xs.zip ys do ok := (← unify x y) && ok
    return ok
  | .array x n, .array y m =>
    let ok ← unify x y
    return ok && (n == m || n.isNone || m.isNone)
  | .slice x, .slice y => unify x y
  | .adt k xs, .adt l ys =>
    if k != l || xs.length != ys.length then return false
    let mut ok := true
    for (x, y) in xs.zip ys do ok := (← unify x y) && ok
    return ok
  | .ptr x, .ptr y => unify x y
  | .param i, .param j => return i == j
  | _, _ => return false

/-- What an expression is found to be, against what it is expected to be
(`P0200`). An expression that does not return agrees with any. -/
def expect (n : Nat) (found : Ty) (exp : Option Ty) : B Unit := do
  let some e := exp | return
  if (← shallow found) == .never then return
  if !(← unify found e) then report "P0200" n

/-- Fresh variables for the generic parameters of a declaration. -/
def instantiate (gens : Array Generic) : B (Array Ty) :=
  gens.mapM fun _ => fresh

/-- The tokens of an operator between the parts of an expression. -/
def operator (f : SFile) (n : Nat) : String := Id.run do
  let mut out := ""
  let mut seen := false
  for c in f.children n do
    if f.isToken c then
      if seen then out := out ++ f.text c
    else
      if seen && out != "" then break
      seen := true
  return out

def blockLike : List String := ["IfExpr", "MatchExpr", "WhileExpr", "LoopExpr", "ForExpr", "Block"]

/-- The struct, enum or union a type is, with its arguments. -/
def adtOf (t : Ty) : B (Option (Adt × List Ty)) := do
  match ← shallow t with
  | .adt k as => return ((← read).w.adts[k]?).map (·, as)
  | _ => return none

def isPatternKind (k : String) : Bool :=
  ["WildPat", "IdentPat", "LitPat", "RefPat", "TuplePat", "PathPat",
   "TupleStructPat", "StructPat", "RestPat", "WitnessPat"].contains k

/-- The first segment's and the last segment's tokens of a path. -/
def pathToks (f : SFile) (n : Nat) : Array Nat := (segments f n).1

mutual

/-- An expression against what it is expected to be. -/
partial def expr (n : Nat) (exp : Option Ty) : B Ty := do
  let res := (← get).result
  modify fun s => { s with result := false }
  let t ← exprInner n exp res
  -- what is expected of an expression whose type is not known takes that
  if t == .unknown then
    if let some e := exp then let _ ← unify e .unknown
  record n t
  return t

/-- An expression in the place of the function's result, or not. -/
partial def exprR (n : Nat) (exp : Option Ty) (res : Bool) : B Ty := do
  modify fun s => { s with result := res }
  expr n exp

partial def exprInner (n : Nat) (exp : Option Ty) (res : Bool) : B Ty := do
  let f ← file
  let parts := f.nodes n
  match f.kind n with
  | "Lit" => literal n exp
  | "ParenExpr" => exprR parts[0]! exp res
  | "Block" => block n exp res
  | "PathExpr" =>
    let t ← pathValue n
    expect n t exp
    return t
  | "TupleExpr" =>
    let expParts : List (Option Ty) := match exp with
      | some (.tuple ts) => if ts.length == parts.size then ts.map some else parts.toList.map (fun _ => none)
      | _ => parts.toList.map (fun _ => none)
    let mut ts := #[]
    for (p, e) in parts.toList.zip expParts do ts := ts.push (← expr p e)
    let t := Ty.tuple ts.toList
    expect n t exp
    return t
  | "ArrayExpr" =>
    let elem ← match exp with
      | some e => match ← shallow e with
        | .array el _ => pure el
        | _ => fresh
      | none => fresh
    for p in parts do let _ ← expr p (some elem)
    let t := Ty.array elem (some parts.size)
    expect n t exp
    return t
  | "IfExpr" => ifExpr n exp res
  | "WhileExpr" =>
    let _ ← expr parts[0]! (some .bool)
    loopBody parts[1]! none
    let t := unit
    expect n t exp
    return t
  | "LoopExpr" =>
    let v ← fresh
    let id := match v with | .var i => some i | _ => none
    let (broke, _) ← withLoop id (do let _ ← expr parts[0]! (some unit))
    let t := if broke then v else .never
    expect n t exp
    return t
  | "ForExpr" => forExpr n exp
  | "BreakExpr" =>
    match (← get).loops with
    | [] =>
      report "P0212" n
      for p in parts do let _ ← expr p none
    | some v :: _ =>
      modify fun s => { s with broke := true :: s.broke.tail }
      match parts[0]? with
      | some p => let _ ← expr p (some (.var v))
      | none => let _ ← unify (.var v) unit
    | none :: _ =>
      -- only `loop` has a value
      if let some p := parts[0]? then
        report "P0212" n
        let _ ← expr p none
    return .never
  | "ContinueExpr" =>
    if (← get).loops.isEmpty then report "P0212" n
    return .never
  | "ReturnExpr" =>
    let ret := (← read).sig.ret
    match parts[0]? with
    | some p => let _ ← exprR p (some ret) true
    | none => expect n unit (some ret)
    return .never
  | "BinExpr" => binary n exp
  | "PrefixExpr" => prefixExpr n exp
  | "CastExpr" => cast n exp
  | "AssignExpr" => assign n exp
  | "CallExpr" => call n exp
  | "MethodCall" => methodCall n exp
  | "FieldExpr" =>
    let t ← fieldOf n
    expect n t exp
    return t
  | "StructExpr" => structLit n exp
  | "IndexExpr" =>
    let base ← expr parts[0]! none
    -- arrays and slices are indexed by `usize`; what else is indexed, and
    -- by what, is its `Index` implementation's (`ops.index`)
    let (idx, t) ← match ← shallow base with
      | .array e _ => pure (Ty.int "usize", e)
      | .slice e => pure (Ty.int "usize", e)
      | .error => pure (Ty.unknown, Ty.error)
      | _ => pure (Ty.unknown, Ty.unknown)
    let _ ← expr parts[1]! (some idx)
    expect n t exp
    return t
  | "MatchExpr" => matchExpr n exp res
  | "RefExpr" =>
    if res && (← read).sig.retMode != .val then
      -- an accessor yields the place it borrows
      exprR parts[0]! exp false
    else
      -- a borrow is not a value (`values.second-class`)
      report "P0211" n
      let _ ← expr parts[0]! none
      return .error
  | "TryExpr" =>
    let _ ← expr parts[0]! none
    return .unknown
  | "RangeExpr" =>
    for p in parts do let _ ← expr p (some .unknown)
    return .unknown
  -- logical code is not this stage's (TYPES.md), nor are closures
  | "Hole" | "ClosureExpr" | "ProveExpr" | "QuantExpr" | "TakeExpr" => return .unknown
  -- `e # (p, q)`: the call, with what the logic passes it
  | "WithPerms" => expr parts[0]! exp
  | k =>
    unsupported k
    return .unknown

partial def literal (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let some tok := (f.children n)[0]? | return .error
  let t ← match f.kind tok with
    | "Int" => match suffix (f.text tok) with
      | some s => pure (if s.startsWith "f" then Ty.float (if s == "f32" then 32 else 64) else .int s)
      | none => fresh .int
    | "Float" => match suffix (f.text tok) with
      | some "f32" => pure (Ty.float 32)
      | some _ => pure (Ty.float 64)
      | none => fresh .float
    | "True" | "False" => pure Ty.bool
    | "Char" => pure Ty.char
    | "Str" => pure Ty.str
    | _ => pure Ty.unknown
  expect n t exp
  return t

/-- A path used as a value. -/
partial def pathValue (n : Nat) : B Ty := do
  let f ← file
  let w := (← read).w
  let some last := (pathToks f n).back? | return .error
  match ← nameOf last with
  | .loc d k =>
    match (← get).locals[d]? with
    | some l => return l.ty
    | none =>
      -- a type parameter is not a value; a constant one is a value this
      -- stage does not follow
      if k == "generic" then
        let gens := (← read).sig.generics
        if (gens.find? (·.decl == d)).map (·.kind) == some .type then
          report "P0209" last
          return .error
      return .unknown
  | .item key =>
    match w.values[key]? with
    | some t => return t
    | none =>
      if w.fnOf.contains key then return .unknown
      -- a type, where a value is needed (`P0209`)
      if w.adts.contains key || w.kinds[key]? == some "TypeItem" ||
         w.kinds[key]? == some "InterfaceItem" then
        report "P0209" last
        return .error
      return .unknown
  | .variant key v =>
    match w.adts[key]? with
    | some a =>
      match a.variants[v]? with
      | some (_, []) =>
        let args ← instantiate a.generics
        return .adt key args.toList
      | some _ =>
        -- a variant that holds a payload is written with it
        report "P0209" last
        return .error
      | none => return .unknown
    | none => return .unknown
  | .builtin "prim" _ | .selfType =>
    report "P0209" last
    return .error
  | .module | .unresolved => return .error
  | _ => return .unknown

/-- A block: its statements, and the value of the last if it is an
expression with no `;` after it. A `loop`, `while`, `for`, `if` or `match`
before the last has the value `()` (choice 9). -/
partial def block (n : Nat) (exp : Option Ty) (res : Bool := false) : B Ty := do
  let f ← file
  let stmts := (f.nodes n).filter (fun c => !itemKinds.contains (f.kind c))
  let mut value : Ty := unit
  let mut diverges := false
  for i in [0:stmts.size] do
    let s := stmts[i]!
    let last := i + 1 == stmts.size
    match f.kind s with
    | "LetStmt" => letStmt s
    | "ExprStmt" =>
      let some e := (f.nodes s)[0]? | continue
      let semi := f.has s "Semi"
      if last && !semi then
        value ← exprR e exp res
      else
        let t ← expr e none
        if (← shallow t) == .never then diverges := true
    | k => unsupported k
  let lastIsValue := match stmts.back? with
    | some s => f.kind s == "ExprStmt" && !f.has s "Semi"
    | none => false
  if lastIsValue then return value
  let t := if diverges then Ty.never else unit
  -- a block that ends without a value is reported where it ends
  expect (f.elems[n]!.next - 1) t exp
  return t

partial def letStmt (n : Nat) : B Unit := do
  let f ← file
  let cx ← read
  let parts := f.nodes n
  let pat := parts.find? (fun c => isPatternKind (f.kind c))
  let ann := parts.find? (fun c => isType (f.kind c))
  let init := parts.find? (fun c => some c != pat && some c != ann && f.kind c != "PermBinds")
  let annTy := ann.map (readTy cx.w cx.sc ·)
  if let some a := ann then
    for tok in notTypes cx.w cx.fi a do report "P0209" tok
  let mut t := Ty.unknown
  let mut mode := Mode.val
  match init with
  | some e =>
    if f.kind e == "RefExpr" then
      -- `let r = &p;` names a place (`values.alias`)
      t ← expr (f.nodes e)[0]! annTy
      mode := if f.has e "Mut" then .mut else .shr
      -- only a place is named (`values.alias`, `P0220`)
      if (← placeRoot (f.nodes e)[0]!).isNone then report "P0220" e
      else if mode == .mut then changeable (f.nodes e)[0]! e
    else
      let found ← expr e annTy
      t := annTy.getD found
  | none =>
    t ← match annTy with
      | some a => pure a
      | none => fresh
  if let some p := pat then
    pattern p t mode
    -- `let x;` is given its value later
    if init.isNone then
      if let some tok := f.child p "Ident" then
        modify fun s => { s with locals := s.locals.modify tok fun l => { l with later := true } }

partial def ifExpr (n : Nat) (exp : Option Ty) (res : Bool) : B Ty := do
  let f ← file
  let parts := f.nodes n
  let _ ← expr parts[0]! (some .bool)
  match parts[2]? with
  | none =>
    let _ ← expr parts[1]! (some unit)
    let t := unit
    expect n t exp
    return t
  | some els =>
    let a ← exprR parts[1]! exp res
    let target := exp.getD a
    let b ← exprR els (some target) res
    if (← shallow a) == .never then return b
    return a

partial def loopBody (body : Nat) (marker : Option Nat) : B Unit := do
  let _ ← withLoop marker (do let _ ← expr body (some unit))

partial def withLoop (id : Option Nat) (k : B Unit) : B (Bool × Unit) := do
  modify fun s => { s with loops := id :: s.loops, broke := false :: s.broke }
  k
  let broke := (← get).broke.head!
  modify fun s => { s with loops := s.loops.tail, broke := s.broke.tail }
  return (broke, ())

partial def forExpr (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let parts := f.nodes n
  let pat := parts.find? (fun c => isPatternKind (f.kind c))
  let head := parts.find? (fun c => some c != pat && f.kind c != "Block")
  let body := parts.find? (fun c => f.kind c == "Block")
  let elem ← match head with
    | some h =>
      if f.kind h == "RefExpr" then
        -- `for x in &p` (`ops.for.lend`)
        let _ ← expr (f.nodes h)[0]! none
        pure .unknown
      else if f.kind h == "RangeExpr" then
        -- `ops.for`: over a range of integers
        let v ← fresh .int
        for e in f.nodes h do let _ ← expr e (some v)
        record h .unknown
        pure v
      else
        let _ ← expr h none
        pure .unknown
    | none => pure .unknown
  if let some p := pat then pattern p elem .val
  if let some b := body then loopBody b none
  let t := unit
  expect n t exp
  return t

partial def binary (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let parts := f.nodes n
  let op := operator f n
  let (l, r) := (parts[0]!, parts[1]!)
  if ["===", "!==", "==>", "<==>"].contains op then
    -- the logic's operators (`logic.eq`)
    report "P0213" n
    let _ ← expr l none
    let _ ← expr r none
    return .error
  if ["==", "!=", "<", ">", "<=", ">="].contains op then
    let a ← expr l none
    let _ ← expr r (some a)
    let ok ← if op == "==" || op == "!=" then hasEq a else hasOrd a
    if !ok then report "P0206" n
    let t := Ty.bool
    expect n t exp
    return t
  if ["&&", "||"].contains op then
    let _ ← expr l (some .bool)
    let _ ← expr r (some .bool)
    expect n .bool exp
    return .bool
  if ["<<", ">>"].contains op then
    let a ← expr l exp
    let _ ← expr r (some (.int "u32"))
    if !(← numeric a false false) then
      report "P0206" n
      return .error
    return a
  -- arithmetic and bits: both operands of one type
  let a ← expr l exp
  let _ ← expr r (some a)
  let bits := ["&", "|", "^"].contains op
  if !(← numeric a bits (!bits)) then
    report "P0206" n
    return .error
  return a

/-- Whether an operator on integers is defined on a type: and on `bool`
for the bit operators, and on floats for arithmetic (`ops.int.bits`). -/
partial def numeric (t : Ty) (bool : Bool) (float : Bool) : B Bool := do
  match ← shallow t with
  | .int _ | .unknown | .error | .param _ => return true
  | .bool => return bool
  | .float _ => return float
  | .var i =>
    match (← get).vkinds[i]! with
    | .float => return float
    | _ => return true
  | _ => return false

/-- Whether a type of the program implements an interface by a name. -/
partial def implements (key : String) (names : List String) : B Bool := do
  let w := (← read).w
  return ((w.ifaces[key]?).getD #[]).any (names.contains ·)

/-- Equality (choice 1): the primitive types and `Ptr`; tuples, `Option` and
`Result` whose parts have it; a type of the program that implements
`PartialEq` or `Eq`. -/
partial def hasEq (t : Ty) : B Bool := do
  match ← shallow t with
  | .int _ | .float _ | .bool | .char | .str | .ptr _ => return true
  | .unknown | .error | .param _ | .var _ | .never => return true
  | .tuple ts => ts.allM hasEq
  | .adt k as =>
    let w := (← read).w
    let std := match w.adts[k]? with
      | some a => w.files[a.file]!.standard && (a.name == "Option" || a.name == "Result")
      | none => false
    if std then as.allM hasEq else implements k ["PartialEq", "Eq"]
  | _ => return false

/-- Ordering (choice 1): numbers and `char`; tuples whose parts have it; a
type of the program that implements `PartialOrd` or `Ord`. -/
partial def hasOrd (t : Ty) : B Bool := do
  match ← shallow t with
  | .int _ | .float _ | .char => return true
  | .unknown | .error | .param _ | .var _ | .never => return true
  | .tuple ts => ts.allM hasOrd
  | .adt k _ => implements k ["PartialOrd", "Ord"]
  | _ => return false

partial def prefixExpr (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let op := ((f.children n).find? (fun c => f.isToken c)).map f.text |>.getD ""
  let inner := (f.nodes n)[0]!
  match op with
  | "*" =>
    let _ ← expr inner none
    return .unknown
  | "-" =>
    -- a negative number is one literal
    let t ← if f.kind inner == "Lit" then literal inner exp else expr inner exp
    match ← shallow t with
    | .int name =>
      -- choice 3
      if !signed name then report "P0206" n
      return t
    | .float _ | .var _ | .unknown | .error | .param _ => return t
    | _ =>
      report "P0206" n
      return .error
  | "!" =>
    let t ← expr inner exp
    match ← shallow t with
    | .int _ | .bool | .var _ | .unknown | .error | .param _ => return t
    | _ =>
      report "P0206" n
      return .error
  | _ => expr inner exp

partial def cast (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let parts := f.nodes n
  let target := readTy (← read).w (← read).sc parts[1]!
  let e := parts[0]!
  -- a number written directly under `as`, with no suffix, takes the type it
  -- is converted to
  let bare := f.kind e == "Lit" &&
    ((f.children e)[0]?.map (fun t => f.kind t == "Int" && (suffix (f.text t)).isNone)).getD false
  if bare && isInt target then
    let _ ← expr e (some target)
  else
    let src ← expr e none
    -- `as` converts between integer types only (choice 2)
    let fromOk ← match ← shallow src with
      | .int _ | .unknown | .error | .param _ => pure true
      | .var i => pure ((← get).vkinds[i]! != .float)
      | _ => pure false
    let toOk := match target with
      | .int _ | .unknown | .error | .param _ => true
      | _ => false
    if !(fromOk && toOk) then report "P0206" n
  expect n target exp
  return target

/-- Whether an expression is a place (`values.place`), and if it is, the
local it is rooted in, if any. A call is a place when the function returns
by `&` or `&mut`, or when this stage does not know it; a method call always
is (choice 6). -/
partial def placeRoot (n : Nat) : B (Option (Option Nat)) := do
  let f ← file
  let w := (← read).w
  match f.kind n with
  | "PathExpr" =>
    match (pathToks f n).back? with
    | some last => match ← nameOf last with
      | .loc d _ => return some (some d)
      | .item key => return (if w.kinds[key]? == some "StaticItem" then some none else none)
      | .unresolved => return some none
      | _ => return none
    | none => return none
  | "FieldExpr" | "IndexExpr" => placeRoot (f.nodes n)[0]!
  | "ParenExpr" | "WithPerms" => placeRoot (f.nodes n)[0]!
  | "PrefixExpr" => return some none
  | "MethodCall" => return some none
  | "CallExpr" =>
    let callee := (f.nodes n)[0]!
    if f.kind callee == "PathExpr" then
      if let some last := (pathToks f callee).back? then
        if let .item key := ← nameOf last then
          if let some i := w.fnOf[key]? then
            return (if w.fns[i]!.retMode == .val then none else some none)
    return some none
  | "TupleExpr" =>
    for p in f.nodes n do
      if (← placeRoot p).isNone then return none
    return some none
  | _ => return none

/-- A place changed: assigned, or borrowed by `&mut`. It is changed only
through `mut` or `&mut` (`values.local`, `P0210`). -/
partial def changeable (place : Nat) (at_ : Nat) : B Unit := do
  match ← placeRoot place with
  | some (some d) =>
    match (← get).locals[d]? with
    | some l => if !(l.mutable || l.later) then report "P0210" at_
    | none => pure ()
  | _ => pure ()

partial def assign (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let parts := f.nodes n
  let op := operator f n
  let place := parts[0]!
  -- only a place is assigned (`P0220`)
  if (← placeRoot place).isNone then
    report "P0220" n
    let _ ← expr parts[1]! (some .unknown)
    expect n unit exp
    return unit
  changeable place n
  let a ← expr place none
  if op == "<<=" || op == ">>=" then
    let _ ← expr parts[1]! (some (.int "u32"))
  else
    let _ ← expr parts[1]! (some a)
  expect n unit exp
  return unit

/-- The arguments of a call against the parameters, each with its mode
(`values.modes.call-site`). -/
partial def args (n : Nat) (params : Array (Mode × Ty)) : B Unit := do
  let f ← file
  let some a := f.child n "Args" | return
  let given := f.nodes a
  if given.size != params.size then report "P0201" n
  for i in [0:given.size] do
    let g := given[i]!
    match params[i]? with
    | some (m, t) =>
      let (written, inner) :=
        if f.kind g == "RefExpr" then
          (if f.has g "Mut" then Mode.mut else .shr, (f.nodes g)[0]!)
        else (.val, g)
      if written != m then report "P0202" g
      if written == .mut then changeable inner g
      let _ ← expr inner (some t)
    | none =>
      let inner := if f.kind g == "RefExpr" then (f.nodes g)[0]! else g
      let _ ← expr inner (some .unknown)

/-- The arguments of a call this stage does not know: each against a type
not known, which a number then takes. -/
partial def unknownArgs (n : Nat) : B Unit := do
  let f ← file
  let some a := f.child n "Args" | return
  for g in f.nodes a do
    let inner := if f.kind g == "RefExpr" then (f.nodes g)[0]! else g
    let _ ← expr inner (some .unknown)

partial def callSig (n : Nat) (s : FnSig) (receiver : Bool) (exp : Option Ty) : B Ty := do
  let vs ← instantiate s.generics
  let ps := s.params.map fun p => (p.mode, p.ty.subst vs)
  let ps := if receiver then
      match s.receiver, s.owner with
      | some (m, _), some o => #[(m, o.subst vs)] ++ ps
      | _, _ => ps
    else ps
  args n ps
  let t := s.ret.subst vs
  expect n t exp
  return t

partial def call (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let callee := (f.nodes n)[0]!
  let w := (← read).w
  if f.kind callee == "PathExpr" then
    let toks := pathToks f callee
    let some last := toks.back? | return .error
    match ← nameOf last with
    | .loc d "nested" =>
      if let some i := w.localFns[keyOf w.files[(← read).fi]! d]? then return ← callSig n w.fns[i]! false exp
    | .item key =>
      if let some i := w.fnOf[key]? then return ← callSig n w.fns[i]! false exp
      if w.adts.contains key then
        -- a struct is built with `S { .. }`, not called (`P0209`)
        report "P0209" last
        unknownArgs n
        return .error
    | .variant key v =>
      if let some a := w.adts[key]? then
        let vs ← instantiate a.generics
        let payload := (a.variants[v]?.map (·.2)).getD []
        let mut bad := false
        if let some al := f.child n "Args" then
          for g in f.nodes al do
            if f.kind g == "RefExpr" then
              -- what a variant holds is a value (`values.second-class`)
              report "P0211" g
              bad := true
        if bad then
          if let some al := f.child n "Args" then
            let given := f.nodes al
            if given.size != payload.length then report "P0201" n
            for (g, u) in given.toList.zip (payload ++ List.replicate given.size .unknown) do
              if f.kind g == "RefExpr" then
                let _ ← expr (f.nodes g)[0]! none
                record g .error
              else let _ ← expr g (some (u.subst vs))
          let t := Ty.adt key (vs.toList.map fun _ => Ty.error)
          expect n t exp
          return t
        args n (payload.toArray.map fun t => (Mode.val, t.subst vs))
        let t := Ty.adt key vs.toList
        expect n t exp
        return t
    | .member =>
      -- `Type::f(..)`: a function of the type's own `impl` blocks
      if toks.size ≥ 2 then
        let owner ← match ← nameOf toks[toks.size - 2]! with
          | .item key => pure (some key)
          | .selfType => match (← read).sig.owner with
            | some (.adt k _) => pure (some k)
            | _ => pure none
          | _ => pure none
        if let some key := owner then
          let name := f.text last
          let found := ((w.methods[key]?).getD #[]).find? (fun i => w.fns[i]!.name == name)
          if let some i := found then
            checkVisibility w.fns[i]!.vis w.fns[i]!.visFile last
            return ← callSig n w.fns[i]! true exp
      unknownArgs n
      return .unknown
    | _ => pure ()
  -- something this stage does not know how to call: a closure, a function
  -- pointer, a function of `std` still to be written
  let ty ← expr callee none
  match ← shallow ty with
  | .int _ | .float _ | .bool | .char | .str | .tuple _ | .array .. | .adt .. | .ptr _ =>
    report "P0209" ((pathToks f callee).back?.getD callee)
    unknownArgs n
    return .error
  | _ =>
    unknownArgs n
    return .unknown

partial def methodCall (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let w := (← read).w
  let recv := (f.nodes n)[0]!
  let rt ← expr recv none
  let name := ((f.children n).find? (fun c => f.kind c == "Ident")).map f.text |>.getD ""
  match ← adtOf rt with
  | some (a, _) =>
    let own := ((w.methods[a.key]?).getD #[]).find? (fun i => w.fns[i]!.name == name)
    let viaIface := ((w.ifaceMethods[a.key]?).getD #[]).find? (fun i => w.fns[i]!.name == name)
    match own <|> viaIface with
    | some i =>
      let s := w.fns[i]!
      checkVisibility s.vis s.visFile ((f.child n "Ident").getD n)
      let vs ← instantiate s.generics
      if let some o := s.owner then let _ ← unify (o.subst vs) rt
      if let some (.mut, _) := s.receiver then changeable recv recv
      args n (s.params.map fun p => (p.mode, p.ty.subst vs))
      let t := s.ret.subst vs
      expect n t exp
      return t
    | none =>
      unknownArgs n
      -- the standard types' methods, and an interface's default methods,
      -- are not declared to this stage
      if (← read).w.files[a.file]!.standard then return .unknown
      if !((w.ifaces[a.key]?).getD #[]).isEmpty then return .unknown
      -- a method the type does not have (`P0203`)
      if let some tok := (f.children n).find? (fun c => f.kind c == "Ident") then report "P0203" tok
      return .error
  | none =>
    -- a receiver whose type is not found yet: what it is will not be known
    if let .var _ := ← shallow rt then let _ ← unify rt .unknown
    unknownArgs n
    return (if (← shallow rt) == .error then .error else .unknown)

partial def fieldOf (n : Nat) : B Ty := do
  let f ← file
  let recv := (f.nodes n)[0]!
  let rt ← expr recv none
  let some tok := (f.children n).find? (fun c => f.kind c == "Ident" || f.kind c == "Int") | return .error
  let name := f.text tok
  match ← shallow rt with
  | .tuple ts =>
    match name.toNat? >>= (ts[·]?) with
    | some t => return t
    | none =>
      report "P0203" tok
      return .error
  | .adt k as =>
    match (← read).w.adts[k]? with
    | some a =>
      match a.fields.find? (·.name == name) with
      | some fl =>
        checkVisibility fl.vis a.file tok
        return fl.ty.subst as.toArray
      | none =>
        report "P0203" tok
        return .error
    | none => return .unknown
  | .unknown | .error | .var _ => return .unknown
  -- the fields of a standard type declared by rule are not this stage's
  | .ptr _ => return .unknown
  | _ =>
    report "P0203" tok
    return .error

partial def structLit (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let w := (← read).w
  let some path := f.child n "PathExpr" | return .error
  let some last := (pathToks f path).back? | return .error
  let key ← match ← nameOf last with
    | .item key => pure (some key)
    | .selfType => match (← read).sig.owner with
      | some (.adt k _) => pure (some k)
      | _ => pure none
    | _ => pure none
  let fields (fty : String → Option Ty) : B Unit := do
    for fi in f.nodes n do
      if f.kind fi != "FieldInit" then continue
      let some tok := f.child fi "Ident" | continue
      match (f.nodes fi)[0]? with
      | some e => let _ ← expr e (fty (f.text tok))
      | none => pure ()
  let notStruct : B Ty := do
    fields (fun _ => some .unknown)
    let t ← match ← nameOf last with
      | .unresolved => pure Ty.error
      | .item _ => pure Ty.error
      | _ => pure Ty.unknown
    expect n t exp
    return t
  let some key := key | notStruct
  let some a := w.adts[key]? | notStruct
  if a.kind != "StructItem" then
    -- an enum or union is built by a variant (`P0209`)
    report "P0209" last
    fields (fun _ => some .unknown)
    return .error
  let vs ← instantiate a.generics
  for fi in f.nodes n do
    if f.kind fi != "FieldInit" then continue
    let some tok := f.child fi "Ident" | continue
    if let some fl := a.fields.find? (·.name == f.text tok) then checkVisibility fl.vis a.file tok
    let fty := ((a.fields.find? (·.name == f.text tok)).map (·.ty.subst vs)).getD .unknown
    match (f.nodes fi)[0]? with
    | some e => let _ ← expr e (some fty)
    | none =>
      -- `Point { x }`: the local of the name
      match ← nameOf tok with
      | .loc d _ =>
        if let some l := (← get).locals[d]? then
          if !(← unify l.ty fty) then report "P0200" tok
      | _ => pure ()
  let t := Ty.adt key vs.toList
  expect n t exp
  return t

partial def matchExpr (n : Nat) (exp : Option Ty) (res : Bool) : B Ty := do
  let f ← file
  let parts := f.nodes n
  let scrut := parts[0]!
  let mut st := Ty.unknown
  let mut mode := Mode.val
  if f.kind scrut == "RefExpr" then
    st ← expr (f.nodes scrut)[0]! none
    mode := if f.has scrut "Mut" then .mut else .shr
    if mode == .mut then changeable (f.nodes scrut)[0]! scrut
  else
    st ← expr scrut none
  let mut result : Option Ty := exp
  let mut found : Option Ty := none
  for arm in parts.extract 1 parts.size do
    if f.kind arm != "MatchArm" then continue
    let ap := f.nodes arm
    if let some p := ap[0]? then pattern p st mode
    let rest := ap.extract 1 ap.size
    -- a guard, then the body
    if rest.size == 2 then let _ ← expr rest[0]! (some .bool)
    if let some body := rest.back? then
      let t ← exprR body result res
      if (← shallow t) != .never && found.isNone then
        found := some t
        if result.isNone then result := some t
  return found.getD .never

/-- A pattern against the type of what it matches, binding its names with
the mode the value is held by. -/
partial def pattern (n : Nat) (t : Ty) (mode : Mode) : B Unit := do
  let f ← file
  let w := (← read).w
  match f.kind n with
  | "IdentPat" =>
    let some tok := f.child n "Ident" | return
    match ← nameOf tok with
    | .item key =>
      -- a constant matched against
      if let some ct := w.values[key]? then
        if !(← unify ct t) then report "P0200" n
    | .variant key _ =>
      if let some a := w.adts[key]? then
        let vs ← instantiate a.generics
        if !(← unify (.adt key vs.toList) t) then report "P0200" n
    | _ =>
      let l : Local := { ty := t, mode, mutable := f.has n "Mut" || mode == .mut }
      modify fun s => { s with locals := s.locals.insert tok l }
      for sub in f.nodes n do pattern sub t mode
  | "WildPat" | "RestPat" => pure ()
  | "LitPat" =>
    let lt ← match (f.nodes n)[0]? with
      | some l => expr l none
      | none => pure Ty.unknown
    if !(← unify lt t) then report "P0200" n
  | "TuplePat" =>
    let subs := f.nodes n
    match ← shallow t with
    | .tuple ts =>
      if ts.length != subs.size then report "P0200" n
      for (p, u) in subs.toList.zip ts do pattern p u mode
    | .var _ =>
      let parts ← subs.mapM (fun _ => fresh)
      let _ ← unify t (.tuple parts.toList)
      for (p, u) in subs.toList.zip parts.toList do pattern p u mode
    | _ => for p in subs do pattern p .unknown mode
  | "TupleStructPat" | "PathPat" | "StructPat" => patternOf n t mode
  | k => unsupported k

partial def patternOf (n : Nat) (t : Ty) (mode : Mode) : B Unit := do
  let f ← file
  let w := (← read).w
  match f.kind n with
  | "TupleStructPat" | "PathPat" =>
    let toks := ((f.children n).toList.takeWhile (fun c => f.isToken c)).filter
      (fun c => f.kind c == "Ident")
    let subs := f.nodes n
    match toks.getLast? with
    | some last =>
      match ← nameOf last with
      | .variant key v =>
        match w.adts[key]? with
        | some a =>
          let vs ← instantiate a.generics
          if !(← unify (.adt key vs.toList) t) then report "P0200" n
          let payload := (a.variants[v]?.map (·.2)).getD []
          if payload.length != subs.size then report "P0201" n
          for (p, u) in subs.toList.zip payload do pattern p (u.subst vs) mode
        | none => for p in subs do pattern p .unknown mode
      | _ => for p in subs do pattern p .unknown mode
    | none => for p in subs do pattern p .unknown mode
  | "StructPat" =>
    let toks := ((f.children n).toList.takeWhile (fun c => f.isToken c)).filter
      (fun c => f.kind c == "Ident")
    let fields ← match toks.getLast? with
      | some last => match ← nameOf last with
        | .item key => match w.adts[key]? with
          | some a =>
            let vs ← instantiate a.generics
            if !(← unify (.adt key vs.toList) t) then report "P0200" n
            for fp in f.nodes n do
              if let some tok := f.child fp "Ident" then
                if let some fl := a.fields.find? (·.name == f.text tok) then checkVisibility fl.vis a.file tok
            pure (a.fields.map fun fl => (fl.name, fl.ty.subst vs))
          | none => pure #[]
        | _ => pure #[]
      | none => pure #[]
    for fp in f.nodes n do
      if f.kind fp != "FieldPat" then continue
      let some tok := f.child fp "Ident" | continue
      let ft := ((fields.find? (·.1 == f.text tok)).map (·.2)).getD .unknown
      match (f.nodes fp)[0]? with
      | some p => pattern p ft mode
      | none =>
        let l : Local := { ty := ft, mode, mutable := mode == .mut }
        modify fun s => { s with locals := s.locals.insert tok l }
  | k => unsupported k

end

/-! ## Each function -/

/-- Whether a body is written `{ .. }`, to come (`mod.std.pending`). -/
def toCome (f : SFile) (b : Nat) : Bool :=
  match (f.nodes b).toList with
  | [s] =>
    let e := if f.kind s == "ExprStmt" then (f.nodes s)[0]? else some s
    match e with
    | some e => f.kind e == "RangeExpr" && (f.nodes e).isEmpty
    | none => false
  | _ => false

/-- The types found in one function's body, or why it was not checked. -/
def checkFn (w : World) (s : FnSig) : Option (Except String BSt) := do
  let f := w.files[s.file]!.src
  let b ← f.child s.node "Block"
  if let some pos := externFunctionError w s then
    return .ok { errors := #[("P0221", f.line pos)] }
  if s.logic || toCome f b then none
  let sc : TyScope := { file := s.file, generics := s.generics, selfTy := s.owner }
  let run : B Unit := do
    for p in s.params do
      let l : Local := { ty := p.ty, mode := p.mode, mutable := p.mutable || p.mode == .mut }
      modify fun st => { st with locals := st.locals.insert p.decl l }
    if let some (m, tok) := s.receiver then
      let l : Local := { ty := s.owner.getD .unknown, mode := m, mutable := m == .mut }
      modify fun st => { st with locals := st.locals.insert tok l }
    let _ ← exprR b (some s.ret) true
    -- numbers nothing fixed (`types.primitive`)
    let st ← get
    for i in [0:st.vars.size] do
      if st.vars[i]!.isNone then
        match st.vkinds[i]! with
        | .int => bind i (.int "i32")
        | .float => bind i (.float 64)
        | .any => pure ()
    let exprs ← (← get).exprs.mapM fun (n, t) => do return (n, ← zonk t)
    let mut locals : Std.HashMap Nat Local := {}
    for (d, l) in (← get).locals.toList do
      let t ← zonk l.ty
      locals := locals.insert d { l with ty := t }
    modify fun st => { st with exprs, locals }
  let ((), st) := (run { w, fi := s.file, sig := s, sc }).run {}
  match st.unsupported with
  | some why => some (.error why)
  | none => some (.ok st)

def codes : List String :=
  ["P0200", "P0201", "P0202", "P0203", "P0204", "P0206", "P0209", "P0210", "P0211", "P0212", "P0213",
   "P0220", "P0221", "P0222"]

def checkAll (files : Array TFile) (alone : Bool) : Array FileResult × Array String := Id.run do
  let w := build files
  let mut out : Array FileResult := files.map fun tf =>
    { pkg := tf.pkg, path := tf.path, uses := #[], errors := #[], skipped := #[] }
  for (fi, pos) in externTypeErrors w do
    out := out.modify fi fun r => { r with errors := r.errors.push ("P0222", w.files[fi]!.src.line pos) }
  for s in w.fns do
    let f := w.files[s.file]!.src
    out := out.modify s.file fun r => { r with uses := r.uses.push (s.node, s.text) }
    -- the errors of the types the signature writes
    let written := ((f.child s.node "Params").map (fun ps => (f.nodes ps).flatMap (f.nodes ·))).getD #[] ++
      ((f.child s.node "Ret").map (fun r => (f.nodes r) ++
        ((f.child r "NamedRet").map (fun nr => (f.nodes nr).flatMap (f.nodes ·))).getD #[])).getD #[]
    for t in written do
      if isType (f.kind t) then
        let errs := (typeErrors w s.file t).map fun (c, tok) => (c, f.line tok)
        out := out.modify s.file fun r => { r with errors := r.errors ++ errs }
    match checkFn w s with
    | none => pure ()
    | some (.error why) =>
      let stop := f.elems[s.node]!.next
      out := out.modify s.file fun r =>
        { r with skipped := r.skipped.push (s.node, stop, f.line s.node, f.line (stop - 1), why) }
    | some (.ok st) =>
      let uses := st.exprs.map (fun (n, t) => (n, "expr " ++ t.text)) ++
        st.locals.toArray.map (fun (d, l) =>
          (d, "local " ++ (if l.mutable then "mut " else "") ++ l.mode.text ++ l.ty.text))
      out := out.modify s.file fun r => { r with uses := r.uses ++ uses, errors := r.errors ++ st.errors }
  let keep := (List.range files.size).filter fun i => alone || !files[i]!.standard
  return (keep.toArray.map (out[·]!), #[])

end Reference.Types
