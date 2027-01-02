import Lean
import Reference.FinishLogic

/-! Test adapter only. Read the restricted fixtures, retaining all function
bodies. Fail the build on unknown syntax. This is not a parser theorem. -/
namespace Reference.Shared.Fixture
open Lean Proverb.CoreSpec

deriving instance Lean.ToExpr for Mode
deriving instance Lean.ToExpr for Ty
deriving instance Lean.ToExpr for Need
deriving instance Lean.ToExpr for ArrayIndex
deriving instance Lean.ToExpr for ProofValue
deriving instance Lean.ToExpr for Contract.Slots
deriving instance Lean.ToExpr for Contract.Arguments
deriving instance Lean.ToExpr for Atom
deriving instance Lean.ToExpr for Direction
deriving instance Lean.ToExpr for LetPlacePattern
deriving instance Lean.ToExpr for EnumPattern
deriving instance Lean.ToExpr for Tree
deriving instance Lean.ToExpr for Record
deriving instance Lean.ToExpr for EnumDecl
deriving instance Lean.ToExpr for CmpOp
deriving instance Lean.ToExpr for Header
deriving instance Lean.ToExpr for World
deriving instance Lean.ToExpr for Input

abbrev Parser := StateT (List String) (Except String)

def peek : Parser String := do return (← get).headD ""
def pop : Parser String := do
  let x::xs ← get | throw "unexpected end"
  set xs
  return x

def eat (s : String) : Parser Bool := do
  if (← peek) != s then return false
  discard pop
  return true

def want (s : String) : Parser Unit := do
  let t ← pop
  unless t == s do throw s!"expected {s}, found {t}"

def commaList (stop : String) (p : Parser α) : Parser (List α) := do
  let mut xs := []
  while !(← eat stop) do
    xs := (← p) :: xs
    unless ← eat "," do want stop; break
  return xs.reverse

def nat (s : String) : Parser Nat := do
  let some n := (s.replace "_" "").toNat? | throw s!"not a number {s}"
  return n

def simpleTy (s : String) : Parser Ty := do
  if s == "Merged" then throw "gap: Merged"
  if s == "bool" then return .bool
  if s == "usize" then return Ty.word
  if s.startsWith "i" || s.startsWith "u" then
    return .int (← nat (s.drop 1).toString) (s.startsWith "i")
  return .record s

partial def ty (cs : List (String × Nat)) (enums : List String := []) : Parser Ty := do
  if ← eat "(" then
    let ts ← commaList ")" (ty cs enums)
    return if ts.isEmpty then .unit else .tuple ts
  if ← eat "[" then
    let t ← simpleTy (← pop)
    want ";"
    let s ← pop
    let n ← match cs.lookup s with | some n => pure n | none => nat s
    want "]"
    return .array t n
  let name ← pop
  if enums.contains name then pure (.enumType name) else simpleTy name

def number (s : String) (neg : Bool) (hint : Ty) (child : Bool) : Parser Atom := do
  let digits := s.takeWhile fun c => c.isDigit || c == '_'
  let n ← nat digits.toString
  let suffix := (s.drop digits.toString.length).toString
  if child then
    let explicit ← if suffix == "" then pure none else some <$> simpleTy suffix
    return .integer n neg explicit
  let t ← if suffix == "" then pure hint else simpleTy suffix
  let .int w signed size := t | throw "expected integer context"
  if neg && !signed then return .negativeUnsigned n w
  return .num (if neg then -(Int.ofNat n) else n) w signed size

partial def atom (hint : Ty) (child := false) : Parser Atom := do
  if ← eat "{" then
    let x ← pop
    want "="
    let n ← nat (← pop)
    want ";"
    let result ← atom hint true
    want "}"
    return .writeIndex x n result
  let neg ← eat "-"
  let x ← pop
  if neg || x.toList.head?.any Char.isDigit then return ← number x neg hint child
  if x == "true" || x == "false" then return .bool (x == "true")
  if ← eat ":" then
    want ":"
    let tag ← pop
    let args ← if ← eat "(" then commaList ")" (atom hint true) else pure []
    return .variant x tag args
  if ← eat "." then
    let f ← pop
    let mut fields := [f]
    while ← eat "." do fields := fields ++ [← pop]
    return if fields.length == 1 then .field x f else .nested x fields
  if ← eat "[" then
    let n ← nat (← pop)
    want "]"
    return .element x n
  if ← eat "(" then
    let actuals ← commaList ")" do
      let m ← if ← eat "&" then do
        pure (if ← eat "mut" then Mode.mut else Mode.shr)
      else pure Mode.val
      if m != .val then
        if let root :: "[" :: i :: "]" :: rest ← get then
          set rest
          return (m,Atom.indexed root (i.toNat?.elim (.localVar i) .literal))
      return (m,← atom hint true)
    if actuals.any (·.1 != .val) then
      return .passing x (actuals.map Prod.fst) (actuals.map Prod.snd)
    let [(_,arg)] := actuals | throw "call arity outside fragment"
    return match arg with
      | .localVar name => .applied x name
      | value => .callValue x value
  if ← eat "{" then
    let fields ← commaList "}" do
      let f ← pop
      let value ← if ← eat ":" then atom hint true else pure (.localVar f)
      return (f,value)
    return .record x fields
  return .localVar x

def localPattern (first : String) : Parser (Option LetPlacePattern) := do
  if first == "_" then return some .wildcard
  if first == "(" then
    return some (.tuple (← commaList ")" do
      let x ← pop
      pure (if x == "_" then none else some x)))
  if ← eat "{" then
    let fields ← commaList "}" do
      let field ← pop
      if field == "." then
        want "."
        return none
      let x ← if ← eat ":" then pop else pure field
      return some (field, if x == "_" then none else some x)
    return some (.record first (fields.filterMap id) (fields.any Option.isNone))
  return none

-- Only a function block has an implicit unit return. A branch falls through.
partial def block (result : Ty) (outer : Bool) : Parser Tree := do
  if ← eat "}" then return if outer then .implicitReturn else .done
  if ← eat "prove!" then
    want "("
    let x ← pop
    let f ← if ← eat "." then some <$> pop else pure none
    want "="; want "="; want "="
    let t ← pop
    let rhs ← if t.toList.head?.any Char.isDigit then ProofValue.literal <$> nat t
      else pure (.localVar t)
    want ")"; want ";"
    return .statement (.proveEq x f rhs) (← block result outer)
  if ← eat "loop" then
    want "{"
    let b ← block result false
    return .loop b (← block result outer)
  if (← peek) == "break" || (← peek) == "continue" then
    let way := if (← pop) == "break" then Direction.leave else Direction.again
    discard (eat ";")
    if ← eat "}" then return .transfer way
    return .afterTerminal (.transfer way) (← block result outer)
  if ← eat "return" then
    let a ← if (← peek) == ";" || (← peek) == "}" then pure Atom.unit else atom result
    if ← eat ";" then
      if ← eat "}" then return .ret a
      return .afterTerminal (.ret a) (← block result outer)
    want "}"
    return .ret a
  if ← eat "if" then
    let x ← pop
    want "{"
    if (← peek).toList.head?.any Char.isDigit then
      let a ← atom result
      want "}"; want "else"; want "{"
      let b ← atom result
      want "}"
      if outer && (← eat "}") then return .tailIf x (.ret a) (.ret b)
      return .valueIf x a b false (← block result outer)
    let yes ← block result false
    let no ← if ← eat "else" then do want "{"; block result false else pure Tree.done
    if outer then
      if let (.ret _, .ret _) := (yes, no) then
        if ← eat "}" then return .tailIf x yes no
    return .branch x yes no (← block result outer)
  if ← eat "match" then
    discard (eat "*")
    let root ← pop
    want "{"
    let first ← pop
    if (← peek) != ":" then
      let some pat ← localPattern first | throw "unknown place match pattern"
      want "="; want ">"
      if !(← eat "{") then
        let a ← atom result
        discard (eat ",")
        want "}"
        if outer && result != .unit && (← peek) == "}" then
          want "}"
          return .matchPlace pat root (.ret a) .done
        discard (eat ";")
        return .matchPlace pat root (.statement a .done) (← block result outer)
      let arm ← block result false
      discard (eat ",")
      want "}"
      discard (eat ";")
      return .matchPlace pat root arm (← block result outer)
    set (first :: (← get))
    let mut arms := []
    while !(← eat "}") do
      let ty ← pop
      want ":"; want ":"
      let variant ← pop
      let positions ← if ← eat "(" then
        commaList ")" (do let b ← pop; pure (if b == "_" then none else some b))
      else pure []
      want "="; want ">"; want "{"
      arms := (⟨ty,variant,positions⟩,← block result false) :: arms
      discard (eat ",")
    discard (eat ";")
    return .matchEnum root arms.reverse (← block result outer)
  if ← eat "let" then
    let mutable ← eat "mut"
    let x ← pop
    let pat ← localPattern x
    let annotation ← if ← eat ":" then some <$> simpleTy (← pop) else pure none
    if ← eat ";" then return .pending x annotation mutable (← block result outer)
    let t := annotation.getD result
    want "="
    if x == "_" && (← eat "if") then
      let c ← pop
      want "{"
      let a ← atom t
      want "}"; want "else"; want "{"
      let b ← atom t
      want "}"; want ";"
      return .valueIf c a b true (← block result outer)
    if let some pat := pat then
      let temp := "$temporary." ++ toString (← get).length
      let init ← atom t
      want ";"
      let rest ← block result outer
      match init with
      | .localVar root => return .letPlace pat root rest
      | .field .. | .nested .. => throw "pattern on field place"
      | _ =>
        return .bind temp init (.letPlace pat temp rest)
    let a ← atom t
    want ";"
    return .bind x a (← block result outer) mutable
  if let f :: "(" :: "&" :: "mut" :: a :: "[" :: i :: "]" :: "," ::
      "&" :: "mut" :: b :: "[" :: j :: "]" :: ")" :: ";" :: rest ← get then
    if a == b && i.toNat?.isNone && j.toNat?.isNone then
      set rest
      return .elements f a i j (← block result outer)
  match ← get with
  | x :: "." :: _ => do
    let saved ← get
    want x
    let mut path := []
    while ← eat "." do path := path ++ [← pop]
    if !(← eat "=") then
      set saved
      let a ← atom result
      if ← eat ";" then return .statement a (← block result outer)
      want "}"
      return .ret a
    let value ← atom result true
    want ";"
    return .assign x value (← block result outer) path
  | "*" :: x :: "}" :: rest =>
    set rest
    return .ret (.localVar x)
  | "*" :: x :: "=" :: _ | x :: "=" :: _ =>
    discard (eat "*")
    want x; want "="
    let v ← atom result true
    want ";"
    return .assign x v (← block result outer)
  | _ =>
    let a ← atom result
    if ← eat ";" then
      let k ← block result outer
      if let .applied f x := a then return .call f x k
      return .statement a k
    want "}"
    return .ret a

def need (cs : List (String × Nat)) : Parser Need := do
  want "@"; want "("
  let x ← pop
  let op ← pop
  if op == "=" then
    want "="; want "="
    let n ← nat (← pop)
    want ")"
    return .equal x n
  let y ← pop
  want ")"
  if op == "!" then throw "malformed comparison"
  if op == "≠" then return .apart x y
  unless op == "<" do throw "unsupported comparison"
  if let some n := cs.lookup y <|> y.toNat? then return .bound x n
  return .lt x y

def parse (cs : List (String × Nat)) : Parser (List Input) := do
  let mut w : World := {}
  let mut fs : List (String × Header × Tree) := []
  while !(← get).isEmpty do
    let deriveCopy ← if ← eat "#" then do
      for t in ["[","derive","("] do want t
      if ← eat "!Discard" then throw "linear pattern classes outside fragment"
      for t in ["Copy",")","]"] do want t
      unless ["struct","enum"].contains (← peek) do throw "Copy attribute outside an aggregate"
      pure true
    else pure false
    match ← pop with
    | "use" =>
      want "std"; want ":"; want ":"; want "mem"; want ":"; want ":"
      let f ← pop
      unless f == "swap" do throw "unknown import"
      want ";"
      let u := Ty.int 32 false
      let sig : Header := {params := [("a",.mut,u),("b",.mut,u)], finalEquals := [("a","b"),("b","a")]}
      w := {w with functions := (f,sig) :: w.functions}
    | "struct" =>
      let name ← pop
      want "{"
      let fields ← commaList "}" do
        let x ← pop
        want ":"
        return (x, ← ty cs (w.enums.map Prod.fst))
      w := {w with records := (name,{fields,copy := deriveCopy}) :: w.records}
    | "enum" =>
      let name ← pop
      want "{"
      let variants ← commaList "}" do
        let variant ← pop
        let fields ← if ← eat "(" then commaList ")" (ty cs (w.enums.map Prod.fst)) else pure []
        return (variant,fields)
      w := {w with enums := (name,{variants,copy := deriveCopy}) :: w.enums}
    | "impl" =>
      want "Drop"; want "for"
      let name ← pop
      unless (w.records.lookup name).isSome do throw "missing record"
      w := {w with records := w.records.map fun (x,d) => (x,{d with drop := d.drop || x == name})}
      want "{"
      for assoc in ["Needs","NeedsMut","Gives"] do
        for t in ["type",assoc,"="] do want t
        unless (← eat "(") && (← eat ")") do throw "gap: non-unit Drop Needs, NeedsMut or Gives"
        want ";"
      for t in ["fn","drop","(","&","mut","self",")","needs","(","&","Needs",",","&","mut",
          "NeedsMut",")","gives","(","Gives",")","{"] do want t
      let b ← block .unit true
      want "}"
      fs := ("$method." ++ name,{params := [("self",.mut,.record name)],dropDef := true},b) :: fs
    | "fn" =>
      let name ← pop
      want "("
      let params ← commaList ")" do
        let x ← pop
        want ":"
        let m ← if ← eat "&" then do
          pure (if ← eat "mut" then Mode.mut else Mode.shr)
        else pure Mode.val
        return (x,m, ← ty cs (w.enums.map Prod.fst))
      let mut result := Ty.unit
      if ← eat "-" then
        want ">"
        let named ← eat "("
        if named then discard pop; want ":"
        result ← ty cs (w.enums.map Prod.fst)
        if named then want ")"
      let needs ← if ← eat "needs" then do want "("; commaList ")" (need cs) else pure []
      let finalEquals ← if ← eat "gives" then do
        want "("
        commaList ")" do
          want "@"; want "("; want "final!"; want "("
          let x ← pop
          want ")"; want "="; want "="; want "="
          let y ← pop
          want ")"
          return (x,y)
      else pure []
      want "{"
      -- As in FinishImport, a written star uses the parameter's place.
      -- Keep the name for writtenDeref to check against the parameter mode.
      let before ← get
      let body ← block result true
      let tokens := before.take (before.length - (← get).length)
      let writtenStars := (tokens.zip (tokens.drop 1)).filterMap fun (t,x) =>
        if t == "*" then some x else none
      fs := (name,{params,result,needs,finalEquals,writtenStars},body) :: fs
    | t => throw s!"unsupported item {t}"
  if fs.isEmpty then throw "no functions"
  w := {w with functions := (fs.map fun (x,h,_) => (x,h)) ++ w.functions}
  return fs.reverse.map fun (_,h,b) => ⟨w,h,b.fold resolve "body" h.bindings⟩

def read (text : String) : Except String (List Input) := do
  let code := String.intercalate " " ((text.splitOn "\n").map fun s => ((s.splitOn "//").headD "").trimAscii.toString)
  let spaced := "#{}()[]:;.,@&<>≠=+-*".toList.foldl (fun s c =>
    s.replace (String.singleton c) (" " ++ String.singleton c ++ " ")) (code.replace "!==" "≠")
  let ts := (spaced.splitOn " ").filter (· != "")
  let (body,cs) ← match ts.dropWhile (· != "const") with
    | [] => pure (ts,[])
    | ["const",x,":","usize","=",a,"+",b,";"] => do
      let n ← (nat a).run' []
      let m ← (nat b).run' []
      unless n + m < 2^64 do throw "length overflows usize"
      pure (ts.takeWhile (· != "const"),[(x,n+m)])
    | _ => throw "expected closed addition"
  (parse cs).run' body

syntax "fixture% " str (" replacing " str " with " str)? : term
elab_rules : term
  | `(fixture% $path:str $[replacing $before:str with $after:str]?) => do
      let .lit (.strVal source) ← Elab.Term.elabTerm (← `(include_str $path)) none
        | throwError "expected source file"
      let mut code := source
      if let (some lhs, some rhs) := (before,after) then
        code := source.replace lhs.getString rhs.getString
        if code == source then throwError "mutation did not apply"
      match read code with
      | .error e => throwError "{path.getString}: {e}"
      | .ok ps => return Lean.toExpr ps

end Reference.Shared.Fixture
