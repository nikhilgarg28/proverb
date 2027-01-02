import Reference.Cst
import Reference.FinishLogic

/-! Adapter from the compiler's concrete syntax JSON to the shared fragment.
Every node consumed below comes from the compiler tree. Text is inspected
only for a token's spelling. Unsupported constructs carry a reason. -/
namespace Reference.Shared.JsonInput
open Lean Proverb.CoreSpec

abbrev File := Reference.SFile
abbrev Lengths := List (String × Nat)

def _root_.Option.require (value : Option α) (why : String) : Except String α :=
  match value with
  | some a => .ok a
  | none => .error why

def child (f : File) (n : Nat) (kind : String) : Except String Nat :=
  (f.child n kind).require s!"expected {kind} in {f.kind n}"

def node (f : File) (n ix : Nat) : Except String Nat :=
  ((f.nodes n)[ix]?).require s!"missing child {ix} of {f.kind n}"

def ident (f : File) (n : Nat) : Except String String :=
  (fun i => f.text i) <$> child f n "Ident"

def fieldName (f : File) (n : Nat) : Except String String :=
  if let some token := f.child n "Int" then pure (f.text token) else ident f n

def simplePath (f : File) (n : Nat) : Except String String := do
  let #[seg] := f.nodes n | throw s!"qualified or generic {f.kind n}"
  unless f.kind seg == "PathSeg" && (f.nodes seg).isEmpty do throw "unsupported path segment"
  ident f seg

def primitive (name : String) : Option Ty := do
  if name == "usize" then return Ty.word
  if name == "isize" then return .int 64 true true
  if name == "bool" then return .bool
  let sign ← name.toList.head?
  unless sign == 'i' || sign == 'u' do none
  let bits ← (name.drop 1).toString.toNat?
  unless [8,16,32,64,128].contains bits do none
  return .int bits (sign == 'i')

def literalNat (text : String) : Except String Nat :=
  (text.replace "_" "").toNat?.require "nondecimal integer"

def lengthAtom (f : File) (cs : Lengths) (n : Nat) : Except String Nat := do
  match f.kind n with
  | "Lit" => literalNat (f.text (← child f n "Int"))
  | "PathExpr" =>
    let x ← simplePath f n
    (cs.lookup x).require "unresolved array length"
  | _ => throw "nonconstant array length"

-- The parser represents shifts and inclusive comparisons as sequences
-- of tokens. Match the entire operator, never an individual character.
private def operatorTokens (f : File) (n : Nat) : List String :=
  ((f.children n).filter f.isToken).toList.map f.kind

def lengthDecl (f : File) (n : Nat) : Except String (String × Nat) := do
  let x ← ident f n
  let t ← node f n 0
  unless f.kind t == "PathType" && (← simplePath f t) == "usize" do
    throw "constant type outside fragment"
  let e ← node f n 1
  let len ← if f.kind e == "BinExpr" && operatorTokens f e == ["Plus"] then do
    pure ((← lengthAtom f [] (← node f e 0)) + (← lengthAtom f [] (← node f e 1)))
  else lengthAtom f [] e
  unless len < 2^64 do throw "array length overflows usize"
  return (x,len)

partial def ty (f : File) (cs : Lengths) (n : Nat) : Except String Ty := do
  match f.kind n with
  | "PathType" =>
    let seg ← node f n 0
    if (ident f seg).toOption == some "Merged" then throw "gap: Merged"
    let x ← simplePath f n
    let isEnum := (f.nodes 0).any fun item =>
      f.kind item == "EnumItem" && (ident f item).toOption == some x
    return (primitive x).getD (if isEnum then .enumType x else .record x)
  | "TupleType" =>
    if (f.nodes n).isEmpty then return .unit
    return .tuple (← (f.nodes n).mapM (ty f cs)).toList
  | "ArrayType" => return .array (← ty f cs (← node f n 0)) (← lengthAtom f cs (← node f n 1))
  | k => throw s!"unsupported type {k}"

def parameter (f : File) (cs : Lengths) (n : Nat) : Except String (String × Mode × Ty) := do
  unless f.kind n == "Param" do throw "non-value parameter"
  let x ← ident f n
  let t ← node f n 0
  if f.kind t != "RefType" then return (x,.val,← ty f cs t)
  return (x,if f.has t "Mut" then .mut else .shr,← ty f cs (← node f t 0))

def integer (s : String) (neg : Bool) : Except String Atom := do
  let digits := s.takeWhile (fun c => c.isDigit || c == '_')
  let v ← literalNat digits.toString
  let suffix := (s.drop digits.toString.length).toString
  let explicit ← if suffix.isEmpty then pure none else some <$> (primitive suffix).require "integer suffix"
  return .integer v neg explicit

def callParts (f : File) (e : Nat) : Except String (String × Array Nat) := do
  let callee ← node f e 0
  if f.kind callee == "FieldExpr" then throw "gap: ops.deref.auto"
  let fn ← simplePath f callee
  let args ← child f e "Args"
  return (fn,f.nodes args)

def variantPath (f : File) (n : Nat) : Option (String × String) := do
  let #[ty,tag] := f.nodes n | none
  guard (f.kind n == "PathExpr" && #[ty,tag].all fun i =>
    f.kind i == "PathSeg" && (f.nodes i).isEmpty)
  return (← (ident f ty).toOption,← (ident f tag).toOption)

-- spec: ops.deref.written
-- Parse the operand first. In particular *x.f is not (*x).f.
private partial def unparen (f : File) (n : Nat) : Except String Nat := do
  if f.kind n == "ParenExpr" then unparen f (← node f n 0) else pure n

def starRoot (f : File) (n : Nat) : Except String String := do
  unless operatorTokens f n == ["Star"] do throw "gap: ops.deref.written"
  let x ← unparen f (← node f n 0)
  unless f.kind x == "PathExpr" do throw "gap: ops.deref.trait"
  simplePath f x

private def xorName (e : Nat) := "$xor." ++ toString e

private partial def assignmentPlace (f : File) (n : Nat) :
    Except String (String × List String) := do
  if f.kind n == "ParenExpr" then return ← assignmentPlace f (← node f n 0)
  if f.kind n == "DerefExpr" then return (← starRoot f n, [])
  if f.kind n == "FieldExpr" then
    let (root, path) ← assignmentPlace f (← node f n 0)
    return (root, path ++ [← fieldName f n])
  return (← simplePath f n, [])

private def importsItem (f : File) (path : List String) : Bool :=
  (f.nodes 0).any fun i =>
    f.kind i == "UseItem" && (f.useParts i).segs.toList.map (f.text ·) == path

partial def comparison (f : File) (cs : Lengths) (parameters : Params) (n : Nat) : Except String Need := do
  let b ← unparen f n
  if f.kind b == "PrefixExpr" && operatorTokens f b == ["Bang"] then
    return .neg (← comparison f cs parameters (← node f b 0))
  if f.kind b == "BinExpr" then
    let pair := fun token => operatorTokens f b == [token,token]
    if pair "Amp" || pair "Pipe" || operatorTokens f b == ["Implies"] then
      unless (f.nodes b).size == 2 do throw "named operands outside fragment"
      let left ← comparison f cs parameters (← node f b 0)
      let right ← comparison f cs parameters (← node f b 1)
      if pair "Amp" then return .conj left right
      if pair "Pipe" then return .disj left right
      return .imp left right
  if ["PathExpr","PathType"].contains (f.kind b) && (simplePath f b).toOption == some "False" &&
      importsItem f ["std","logical","False"] then return .falseProp
  unless f.kind b == "BinExpr" do throw "noncomparison requirement"
  let x ← simplePath f (← node f b 0)
  let y ← node f b 1
  let op := operatorTokens f b
  if op == ["Gt"] || op == ["Lt","Eq"] then
    let q ← if f.kind y == "PathExpr" then
        pure (Need.lt (← simplePath f y) x)
      else do
        unless f.kind y == "Lit" do throw "expected literal threshold"
        pure (.above x (← literalNat (f.text (← child f y "Int"))))
    return if op == ["Gt"] then q else .neg q
  if operatorTokens f b == ["EqEqEq"] && f.kind y == "PathExpr" then return .same x (← simplePath f y)
  if operatorTokens f b == ["EqEqEq"] then
    let .integer n false suffix ← integer (f.text (← child f y "Int")) false
      | throw "expected integer equality"
    match suffix with
    | none => return .equal x n
    | some (.int 32 false false) => return .equalU32 x n
    | _ => throw "unsupported equality suffix"
  if operatorTokens f b == ["NeEq"] then return .apart x (← simplePath f y)
  unless op == ["Lt"] || op == ["Gt","Eq"] do throw "non-bound requirement"
  let wrap := fun (q : Need) => if op == ["Lt"] then q else .neg q
  if f.kind y == "PathExpr" then
    let name ← simplePath f y
    if parameters.any (fun (x,_,_) => x == name) then return wrap (.lt x name)
  match lengthAtom f cs y with
  | .ok len => return wrap (.bound x len)
  | .error _ => return wrap (.lt x (← simplePath f y))

private def proofName (f : File) (n : Nat) : Except String (Option String) := do
  if f.kind n == "Hole" then return none
  unless f.kind n == "PathExpr" do throw "unsupported proof term"
  return some (← simplePath f n)

private def proofExpr (f : File) (cs : Lengths) (e : Nat) (due : Option Need := none) :
    Except String Atom := do
  let paren ← child f e "ParenExpr"
  let byName ← match f.nodes e with
    | #[_] => pure none
    | #[_,term] => proofName f term
    | _ => throw "unsupported proof initializer"
  if f.kind (← node f paren 0) == "Hole" then
    let some q := due | throw "no proof due"
    if byName.isNone then throw "missing explicit proof"
    return .prove q byName
  let q ← comparison f cs [] paren
  if due.any (· != q) then throw "different written proof template"
  return .prove q byName

private def inputs (f : File) (n : Nat) : Except String (Contract.Slots (Option String)) := do
  if f.kind n == "Args" then return .positional (← (f.nodes n).toList.mapM (proofName f))
  unless f.kind n == "NamedPerms" do throw "expected proof arguments"
  return .named (← (f.nodes n).toList.mapM fun entry => do
    let #[arg] := f.nodes entry | throw "expected named proof argument"
    return (← ident f entry,← proofName f arg))

private def outputs (f : File) (n : Nat) : Except String (Contract.Slots String) := do
  if f.has n "Ident" && !f.has n "LParen" then return .positional [← ident f n]
  if f.has n "LParen" then
    unless (f.children n).all (fun i => ["LParen","RParen","Ident","Comma"].contains (f.kind i)) do
      throw "unsupported positional proof binder"
    return .positional (((f.children n).filter (fun i => f.kind i == "Ident")).map f.text).toList
  let names ← child f n "NamedPerms"
  return .named (← (f.nodes names).toList.mapM fun entry => do
    let #[a,b] := (f.children entry).filter (fun t => f.kind t == "Ident")
      | throw "expected named proof binder"
    return (f.text a,f.text b))

private def withProofs (a : Atom) (args : Contract.Arguments) : Except String Atom :=
  match a with
  | .passing f ms xs _ => pure (.passing f ms xs args)
  | .applied f x => pure (.passing f [.val] [.localVar x] args)
  | .callValue f x => pure (.passing f [.val] [x] args)
  | _ => throw "expected call with proof arguments"

private def hasContract (f : File) (name : String) : Bool :=
  (f.nodes 0).any fun i => f.kind i == "FnItem" && (f.has i "Needs" || f.has i "Gives") &&
    (ident f i).toOption == some name

partial def atom (f : File) (n : Nat) : Except String Atom := do
  match f.kind n with
  | "PathExpr" =>
    if let some (ty,tag) := variantPath f n then return .variant ty tag []
    return .localVar (← simplePath f n)
  | "Lit" =>
    if let some k := f.child n "Int" then integer (f.text k) false
    else if f.has n "True" then pure (.bool true)
    else if f.has n "False" then pure (.bool false)
    else throw "unsupported literal"
  | "PrefixExpr" =>
    unless operatorTokens f n == ["Minus"] do throw "unsupported prefix expression"
    let e ← node f n 0
    integer (f.text (← child f e "Int")) true
  | "DerefExpr" => return .localVar (← starRoot f n)
  | "FieldExpr" =>
    let (x,path) ← assignmentPlace f n
    return match path with | [field] => .field x field | _ => .nested x path
  | "WithPerms" =>
    let #[call,proofs] := f.nodes n | throw "expected call and proof arguments"
    withProofs (← atom f call) {needs := ← inputs f proofs}
  | "CallExpr" =>
    if let some (ty,tag) := variantPath f (← node f n 0) then
      let args := f.nodes (← child f n "Args")
      return .variant ty tag (← args.mapM (atom f)).toList
    let (name,args) ← callParts f n
    if name == "unreachable" && importsItem f ["std","ops","unreachable"] then
      let #[proof] := args | throw "unreachable expects one proof"
      return .absurd (← proofName f proof)
    if hasContract f name || args.size > 1 || args.any (fun a => f.kind a == "RefExpr") then
      let actuals ← args.toList.mapM fun a => do
        if f.kind a == "RefExpr" then
          let m := if f.has a "Mut" then Mode.mut else Mode.shr
          let e ← node f a 0
          if f.kind e == "IndexExpr" then
            let i ← node f e 1
            let idx ← if f.kind i == "PathExpr" then ArrayIndex.localVar <$> simplePath f i
              else ArrayIndex.literal <$> lengthAtom f [] i
            return (m,Atom.indexed (← simplePath f (← node f e 0)) idx)
          return (m,← atom f e)
        return (Mode.val,← atom f a)
      return .passing name (actuals.map Prod.fst) (actuals.map Prod.snd)
    let #[arg] := args | throw "call arity outside fragment"
    match ← atom f arg with
    | .localVar x => return .applied name x
    | value => return .callValue name value
  | "ParenExpr" => atom f (← node f n 0)
  | "TupleExpr" =>
    unless (f.nodes n).isEmpty do throw "nonempty tuple expression"
    return .unit
  | "StructExpr" =>
    let name ← simplePath f (← node f n 0)
    let fields ← ((f.nodes n).drop 1).mapM fun part => do
      unless f.kind part == "FieldInit" do throw "record initializer outside fragment"
      let field ← ident f part
      let v ← if f.has part "Colon" then atom f (← node f part 0) else pure (.localVar field)
      return (field,v)
    return .record name fields.toList
  | "Block" =>
    if let #[st] := f.nodes n then
      unless f.kind st == "ExprStmt" && !f.has st "Semi" do throw "expected block value"
      let v ← node f st 0
      if f.kind v == "WithPerms" && f.kind (← unparen f (← node f v 0)) != "CallExpr" then
        throw "return entries outside function tail"
      return ← atom f v
    let #[first,last] := f.nodes n | throw "expected assignment and result"
    unless f.kind first == "ExprStmt" && f.has first "Semi" &&
        f.kind last == "ExprStmt" && !f.has last "Semi" do throw "unsupported argument block"
    let assign ← child f first "AssignExpr"
    unless operatorTokens f assign == ["Eq"] do throw "expected simple assignment"
    let x ← simplePath f (← node f assign 0)
    let n ← literalNat (f.text (← child f (← node f assign 1) "Int"))
    return .writeIndex x n (← atom f (← node f last 0))
  | "IndexExpr" =>
    let idx ← node f n 1
    return .element (← simplePath f (← node f n 0)) (← lengthAtom f [] idx)
  | k => throw s!"unsupported expression {k}"

def elemArg (f : File) (n : Nat) : Except String (String × String) := do
  unless f.kind n == "RefExpr" && f.has n "Mut" do throw "non-mutable argument in element pair"
  let e ← node f n 0
  unless f.kind e == "IndexExpr" do throw "non-element argument in element pair"
  return (← simplePath f (← node f e 0),← simplePath f (← node f e 1))

private def comparisonName (e : Nat) := "$compare." ++ toString e

-- Conditions and boolean locals use the same typed primitive. Preserve
-- both the written operand order and the full operator token sequence.
private def runtimeOp (f : File) (n : Nat) : Except String CmpOp := do
  unless f.kind n == "BinExpr" && (f.nodes n).size == 2 do throw "expected binary comparison"
  match operatorTokens f n with
  | ["EqEq"] => return .eq
  | ["Ne"] => return .ne
  | ["Gt"] => return .gt
  | ["Lt"] => return .lt
  | ["Gt","Eq"] => return .ge
  | ["Lt","Eq"] => return .le
  | _ => throw "unsupported comparison"

private def operands (f : File) (n : Nat) : Except String (Atom × Atom) := do
  let operand : Nat → Except String Atom := fun i => do
    let a ← atom f (← unparen f (← node f n i))
    unless a matches .integer _ false _ | .localVar _ | .bool _ do throw "comparison operand"
    pure a
  return (← operand 0,← operand 1)

private def runtimeComparison (f : File) (n : Nat) : Except String Atom := do
  discard (runtimeOp f n)
  let (a,b) ← operands f n
  return .passing (comparisonName n) [.val,.val] [a,b]

private partial def testSubject (f : File) (e : Nat) : Except String (Nat × Bool) := do
  let n ← unparen f e
  if f.kind n == "PrefixExpr" && operatorTokens f n == ["Bang"] then
    let (x,negative) ← testSubject f (← node f n 0)
    return (x,!negative)
  return (n,false)

private def reverseArms : Tree → Tree
  | .branch c l r k => .branch c r l k
  | .tailIf c l r => .tailIf c r l
  | .valueIf c l r d k => .valueIf c r l d k
  | t => t

private def condition (f : File) (e : Nat) : Except String (String × (Tree → Tree)) := do
  if f.has e "Colon" then throw "named condition outside fragment"
  let (cond,negative) ← testSubject f (← node f e 0)
  let wrap : Tree → Tree := if negative then reverseArms else id
  if f.kind cond == "BinExpr" then
    let value ← runtimeComparison f cond
    let c := "$guard." ++ toString e
    return (c,fun t => .bind c value (wrap t))
  let c ← if f.kind cond == "DerefExpr" then starRoot f cond else simplePath f cond
  return (c,wrap)

def armParts (f : File) (e : Nat) : Except String (String × (Tree → Tree) × Nat × Option Nat) := do
  -- Written stars are checked against parameter modes by writtenDeref.
  -- The branch reads the same boolean place as a direct parameter read.
  let (c,wrap) ← condition f e
  let yes ← node f e 1
  let no := (f.nodes e)[2]?
  unless f.kind yes == "Block" && no.all (fun x => f.kind x == "Block") do
    throw "else-if or non-block arm"
  return (c,wrap,yes,no)

def tailAtom (f : File) (b : Nat) : Option Atom := do
  let #[stmt] := f.nodes b | none
  if f.kind stmt != "ExprStmt" || f.has stmt "Semi" then none
  else (node f stmt 0 >>= atom f).toOption

-- The CST distinguishes a written semicolon, an expression in tail
-- position and a control-flow statement with its own braces.
private def simpleBinder (f : File) (n : Nat) : Except String (Option String) := do
  match f.kind n with
  | "WildPat" => pure none
  | "IdentPat" =>
    if f.has n "Mut" then throw "mutable pattern binding outside fragment"
    some <$> ident f n
  | _ => throw "nested pattern outside fragment"

private def letPlacePattern (f : File) (n : Nat) : Except String LetPlacePattern := do
  match f.kind n with
  | "WildPat" => pure .wildcard
  | "TuplePat" => return .tuple (← (f.nodes n).toList.mapM (simpleBinder f))
  | "StructPat" =>
    let mut fields := []
    let mut rest := false
    for part in f.nodes n do
      match f.kind part with
      | "FieldPat" =>
        let field ← ident f part
        let b ← if f.has part "Colon" then node f part 0 >>= simpleBinder f else pure (some field)
        fields := (field,b)::fields
      | "RestPat" => rest := true
      | _ => throw "qualified record pattern outside fragment"
    return .record (← ident f n) fields.reverse rest
  | _ => throw "pattern outside owned-place fragment"

private def enumPattern (f : File) (n : Nat) : Except String EnumPattern := do
  unless ["TupleStructPat","PathPat"].contains (f.kind n) do throw "match pattern outside enum fragment"
  let #[typeName,variant] := (f.children n).filter (fun m => f.kind m == "Ident")
    | throw "qualified enum variant outside fragment"
  return ⟨f.text typeName,f.text variant,← (f.nodes n).toList.mapM (simpleBinder f)⟩

private def patternRoot (f : File) (n : Nat) : Except String (String × (Tree → Tree)) := do
  match ← atom f n with
  | .localVar x => return (x,id)
  | .field .. | .nested .. => throw "pattern on field place"
  | value =>
    let x := "$temporary." ++ toString n
    return (x,fun body => .bind x value body)

-- A suffix on a call supplies its inputs. On a scalar return it
-- supplies the enclosing function's outgoing proofs.
private def returnTree (f : File) (n : Nat) : Except String Tree := do
  let e ← unparen f n
  if f.kind e == "WithPerms" then
    let #[value,proofs] := f.nodes e | throw "expected result and return proofs"
    if f.kind (← unparen f value) != "CallExpr" then
      return .ret (← atom f value) (← inputs f proofs)
  return .ret (← atom f e)

-- The temporary is initialized exactly on edges which supply a value.
-- No proof binder enters the scope of a sibling expression.
private partial def tailAssignment (f : File) (dst : String) (slots : Contract.Slots String)
    (nodeId : Nat) : Except String Tree := do
  let n ← unparen f nodeId
  if f.kind n == "Block" then
    let #[st] := f.nodes n | throw "branch with local statements outside tail fragment"
    unless f.kind st == "ExprStmt" do throw "expected expression arm"
    let v ← node f st 0
    if f.has st "Semi" && f.kind v != "ReturnExpr" then throw "expected arm value"
    return ← tailAssignment f dst slots v
  if f.kind n == "ReturnExpr" then
    let some v := (f.nodes n)[0]? | return .ret .unit
    return ← returnTree f v
  let value ← atom f n
  let rhs ← match value with
    | .passing callee ms xs args => do
      unless ms.all (· == .val) && xs.all (fun a => a matches .localVar _ | .integer .. | .bool _) do
        throw "complex branch arguments outside tail fragment"
      pure (Atom.passing callee ms xs {args with tail := some (n,slots)})
    | .localVar _ | .integer .. | .bool _ => pure value
    | _ => throw "unsupported arm value"
  return .assign dst rhs .done

private def tailBinding (f : File) (st v : Nat) (x : String) (mutable : Bool)
    (annotation : Option Ty) (next : Tree) : Except String Tree := do
  let slots ← match f.child st "PermBinds" with
    | some binds => outputs f binds
    | none => pure .omitted
  if slots.values.contains x then throw "overlapping output names"
  let dst := "$tail." ++ toString st
  let rest := Tree.bind x (.localVar dst) next mutable
  let arm := tailAssignment f dst slots
  let checkEntries := fun (arms : List Tree) => do
    unless slots.values.isEmpty || arms.any (fun a => a matches .assign _ (.passing ..) ..) do
      throw "no call supplying branch entries"
  let body ← if f.kind v == "IfExpr" then do
      let (c,wrap,l,some r) ← armParts f v | throw "expected else for conditional value"
      let left ← arm l
      let right ← arm r
      checkEntries [left,right]
      pure (wrap (.branch c left right rest))
    else do
      let root ← simplePath f (← node f v 0)
      let arms ← ((f.nodes v).drop 1).toList.mapM fun a => do
        unless f.kind a == "MatchArm" && !f.has a "If" do throw "unsupported match arm"
        let pat ← enumPattern f (← node f a 0)
        unless pat.names.isEmpty do throw "payload binders outside tail fragment"
        return (pat,← arm (← node f a 1))
      checkEntries (arms.map Prod.snd)
      pure (Tree.matchEnum root arms rest)
  return .pending dst annotation false body

partial def block (f : File) (cs : Lengths) (r : Ty) (outer : Bool) (n : Nat) : Except String Tree :=
  statements f cs r outer (f.nodes n).toList
where
  statements (f : File) (cs : Lengths) (r : Ty) (outer : Bool) : List Nat → Except String Tree
    | [] => pure (if outer then .implicitReturn else .done)
    | st :: rest => do
      let next := fun _ : Unit => statements f cs r outer rest
      match f.kind st with
      | "LetStmt" =>
        let ns := (f.nodes st).drop 1
        if f.has st "WildPat" && !f.has st "Colon" then
          if let some e := ns[0]? then
            if f.kind e == "IfExpr" then
              let (c,wrap,l,some r') ← armParts f e | throw "discarded conditional without else"
              let (some a,some b) := (tailAtom f l,tailAtom f r')
                | throw "discarded conditional arms outside fragment"
              return wrap (.valueIf c a b true (← next ()))
        let pattern ← node f st 0
        if ["WildPat","TuplePat","StructPat"].contains (f.kind pattern) then
          unless !f.has st "Colon" && f.has st "Eq" do throw "annotated or deferred pattern"
          let value ← ns.back?.require "missing pattern initializer"
          let (root,wrap) ← patternRoot f value
          return wrap (.letPlace (← letPlacePattern f pattern) root (← next ()))
        let pat ← child f st "IdentPat"
        let x ← ident f pat
        if let some ty := f.child st "ProofType" then
          unless f.has st "Eq" do throw "missing proof initializer"
          let v ← ns.back?.require "missing proof"
          let q ← comparison f cs [] (← node f ty 0)
          if f.kind v == "ProveExpr" then
            return .bind x (← proofExpr f cs v (some q)) (← next ()) (f.has pat "Mut")
          return .bind x (.prove q (← proofName f v)) (← next ()) (f.has pat "Mut")
        if !f.has st "Colon" && f.has st "Eq" then
          if let some v := ns.back? then
            if f.kind v == "ProveExpr" then
              if f.has pat "Mut" then throw "mutable proof needs a template"
              return .bind x (← proofExpr f cs v) (← next ()) false
        let annotated := f.has st "Colon"
        let annotation ← if annotated then some <$> (node f st 1 >>= ty f cs) else pure none
        if !f.has st "Eq" then return .pending x annotation (f.has pat "Mut") (← next ())
        let v ← ns.back?.require "missing initializer"
        if f.kind v == "IfExpr" || f.kind v == "MatchExpr" then
          return ← tailBinding f st v x (f.has pat "Mut") annotation (← next ())
        let init ← unparen f v
        let a ← if f.kind init == "BinExpr" then do
            if f.has st "PermBinds" then throw "comparison has no proof outputs"
            runtimeComparison f init
          else atom f v
        let a ← match f.child st "PermBinds" with
          | none => pure a
          | some binds => do
            let needs := match a with | .passing _ _ _ args => args.needs | _ => .omitted
            withProofs a {needs,gives := ← outputs f binds}
        return .bind x (annotation.elim a (.annotated a)) (← next ()) (f.has pat "Mut")
      | "ExprStmt" =>
        let e ← node f st 0
        match f.kind e with
        | "WhileExpr" =>
          let (c,wrap) ← condition f e
          let b ← block f cs r false (← child f e "Block")
          return .loop (wrap (.branch c b (.transfer .leave) .done)) (← next ())
        | "LoopExpr" =>
          let b ← block f cs r false (← child f e "Block")
          return .loop b (← next ())
        | "MatchExpr" =>
          let (root,wrap) ← patternRoot f (← node f e 0)
          let arms := (f.nodes e).drop 1
          let returns := outer && rest.isEmpty && !f.has st "Semi" && r != .unit
          if let #[arm] := arms then
            let pat ← node f arm 0
            if ["StructPat","TuplePat","WildPat"].contains (f.kind pat) then
              unless f.kind arm == "MatchArm" && !f.has arm "If" do throw "guarded place match"
              let b ← node f arm 1
              -- Preserve the tail result so typing does not reject it as a
              -- discarded statement before the borrowed-pattern gap is reached.
              let body ← if f.kind b == "Block" then block f cs r returns b
                else if returns then returnTree f b
                else pure (.statement (← atom f b) .done)
              let k ← if returns then pure .done else next ()
              return wrap (.matchPlace (← letPlacePattern f pat) root body k)
          let arms ← arms.toList.mapM fun arm => do
            unless f.kind arm == "MatchArm" && !f.has arm "If" do throw "guarded or unknown match arm"
            let pattern ← enumPattern f (← node f arm 0)
            let b ← node f arm 1
            let body ← if f.kind b == "Block" then block f cs r returns b
              else if returns then returnTree f b
              else pure (.statement (← atom f b) .done)
            return (pattern,body)
          if returns then return wrap (.matchEnum root arms .done)
          return wrap (.matchEnum root arms (← next ()))
        | "IfExpr" =>
          let (c,wrap,l,rhs) ← armParts f e
          -- A final unit statement retains its source join before the
          -- implicit return. A result-producing if returns from its arms.
          if outer && rest.isEmpty && !f.has st "Semi" && r != .unit then
            let yes ← block f cs r true l
            let no ← rhs.mapM (block f cs r true)
            return wrap (.tailIf c yes (no.getD .implicitReturn))
          if let some b := rhs then
            if let (some x,some y) := (tailAtom f l,tailAtom f b) then
              return wrap (.valueIf c x y (f.has st "Semi") (← next ()))
          let yes ← block f cs r false l
          let no ← rhs.mapM (block f cs r false)
          return wrap (.branch c yes (no.getD .done) (← next ()))
        | "AssignExpr" =>
          unless f.has st "Semi" do throw "assignment outside statement fragment"
          if operatorTokens f e == ["CaretEq"] then
            let lhs ← unparen f (← node f e 0)
            unless f.kind lhs == "DerefExpr" do throw "compound assignment outside fragment"
            let x ← starRoot f lhs
            let rhs ← atom f (← node f e 1)
            -- Evaluate the RHS before reading the parameter. XOR commutes.
            return .assign x (.passing (xorName e) [.val,.val] [rhs,.localVar x]) (← next ())
          unless operatorTokens f e == ["Eq"] do throw "assignment outside statement fragment"
          let (x,fields) ← assignmentPlace f (← node f e 0)
          let rhs ← node f e 1
          if fields.isEmpty && f.kind rhs == "ProveExpr" then
            -- The assignment has a proof due only for a kept binder.
            -- Its current template is instantiated by refreshProof.
            let paren ← child f rhs "ParenExpr"
            if f.kind (← node f paren 0) == "Hole" then
              let #[_,term] := f.nodes rhs | throw "missing proof after by"
              let some h ← proofName f term | throw "missing explicit proof"
              return .assign x (.proofInput (some h)) (← next ())
            return .assign x (← proofExpr f cs rhs) (← next ())
          if fields.isEmpty && f.kind rhs == "Hole" then return .assign x (.proofInput none) (← next ())
          return .assign x (← atom f rhs) (← next ()) fields
        | "ReturnExpr" | "BreakExpr" | "ContinueExpr" =>
          let transfer ← if f.kind e == "ReturnExpr" then do
            match (f.nodes e)[0]? with
            | none => pure (.ret .unit)
            | some value => returnTree f value
          else do
            unless (f.nodes e).isEmpty && (f.children e).size == 1 do throw "label or value on transfer"
            pure (.transfer (if f.kind e == "BreakExpr" then .leave else .again))
          if rest.isEmpty then return transfer
          return .afterTerminal transfer (← next ())
        | "ProveExpr" =>
          unless f.has st "Semi" do throw "expected proof statement"
          let paren ← child f e "ParenExpr"
          if let #[_,term] := f.nodes e then
            return .statement (.prove (← comparison f cs [] paren) (← proofName f term)) (← next ())
          unless (f.nodes e).size == 1 do throw "unsupported proof statement"
          if !(operatorTokens f (← node f paren 0) == ["EqEqEq"]) then
            return .statement (.prove (← comparison f cs [] paren) none) (← next ())
          let b ← node f paren 0
          unless f.kind b == "BinExpr" && operatorTokens f b == ["EqEqEq"] && f.has st "Semi" do
            throw "expected equality proof statement"
          let (x,fields) ← assignmentPlace f (← node f b 0)
          unless fields.length ≤ 1 do throw "expected a local or field"
          let r ← node f b 1
          let value ← if f.kind r == "PathExpr" then ProofValue.localVar <$> simplePath f r
            else do
              let .integer n false suffix ← integer (f.text (← child f r "Int")) false
                | throw "expected integer comparison"
              match suffix with
              | none => pure (.literal n)
              | some (.int 32 false false) => pure (.u32Literal n)
              | _ => throw "unsupported proof literal suffix"
          return .statement (.proveEq x fields.head? value) (← next ())
        | "CallExpr" =>
          if (variantPath f (← node f e 0)).isSome then
            let a ← atom f e
            if rest.isEmpty && !f.has st "Semi" && outer then return .ret a
            return .statement a (← next ())
          let (name,args) ← callParts f e
          if name == "unreachable" && importsItem f ["std","ops","unreachable"] then
            unless rest.isEmpty do throw "statements after unreachable"
            return .ret (← atom f e)
          if let #[a,b] := args then
            if let (.ok (x,i),.ok (y,j)) := (elemArg f a,elemArg f b) then
              if x == y && f.has st "Semi" then return .elements name x i j (← next ())
          if hasContract f name || args.size > 1 || args.any (fun a => f.kind a == "RefExpr") then
            let a ← atom f e
            if rest.isEmpty && !f.has st "Semi" && outer then return .ret a
            return .statement a (← next ())
          let #[arg] := args | throw "call arity outside fragment"
          let arg ← atom f arg
          if rest.isEmpty && !f.has st "Semi" then
            unless outer do throw "call in a value-producing statement arm"
            return .ret (match arg with | .localVar x => .applied name x | _ => .callValue name arg)
          match arg with
          | .localVar x => return .call name x (← next ())
          | value => return .statement (.callValue name value) (← next ())
        | _ =>
          if rest.isEmpty && !f.has st "Semi" && outer then return ← returnTree f e
          let v ← atom f e
          if rest.isEmpty && !f.has st "Semi" then
            let .unit := v | throw "value-producing statement arm"
          return .statement v (← next ())
      | k => throw s!"unsupported statement {k}"

def fn (f : File) (cs : Lengths) (item : Nat) : Except String (String × Header × Tree) := do
  let parts := f.nodes item
  if f.has item "Extern" then throw "extern function"
  unless (f.children item).all (fun i =>
      !f.isToken i || ["Fn","Ident","Arrow"].contains (f.kind i)) do
    throw "function modifier outside fragment"
  unless parts.all (fun n => ["Params","Ret","Needs","Gives","Block"].contains (f.kind n)) do
    throw "function declaration outside fragment"
  let name ← ident f item
  let raw := f.nodes (← child f item "Params")
  let (proofs,values) := raw.toList.partition fun n => f.has n "ProofType"
  let params ← values.mapM (parameter f cs)
  let mutableParams := (values.zip params).filterMap fun (i,x,_,_) =>
    if f.has i "Mut" then some x else none
  let (resultName,r) ← match f.child item "Ret" with
    | none => pure ("$result",Ty.unit)
    | some ret => do
      let t ← node f ret 0
      if f.kind t != "NamedRet" then pure ("$result",← ty f cs t)
      else
        let #[param] := f.nodes t | throw "expected one named result"
        let (x,.val,t) ← parameter f cs param | throw "borrowed result"
        pure (x,t)
  -- A standalone body may refer to erased inputs in its local telescope.
  -- Do not publish those inputs as contract slots at call sites.
  if !proofs.isEmpty then
    if proofs.any (fun i => f.has i "Mut") then throw "mutable proof parameter"
    for i in [:f.elems.size] do
      if f.kind i == "CallExpr" && (callParts f i).toOption.map Prod.fst == some name then
        throw "calling a function with proof parameters"
  let reqs := proofs ++ (((f.child item "Needs").map f.nodes).getD #[]).toList
  let needNames := reqs.map fun g => (f.child g "Ident").map f.text
  let requires ← reqs.mapM fun g => do
    comparison f cs params (← node f (← child f g "ProofType") 0)
  let mut finalEquals := []
  let mut gives := []
  for g in ((f.child item "Gives").map f.nodes).getD #[] do
    let e ← node f (← child f g "ProofType") 0
    let b ← unparen f e
    if let some left := f.child b "FinalExpr" then
      unless operatorTokens f b == ["EqEqEq"] && (← node f b 0) == left && gives.isEmpty do
        throw "expected leading final equality"
      finalEquals := finalEquals ++ [(← simplePath f (← node f left 0), ← simplePath f (← node f b 1))]
    else
      let label := ((f.child g "Ident").map f.text).getD ("$give." ++ toString gives.length)
      gives := gives ++ [(label,← comparison f cs ((resultName,.val,r)::params) e)]
  let names := params.map Prod.fst ++ needNames.filterMap id ++ gives.map Prod.fst
  unless names.Nodup && (gives.isEmpty || !names.contains resultName) do
    throw "overlapping contract names"
  let root ← child f item "Block"
  let mut stars := []
  let mut bound := []
  for i in [root:f.elems[root]!.next] do
    if f.kind i == "IdentPat" then bound := (← ident f i) :: bound
    if f.kind i == "DerefExpr" then
      let x ← starRoot f i
      if bound.contains x || (params.lookup x).isNone then
        throw "gap: dereference outside parameter fragment"
      stars := x :: stars
  if importsItem f ["std","ops","unreachable"] then
    if name == "unreachable" || names.contains "unreachable" || bound.contains "unreachable" then
      throw "shadowed unreachable"
  let body ← block f cs r true root
  return (name,{params,mutableParams,result := r,writtenStars := stars,needs := requires,needNames,resultName,gives,finalEquals},body)

def classes (f : File) (n : Nat) : Except String (Bool × Bool) := do
  match ((f.nodes n).filter (f.kind · == "Bounds")).toList with
  | [] => return (false,false)
  | [a] =>
    let #[b] := f.nodes a | throw "aggregate attribute outside fragment"
    let t ← node f b 0
    unless f.kind b == "Bound" &&
        (f.children a).toList.map (f.kind ·) ==
          ["Hash","LBracket","Ident","LParen","Bound","RParen","RBracket"] do
      throw "aggregate attribute outside fragment"
    match ← simplePath f t, f.has b "Bang" with
    | "Copy",false => return (true,false)
    | "Discard",true => return (false,true)
    | _,_ => throw "aggregate attribute outside fragment"
  | _ => throw "aggregate attribute outside fragment"

-- A bare reference argument is not a written reborrow. In a file
-- using prefix stars, do not misreport it as a value-mode disagreement.
private def checkImplicitArgs (f : File) (w : World) (item : Nat) : Except String Unit := do
  let some h := w.functions.lookup (← ident f item) | return
  for i in [item:f.elems[item]!.next] do
    if f.kind i != "CallExpr" then continue
    let .ok (name,args) := callParts f i | continue
    let some target := w.functions.lookup name | continue
    for (arg,(_,mode,_)) in args.toList.zip target.params do
      if mode == .val then continue
      let a ← unparen f arg
      if f.kind a != "PathExpr" then continue
      let some (m,_) := h.params.lookup (← simplePath f a) | continue
      if m != .val then throw "gap: ops.deref.coerce"

-- Determine the primitive's width only from a declared type, a literal
-- suffix or a copy of a previously typed place in an enclosing block.
-- The ordinary argument checker still verifies both actual operands.
private def comparisonType (f : File) (cs : Lengths) (params : Params)
    (item site : Nat) (x : String) : Except String Ty := do
  let mut types := params.map fun (name,_,t) => (name,some t)
  for block in [item:site] do
    if f.kind block != "Block" || !f.within site block then continue
    for st in f.nodes block do
      if f.kind st != "LetStmt" || f.elems[st]!.next > site then continue
      let some pat := f.child st "IdentPat" | continue
      let name ← ident f pat
      let t := if f.has st "Colon" then
          (node f st 1 >>= ty f cs).toOption
        else do
          let value ← (f.nodes st).back?
          match (← (atom f value).toOption) with
          | .integer _ _ suffix => suffix
          | .localVar y => (types.lookup y).join
          | _ => none
      types := (name,t)::types
  (types.lookup x).join.require "comparison operand type outside fragment"

def convert (f : File) : Except String (List Input) := do
  unless f.kind 0 == "File" do throw "invalid compiler tree root"
  let items := f.nodes 0
  let cs ← (items.filter (f.kind · == "ConstItem")).mapM (lengthDecl f)
  let cs := cs.toList
  unless uniqueNames (cs.map Prod.fst) do throw "duplicate constant name"
  let mut w : World := {}
  let mut rest : List (String × Header × Tree) := []
  for n in items do
    match f.kind n with
    | "ConstItem" => pure ()
    | "UseItem" =>
      let parts := f.useParts n
      let path := parts.segs.toList.map (f.text ·)
      unless parts.alias.isNone && parts.list.isNone && !f.has n "Vis" do
        throw "import outside fragment"
      if path == ["std","ops","unreachable"] || path == ["std","logical","False"] then
        if (items.filter fun i => f.kind i == "UseItem" &&
            (f.useParts i).segs.toList.map (f.text ·) == path).size != 1 then
          throw "duplicate logic import"
        continue
      unless path == ["std","mem","swap"] do throw "import outside fragment"
      let u := Ty.int 32 false
      let sig : Header := {params := [("a",.mut,u),("b",.mut,u)], finalEquals := [("a","b"),("b","a")]}
      w := {w with functions := ("swap",sig)::w.functions}
    | "StructItem" =>
      let name ← ident f n
      let ns := f.nodes n
      unless ns.all (fun x => ["Bounds","FieldList"].contains (f.kind x)) &&
          !f.isPermRecord n && !f.has n "Logical" do
        throw "record declaration outside fragment"
      let (copy,linear) ← classes f n
      if linear then w := {w with linearNames := name::w.linearNames}
      let fl ← child f n "FieldList"
      let fields ← (f.nodes fl).mapM fun fld => do
        unless f.kind fld == "Field" && (f.nodes fld).size == 1 do throw "record field outside fragment"
        return (← ident f fld,← ty f cs (← node f fld 0))
      w := {w with records := (name,{fields := fields.toList,copy})::w.records}
    | "EnumItem" =>
      let name ← ident f n
      unless (f.nodes n).all (fun item => ["Bounds","VariantList"].contains (f.kind item)) &&
          !f.has n "Logical" do throw "enum declaration outside fragment"
      let (copy,linear) ← classes f n
      if linear then w := {w with linearNames := name::w.linearNames}
      let variants ← (f.nodes (← child f n "VariantList")).mapM fun item => do
        let tag ← ident f item
        let fields ← match f.nodes item with
          | #[] => pure #[]
          | #[payload] => do
            unless f.kind payload == "TupleType" do throw "enum payload outside fragment"
            (f.nodes payload).mapM (ty f cs)
          | _ => throw "enum payload outside fragment"
        return (tag,fields.toList)
      w := {w with enums := (name,{variants := variants.toList,copy})::w.enums}
    | "ImplItem" =>
      let #[trait,forTy,body] := f.nodes n | throw "implementation outside fragment"
      unless f.kind body == "ItemList" && !f.has n "Unsafe" do
        throw "implementation outside fragment"
      let traitName ← simplePath f trait
      if ["Deref","DerefMut"].contains traitName then throw "gap: ops.deref.trait"
      unless traitName == "Drop" do throw "non-Drop implementation"
      let name ← simplePath f forTy
      unless (w.records.lookup name).isSome do throw "Drop before record declaration"
      let members := f.nodes body
      let associated := members.filter (f.kind · == "TypeItem")
      let names ← associated.mapM (ident f)
      unless names.size == 3 && ["Needs","NeedsMut","Gives"].all names.contains do
        throw "Drop associated types outside fragment"
      for item in associated do
        let t ← node f item 0
        unless f.kind t == "TupleType" && (f.nodes t).isEmpty do
          throw "gap: non-unit Drop Needs, NeedsMut or Gives"
      let #[method] := members.filter (f.kind · != "TypeItem") | throw "multiple Drop methods"
      unless (← ident f method) == "drop" && f.kind method == "FnItem" do throw "non-drop method"
      unless (f.nodes method).all (fun x => ["Params","Needs","Gives","Block"].contains (f.kind x)) &&
          !f.has method "Extern" do throw "Drop method signature outside fragment"
      let params ← child f method "Params"
      let #[selfParam] := f.nodes params | throw "Drop method parameters"
      unless f.kind selfParam == "SelfParam" && f.has selfParam "Mut" do throw "Drop receiver"
      let #[shared,mutable] := f.nodes (← child f method "Needs") | throw "Drop needs outside fragment"
      let #[output] := f.nodes (← child f method "Gives") | throw "Drop gives outside fragment"
      let shr ← node f shared 0
      let mutRef ← node f mutable 0
      unless f.kind shr == "RefType" && f.kind mutRef == "RefType" &&
          !f.has shr "Mut" && f.has mutRef "Mut" &&
          (← simplePath f (← node f shr 0)) == "Needs" &&
          (← simplePath f (← node f mutRef 0)) == "NeedsMut" &&
          (← simplePath f (← node f output 0)) == "Gives" do
        throw "Drop contracts outside fragment"
      unless !(w.hasDrop (T := Unit) (L := Unit) (.named name [] [] [])) do
        throw "duplicate Drop implementation"
      let b ← block f cs .unit true (← child f method "Block")
      w := {w with records := w.records.map fun (x,d) => (x,{d with drop := d.drop || x == name})}
      rest := ("$method." ++ name,{params := [("self",.mut,.record name)],dropDef := true},b)::rest
    | "FnItem" =>
      let decl ← fn f cs n
      rest := decl :: rest
      -- A parameter is a stable place. Use Core's existing two-input
      -- xor primitive, then the ordinary assignment check and write.
      for i in [n:f.elems[n]!.next] do
        let site ← match f.kind i with
          | "IfExpr" | "WhileExpr" => pure (some (← testSubject f (← node f i 0)).1)
          | "LetStmt" => do
            if f.has i "Eq" && !f.has i "ProofType" then
              pure (some (← unparen f (← (f.nodes i).back?.require "missing initializer")))
            else pure none
          | _ => pure none
        if let some cond := site then
          if f.kind cond == "BinExpr" then
            let op ← runtimeOp f cond
            let (a,b) ← operands f cond
            let ty ← match a,b with
              | .localVar x,_ | _,.localVar x => comparisonType f cs decl.2.1.params n i x
              | _,_ => throw "comparison without a typed place"
            unless (ty matches .int _ false _) || (ty == .bool && (op == .eq || op == .ne)) do
              throw "gap: comparison outside unsigned or boolean fragment"
            let sig : Header := {params := [("a0",.val,ty),("a1",.val,ty)],result := .bool,comparison := some op}
            w := {w with functions := (comparisonName cond,sig)::w.functions}
        if f.kind i == "AssignExpr" && operatorTokens f i == ["CaretEq"] then
          let x ← starRoot f (← unparen f (← node f i 0))
          let some (_,ty) := decl.2.1.params.lookup x | throw "xor outside parameter fragment"
          unless ty matches .int .. | .bool do throw "gap: nonprimitive xor assignment"
          let op : Header := {params := [("a0",.val,ty),("a1",.val,ty)],result := ty,xorPrimitive := true}
          w := {w with functions := (xorName i,op)::w.functions}
    | k => throw s!"unsupported item {k}"
  if rest.isEmpty then throw "no function bodies"
  w := {w with functions := rest.map (fun (x,h,_) => (x,h)) ++ w.functions}
  if rest.any (fun (_,h,_) => !h.writtenStars.isEmpty) then
    for item in items do
      if f.kind item == "FnItem" then checkImplicitArgs f w item
  return rest.reverse.map fun (_,h,b) =>
    ⟨w,h,b.fold resolve "body" h.bindings⟩

private def isolatedFile (kinds : Array String) (tokens : Array Bool) (j : Json) : Except String File := do
  let #[pkg] ← (← j.getObjVal? "packages").getArr? | throw "multiple packages or no package"
  let files ← (← pkg.getObjVal? "files").getArr?
  unless files.size == 1 do throw "multiple source files or no source"
  if (← files[0]!.getObjValAs? Nat "syntaxErrors") != 0 then throw "compiler syntax error"
  let p ← Reference.packageOfJson kinds tokens pkg
  let #[f] := p.files | throw "multiple source files or no source"
  if f.block.isSome then throw "split module"
  if f.elems.any (fun e => e.kind == "Error") then throw "compiler syntax error"
  return f

def isolated (kinds : Array String) (tokens : Array Bool) (j : Json) : Except String (List Input) := do
  convert (← isolatedFile kinds tokens j)

open Sample in
private def logicalProofType (f : File) (ty : Nat) : Except String SortOf := do
  let prop ← unparen f (← node f ty 0)
  if ["PathType","PathExpr"].contains (f.kind prop) &&
      (simplePath f prop).toOption == some "False" && importsItem f ["std","logical","False"] then
    return .falseProp
  unless f.kind prop == "BinExpr" && operatorTokens f prop == ["EqEqEq"] do throw "logical proof outside fragment"
  let lit : Nat → Except String Nat := fun i => do
    let v ← node f prop i
    unless f.kind v == "Lit" do throw "expected natural literal"
    literalNat (f.text (← child f v "Int"))
  return .equal (.numeral (← lit 0)) (.numeral (← lit 1))

open Sample in
private def logicalElimination (f : File) (item : Nat) : Except String LogicalAbsurd := do
  let mut paths : List (List String) := []
  for i in f.nodes 0 do
    if i == item then continue
    unless f.kind i == "UseItem" do throw "other declarations with logical elimination"
    let u := f.useParts i
    let path := u.segs.toList.map (f.text ·)
    unless u.alias.isNone && u.list.isNone && !f.has i "Vis" &&
        [["std","logical","False"],["std","ops","unreachable"]].contains path &&
        !paths.contains path do throw "unsupported logic import"
    paths := path :: paths
  unless paths.contains ["std","ops","unreachable"] && (← ident f item) != "unreachable" &&
      (f.children item).all (fun i => ["Logic","Fn","Ident","Params","Arrow","Ret","Block"].contains (f.kind i))
    do throw "unsupported logical declaration"
  let mut ctx : List (String × SortOf) := []
  for arg in f.nodes (← child f item "Params") do
    let x ← ident f arg
    unless f.kind arg == "Param" && !f.has arg "Mut" && x != "unreachable" &&
        (ctx.lookup x).isNone do throw "unsupported logical parameter"
    ctx := (x,← logicalProofType f (← child f arg "ProofType")) :: ctx
  let ret ← node f (← child f item "Ret") 0
  let expected ← if f.kind ret == "ProofType" then
      LogicalTarget.proof <$> logicalProofType f ret
    else do
      match ← simplePath f ret with
      | "Nat" => pure LogicalTarget.nat
      | "bool" => pure LogicalTarget.bool
      | _ => throw "logical result outside elimination fragment"
  let #[st] := f.nodes (← child f item "Block") | throw "expected a logical tail expression"
  unless f.kind st == "ExprStmt" && !f.has st "Semi" do throw "expected a logical expression"
  let .absurd proof ← atom f (← node f st 0) | throw "logical body outside elimination fragment"
  return ⟨ctx,expected,proof⟩

def verdictInput (kinds : Array String) (tokens : Array Bool) (j : Json) :
    Except String (Sum Sample.LogicalAbsurd (List Input)) := do
  let f ← isolatedFile kinds tokens j
  if let #[item] := (f.nodes 0).filter (fun i => f.kind i == "FnItem" && f.has i "Logic") then
    return .inl (← logicalElimination f item)
  return .inr (← convert f)

end Reference.Shared.JsonInput
