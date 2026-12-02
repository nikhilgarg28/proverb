import Std.Data.HashMap
import Reference.Cst

/-!
Type checking of runtime code, written from chapters 2 to 7 of the
specification and the accepted type/numeric decisions in RFC 0005.
It reads the parse trees and what the
compiler's name resolution made of them, as each stage's reference reads
the output of the compiler's stage before.

It says, for each function, its signature; for each body it checks, the
type of each expression and of each local; and it reports the errors of
the rules it covers. A body that uses something it does not cover yet is
not checked, and is reported as not covered.

This is tooling. It is not part of what is proved, and its functions need
not be total.
-/

namespace Reference.Types

open Reference

/-! ## Types -/

/-- A runtime type. `unknown` is a type this stage does not know: it agrees
with every type. `error` is a type that could not be found, once an error
has been reported: it agrees with every type too. -/
inductive Ty where
  | int (name : String)
  | float (bits : Nat)
  | bool
  | char
  | str
  | tuple (parts : List Ty)
  | array (elem : Ty) (len : Option Nat)
  | slice (elem : Ty)
  /-- a struct, enum or union, by the key of its declaration -/
  | adt (key : String) (args : List Ty)
  | ptr (target : Ty)
  /-- the generic parameter at this position among those in scope -/
  | param (i : Nat)
  | never
  | var (i : Nat)
  | unknown
  | error
  deriving BEq, Inhabited, Repr

def unit : Ty := .tuple []

def intNames : List String :=
  ["i8", "i16", "i32", "i64", "isize", "u8", "u16", "u32", "u64", "usize"]

def signed (n : String) : Bool := n.startsWith "i"

/-- Representation width under the selected target. Nominal source type
identity remains the integer's name (`types.primitive`, T12/T12b). -/
def width (n : String) (pointerBits : Nat := 64) : Nat :=
  match n with
  | "i8" | "u8" => 8
  | "i16" | "u16" => 16
  | "i32" | "u32" => 32
  | "isize" | "usize" => pointerBits
  | _ => 64

/-- Literal admission uses unbounded magnitudes and treats a directly
negated literal as one signed value (`types.literal.range`). Unsigned
negation is a separate operator error, even for zero. -/
def literalFits (name : String) (magnitude : Nat) (negative : Bool)
    (pointerBits : Nat := 64) : Bool :=
  if signed name then
    let limit := 2 ^ (width name pointerBits - 1)
    if negative then magnitude ≤ limit else magnitude < limit
  else !negative && magnitude < 2 ^ width name pointerBits

partial def Ty.text : Ty → String
  | .int n => n
  | .float 32 => "f32"
  | .float _ => "f64"
  | .bool => "bool"
  | .char => "char"
  | .str => "str"
  | .tuple [t] => s!"({t.text},)"
  | .tuple ts => "(" ++ ", ".intercalate (ts.map Ty.text) ++ ")"
  | .array t n => s!"[{t.text}; {match n with | some n => toString n | none => "_"}]"
  | .slice t => s!"[{t.text}]"
  | .adt k [] => k
  | .adt k as => k ++ "<" ++ ", ".intercalate (as.map Ty.text) ++ ">"
  | .ptr t => s!"Ptr<{t.text}>"
  | .param i => s!"param {i}"
  | .never => "!"
  | .var _ => "_"
  | .unknown => "unknown"
  | .error => "error"

/-- Replace each parameter by its argument. -/
partial def Ty.subst (args : Array Ty) : Ty → Ty
  | .param i => args[i]?.getD .error
  | .tuple ts => .tuple (ts.map (Ty.subst args))
  | .array t n => .array (t.subst args) n
  | .slice t => .slice (t.subst args)
  | .adt k as => .adt k (as.map (Ty.subst args))
  | .ptr t => .ptr (t.subst args)
  | t => t

/-! ## What resolution made of each name -/

/-- What a name refers to, as the compiler's resolver wrote it. -/
inductive RDef where
  | item (key : String)
  | variant (key : String) (v : Nat)
  | loc (decl : Nat) (kind : String)
  | builtin (m n : String)
  | planned (m n : String)
  | selfType
  | member
  | module
  | unresolved
  deriving BEq, Inhabited

def RDef.parse (s : String) : RDef :=
  match s.splitOn " " with
  | ["item", k] => .item k
  | ["variant", k] =>
    let parts := k.splitOn "#"
    let v := parts.getLast!.toNat!
    .variant ("#".intercalate (parts.take (parts.length - 1))) v
  | ["local", d, k] => .loc d.toNat! k
  | ["builtin", mn] => match mn.splitOn "::" with
    | [m, n] => .builtin m n
    | _ => .unresolved
  | ["planned", mn] => match mn.splitOn "::" with
    | [m, n] => .planned m n
    | _ => .unresolved
  | ["Self"] => .selfType
  | ["member"] => .member
  | "module" :: _ => .module
  | _ => .unresolved

/-! ## The world -/

inductive Mode | val | shr | mut
  deriving BEq, Inhabited

def Mode.text : Mode → String
  | .val => ""
  | .shr => "&"
  | .mut => "&mut "

structure TFile where
  pkg : String
  /-- its path in its package, as the comparison writes it -/
  path : String
  standard : Bool
  src : SFile
  names : Std.HashMap Nat RDef
  deriving Inhabited

inductive GKind | type | const | logical
  deriving BEq, Inhabited

structure Generic where
  decl : Nat
  name : String
  kind : GKind
  deriving Inhabited

/-- Source visibility, read independently of the resolver. -/
def visibility (f : SFile) (n : Nat) : Nat :=
  match f.child n "Vis" with
  | none => 0
  | some v =>
    let words := (f.children v).map f.text
    if words.contains "mod" then 1 else if words.contains "pkg" then 2 else 3

structure Field where
  vis : Nat
  name : String
  ty : Ty
  /-- A logical field: a proof, a permission or a logical value.
  TODO (`issues/lean-logical-copy-classes.md`): distinguish copyable
  propositions/proofs from non-copyable permissions when checking classes;
  logicalness alone must not decide Copy. -/
  logical : Bool
  deriving Inhabited

structure Adt where
  key : String
  name : String
  kind : String
  file : Nat
  node : Nat
  generics : Array Generic
  fields : Array Field
  variants : Array (String × List Ty)
  copy : Bool
  deriving Inhabited

structure Param where
  name : String
  decl : Nat
  mode : Mode
  ty : Ty
  mutable : Bool
  deriving Inhabited

structure FnSig where
  vis : Nat
  visFile : Nat
  name : String
  file : Nat
  node : Nat
  generics : Array Generic
  receiver : Option (Mode × Nat)
  params : Array Param
  ret : Ty
  retMode : Mode
  logic : Bool
  /-- the type of the `impl` block it is in -/
  owner : Option Ty
  deriving Inhabited

structure World where
  files : Array TFile
  pointerBits : Nat := 64
  byPath : Std.HashMap String Nat
  adts : Std.HashMap String Adt
  fns : Array FnSig
  /-- the functions of each `impl` block with no interface, by the key of
  the type's declaration: the type's own methods -/
  methods : Std.HashMap String (Array Nat)
  /-- the functions of each `impl` block of an interface, by the key of the
  type's declaration -/
  ifaceMethods : Std.HashMap String (Array Nat)
  localFns : Std.HashMap String Nat
  fnOf : Std.HashMap String Nat
  /-- the interfaces each type of the program implements, by the last name
  of each -/
  ifaces : Std.HashMap String (Array String)
  /-- Resolved standard comparison traits, separately from the general
  trait names retained for existing method-lookup coverage. -/
  comparisonIfaces : Std.HashMap String (Array String) := {}
  intMethods : Std.HashMap String (Array Nat) := {}
  intIfaceMethods : Std.HashMap String (Array Nat) := {}
  /-- constants and statics -/
  values : Std.HashMap String Ty
  /-- declarations by key, for what is neither of these -/
  kinds : Std.HashMap String String
  deriving Inhabited

/-- A declaration's file and node, from its key. -/
def World.locate (w : World) (key : String) : Option (Nat × Nat) := do
  let parts := key.splitOn "#"
  let node ← parts.getLast!.toNat?
  let fi ← w.byPath[("#".intercalate (parts.take (parts.length - 1)))]?
  return (fi, node)

/-- Comparison traits are the declarations of std::cmp, not any trait
whose local spelling happens to be Eq or PartialOrd. Resolution preserves
that identity through a `use` alias. -/
def comparisonTraitName (w : World) (d : RDef) : Option String := do
  let .item key := d | none
  let (fi, n) ← w.locate key
  let tf := w.files[fi]!
  if !tf.standard || tf.path != "cmp/cmp.prvb" || tf.src.kind n != "TraitItem" then none else do
    let token ← tf.src.child n "Ident"
    let name := tf.src.text token
    if ["PartialEq", "Eq", "PartialOrd", "Ord"].contains name then some name else none

/-- Logical value indices are not runtime type parameters. The reference's
current `Ty` representation cannot compare their identities. -/
partial def hasLogicalIndices (w : World) : Ty → Bool
  | .adt key args =>
    ((w.adts[key]?).map (fun a => a.generics.any (·.kind == .logical))).getD false ||
      args.any (hasLogicalIndices w)
  | .tuple parts => parts.any (hasLogicalIndices w)
  | .array t _ | .slice t | .ptr t => hasLogicalIndices w t
  | _ => false

/-- Only the declarations in the standard option/result modules receive
the specified aggregate implementations. Aliases already resolve to their
declaration keys; a user's same-spelled type receives no special behavior. -/
def standardComparisonAggregate (w : World) (key : String) : Bool :=
  match w.adts[key]? with
  | none => false
  | some a =>
    let f := w.files[a.file]!
    f.standard && ((f.path == "option/option.prvb" && a.name == "Option") ||
      (f.path == "result/result.prvb" && a.name == "Result"))

def keyOf (f : TFile) (node : Nat) : String := s!"{f.pkg}/{f.path}#{node}"

/-! ## Written types -/

/-- What a written type is read against: the generic parameters in scope
and the type `Self` means. -/
structure TyScope where
  file : Nat
  generics : Array Generic
  selfTy : Option Ty
  deriving Inhabited

def logicalStd : List String :=
  ["Nat", "Int", "Prop", "Seq", "Set", "Lifetime", "AllocId", "Addr", "Loc", "Bool"]

/-- The names of a path written as `PathSeg` nodes, with the generic
arguments of the last. -/
def segments (f : SFile) (n : Nat) : Array Nat × Option Nat := Id.run do
  let mut segs := #[]
  let mut args := none
  for c in f.children n do
    if f.kind c == "PathSeg" then
      for t in f.children c do
        if ["Ident", "SelfUpper", "SelfLower"].contains (f.kind t) then segs := segs.push t
        if f.kind t == "GenericArgs" then args := some t
  return (segs, args)

def dropL (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)
def dropR (s : String) (n : Nat) : String := String.ofList (s.toList.take (s.length - n))

/-- The value of an integer literal token, without `_` and a suffix. -/
def intValue (text : String) : Option Nat :=
  let t := text.replace "_" ""
  let digits (base : Nat) (s : String) : Option Nat :=
    s.foldl (fun acc c => acc.bind fun a =>
      let d := if c.isDigit then some (c.toNat - '0'.toNat)
        else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
        else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
        else none
      d.bind fun d => if d < base then some (a * base + d) else none) (some 0)
  let strip (s : String) : String :=
    -- the suffix, if any: the first letter that is not a digit of the base
    match intNames.find? (fun n => s.endsWith n) with
    | some n => dropR s n.length
    | none => s
  if t.startsWith "0x" then digits 16 (strip (dropL t 2))
  else if t.startsWith "0b" then digits 2 (strip (dropL t 2))
  else if t.startsWith "0o" then digits 8 (strip (dropL t 2))
  else digits 10 (strip t)

/-- The suffix of a number, if it has one. -/
def suffix (text : String) : Option String :=
  let t := text.replace "_" ""
  if t.startsWith "0x" then intNames.find? (fun n => t.endsWith n)
  else (intNames ++ ["f32", "f64"]).find? (fun n => t.endsWith n)

/-- The generic parameters a declaration writes. -/
def genericsIn (f : SFile) (n : Nat) : Array Generic := Id.run do
  let some g := f.child n "Generics" | return #[]
  let mut out := #[]
  for p in f.nodes g do
    let some tok := f.child p "Ident" | continue
    let kind := if f.kind p == "ConstParam" then GKind.const
      else
        let bounds := (f.child p "Bounds").map (fun b => (f.nodes b).toList) |>.getD []
        let logical := bounds.any fun b =>
          (f.nodes b).any fun t =>
            f.kind t == "PathType" &&
            match (segments f t).1.back? with
            | some last => logicalStd.contains (f.text last)
            | none => false
        if logical then .logical else .type
    out := out.push { decl := tok, name := f.text tok, kind }
  return out

def isType (k : String) : Bool :=
  ["PathType", "RefType", "ProofType", "ArrayType", "SliceType", "TupleType", "FnType",
   "ClosureType", "ArrowType", "QualifiedType"].contains k

/-- A written type. `busy` are the type aliases being expanded: an alias
met again inside its own expansion is an error (`P0218`). -/
partial def readTy (w : World) (sc : TyScope) (n : Nat) (busy : List String := []) : Ty :=
  let tf := w.files[sc.file]!
  let f := tf.src
  match f.kind n with
  | "PathType" => pathTy w sc n busy
  | "TupleType" => .tuple ((f.nodes n).toList.map (readTy w sc · busy))
  | "ArrayType" =>
    let parts := f.nodes n
    let elem := readTy w sc parts[0]! busy
    let len := parts[1]? >>= fun e =>
      if f.kind e == "Lit" then (f.children e)[0]? >>= fun t => intValue (f.text t) else none
    .array elem len
  | "SliceType" => .slice (readTy w sc (f.nodes n)[0]! busy)
  -- a mode is not part of a type (`values.modes.syntax`)
  | "RefType" => .error
  | _ => .unknown
where
  pathTy (w : World) (sc : TyScope) (n : Nat) (busy : List String) : Ty :=
    let tf := w.files[sc.file]!
    let f := tf.src
    let (segs, gargs) := segments f n
    match segs.back? with
    | none => .error
    | some last =>
      -- a type argument; a constant one is not a type this stage follows
      let arg (a : Nat) : Ty :=
        if isType (f.kind a) then
          match f.kind a, (segments f a).1.back? with
          | "PathType", some t => match tf.names[t]? with
            | some (.loc d "generic") =>
              if (sc.generics.find? (·.decl == d)).map (·.kind) == some .const then .unknown
              else readTy w sc a busy
            | _ => readTy w sc a busy
          | _, _ => readTy w sc a busy
        else .unknown
      let args : List Ty := match gargs with
        | some g => (f.nodes g).toList.map arg
        | none => []
      -- as many arguments as the declaration has parameters
      let fit (k : Nat) : List Ty := (args.take k) ++ List.replicate (k - args.length) .unknown
      match tf.names[last]?.getD .unresolved with
      | .builtin "prim" name =>
        if intNames.contains name then .int name
        else match name with
          | "bool" => .bool | "char" => .char | "str" => .str
          | "f32" => .float 32 | "f64" => .float 64
          | _ => .unknown
      | .builtin "mem" "Ptr" => .ptr ((fit 1).head!)
      | .builtin _ _ => .unknown
      | .planned _ _ => .unknown
      | .selfType => sc.selfTy.getD .error
      | .loc d "generic" =>
        match sc.generics.findIdx? (·.decl == d) with
        | some i => if sc.generics[i]!.kind == .const then .unknown else .param i
        | none => .unknown
      | .item key =>
        match w.adts[key]? with
        | some a => .adt key (fit a.generics.size)
        | none => match w.kinds[key]? with
          | some "TypeItem" =>
            if busy.contains key then .error
            else match w.locate key with
              | none => .error
              | some (fi, node) =>
                let af := w.files[fi]!.src
                let gens := genericsIn af node
                match (af.nodes node).find? (fun c => isType (af.kind c)) with
                | none => .unknown
                | some body =>
                  let inner := readTy w { file := fi, generics := gens, selfTy := none } body
                    (key :: busy)
                  inner.subst (fit gens.size).toArray
          | _ => .error
      | .unresolved => .error
      | _ => .unknown

/-- The names in a written type that are not types (`P0209`): their
tokens. -/
partial def notTypes (w : World) (fi : Nat) (n : Nat) : Array Nat := Id.run do
  let tf := w.files[fi]!
  let f := tf.src
  let mut out := #[]
  if f.kind n == "PathType" then
    if let some last := (segments f n).1.back? then
      match tf.names[last]? with
      | some (.item key) =>
        if !w.adts.contains key && w.kinds[key]? != some "TypeItem" &&
           w.kinds[key]? != some "TraitItem" && w.kinds[key]? != some "PermItem" &&
           w.kinds[key]? != some "PropItem" then out := out.push last
      | some (.variant _ _) => out := out.push last
      | _ => pure ()
  for c in f.nodes n do
    if f.kind c == "GenericArgs" || isType (f.kind c) || f.kind c == "PathSeg" then
      out := out ++ notTypes w fi c
  return out

/-- The errors of a written type: a name that is not a type (`P0209`), and
a type given the wrong number of arguments (`P0201`). -/
partial def typeErrors (w : World) (fi : Nat) (n : Nat) : Array (String × Nat) := Id.run do
  let tf := w.files[fi]!
  let f := tf.src
  let mut out := (notTypes w fi n).map ("P0209", ·)
  let rec walk (n : Nat) : Array (String × Nat) := Id.run do
    let mut acc := #[]
    if f.kind n == "PathType" then
      let (segs, gargs) := segments f n
      if let some last := segs.back? then
        if let some (.item key) := tf.names[last]? then
          if let some a := w.adts[key]? then
            let given := match gargs with
              | some g => (f.nodes g).size
              | none => 0
            if given != a.generics.size then acc := acc.push ("P0201", n)
    for c in f.nodes n do
      if f.kind c == "GenericArgs" || isType (f.kind c) || f.kind c == "PathSeg" then
        acc := acc ++ walk c
    return acc
  out := out ++ walk n
  return out

/-- Class markers and logical bounds follow resolved declaration identity. -/
def hasClass (w : World) (fi n : Nat) (name : String) : Bool :=
  let tf := w.files[fi]!
  let f := tf.src
  ((f.child n "Bounds").map fun bs => (f.nodes bs).any fun b =>
    !(f.has b "Bang") && !(f.has b "Question") &&
    (f.nodes b).any fun p => ((segments f p).1.back?.bind (fun t => tf.names[t]?)) == some (.builtin "class" name)).getD false

def logicalBound (w : World) (d : RDef) (fuel : Nat) : Bool :=
  match fuel, d with
  | _, .builtin _ name | _, .planned _ name => logicalStd.contains name
  | _, .loc _ "generic" => true
  | fuel + 1, .item key =>
    match w.locate key with
    | none => false
    | some (fi, n) =>
      if hasClass w fi n "Logical" then true else
      let tf := w.files[fi]!
      if tf.src.kind n != "TypeItem" then false else
      match tf.src.child n "PathType" with
      | none => false
      | some p => match (segments tf.src p).1.back?.bind (fun t => tf.names[t]?) with
        | none => false
        | some target => logicalBound w target fuel
  | _, _ => false

def genericsOf (w : World) (fi : Nat) (n : Nat) : Array Generic :=
  let tf := w.files[fi]!
  let f := tf.src
  let old := genericsIn f n
  match f.child n "Generics" with
  | none => old
  | some g => old.map fun generic =>
    let parameter := (f.nodes g).find? (fun p => f.child p "Ident" == some generic.decl)
    let logical := parameter.any fun p => ((f.child p "Bounds").map fun bs =>
      (f.nodes bs).any fun b => (f.nodes b).any fun p =>
        ((segments f p).1.back?.bind (fun t => tf.names[t]?)).any
          (fun d => logicalBound w d (w.kinds.size + 1))).getD false
    { generic with kind := if generic.kind == .const then .const else if logical then .logical else .type }

/-- A parameter's mode and type. -/
def modeTy (w : World) (sc : TyScope) (n : Nat) : Mode × Ty :=
  let f := w.files[sc.file]!.src
  if f.kind n == "RefType" then
    let m := if f.has n "Mut" then Mode.mut else .shr
    (m, readTy w sc (f.nodes n)[0]!)
  else (.val, readTy w sc n)

/-! ## Signatures -/

def adtKinds : List String := ["StructItem", "EnumItem", "UnionItem"]

/-- Whether a declaration's class list says `Copy`. -/
def declaresCopy (w : World) (fi n : Nat) : Bool := hasClass w fi n "Copy"

/-- Whether a field's type is logical: a proof, a permission, a logical
type of `std`, or a type of the program declared `Logical`. -/
partial def logicalTy (w : World) (fi : Nat) (n : Nat) : Bool :=
  let tf := w.files[fi]!
  let f := tf.src
  match f.kind n with
  | "ProofType" => true
  | "PathType" =>
    match (segments f n).1.back? with
    | some last => match tf.names[last]?.getD .unresolved with
      | .builtin "logical" _ => true
      | .builtin "class" _ => true
      | .item key => w.kinds[key]? == some "PermItem" || w.kinds[key]? == some "PropItem"
      | _ => logicalStd.contains (f.text last)
    | none => false
  | _ => false

def collectAdt (w : World) (fi : Nat) (n : Nat) : Adt := Id.run do
  let tf := w.files[fi]!
  let f := tf.src
  let gens := genericsOf w fi n
  let selfTy := Ty.adt (keyOf tf n) ((List.range gens.size).map Ty.param)
  let sc : TyScope := { file := fi, generics := gens, selfTy := some selfTy }
  let mut fields := #[]
  if let some l := f.child n "FieldList" then
    for fl in f.nodes l do
      if f.kind fl != "Field" then continue
      let some tok := f.child fl "Ident" | continue
      let some t := (f.nodes fl).find? (fun c => isType (f.kind c)) | continue
      fields := fields.push { vis := visibility f fl, name := f.text tok, ty := readTy w sc t, logical := logicalTy w fi t }
  let mut variants := #[]
  if let some l := f.child n "VariantList" then
    for v in f.nodes l do
      let some tok := f.child v "Ident" | continue
      let payload := match f.child v "TupleType" with
        | some tt => (f.nodes tt).toList.map (readTy w sc)
        | none => []
      variants := variants.push (f.text tok, payload)
  let name := (f.child n "Ident").map f.text |>.getD ""
  return { key := keyOf tf n, name, kind := f.kind n, file := fi, node := n, generics := gens,
           fields, variants, copy := declaresCopy w fi n }

def collectFn (w : World) (fi : Nat) (n : Nat) (outer : Array Generic) (owner : Option Ty) : FnSig :=
  Id.run do
  let f := w.files[fi]!.src
  let gens := outer ++ genericsOf w fi n
  let sc : TyScope := { file := fi, generics := gens, selfTy := owner }
  let mut receiver := none
  let mut params := #[]
  if let some ps := f.child n "Params" then
    for p in f.nodes ps do
      if f.kind p == "SelfParam" then
        let tok := (f.child p "SelfLower").getD p
        let m := if f.has p "Amp" then (if f.has p "Mut" then Mode.mut else .shr) else .val
        receiver := some (m, tok)
      else
        let some tok := f.child p "Ident" | continue
        let some t := (f.nodes p).find? (fun c => isType (f.kind c)) | continue
        let (m, ty) := modeTy w sc t
        params := params.push { name := f.text tok, decl := tok, mode := m, ty, mutable := f.has p "Mut" }
  let (retMode, ret) := match f.child n "Ret" with
    | none => (Mode.val, unit)
    | some r => match f.child r "NamedRet" with
      | some nr =>
        let parts := (f.nodes nr).filterMap fun p =>
          (f.nodes p).find? (fun c => isType (f.kind c))
        match parts.toList with
        | [t] => modeTy w sc t
        | ts => (.val, .tuple (ts.map fun t => (modeTy w sc t).2))
      | none => match (f.nodes r)[0]? with
        | some t => modeTy w sc t
        | none => (.val, unit)
  let name := (f.child n "Ident").map f.text |>.getD ""
  return { vis := visibility f n, visFile := fi, name, file := fi, node := n, generics := gens, receiver, params, ret, retMode,
           logic := f.has n "Logic", owner }

def itemKinds : List String :=
  ["FnItem", "StructItem", "EnumItem", "UnionItem", "TraitItem", "TypeItem",
   "ConstItem", "StaticItem", "PropItem", "PermItem", "ImplItem"]

/-- Named functions inside lexical blocks, independently collected before bodies. -/
partial def nestedFunctions (f : SFile) (n : Nat) (inside : Bool := false) : Array Nat := Id.run do
  let mut out := #[]
  for child in f.nodes n do
    if inside && f.kind child == "FnItem" then out := out.push child
    out := out ++ nestedFunctions f child (inside || f.kind child == "Block")
  return out

def build (files : Array TFile) (pointerBits : Nat := 64) : World := Id.run do
  let mut w : World := { files, pointerBits, byPath := {}, adts := {}, fns := #[], methods := {}, ifaceMethods := {}, localFns := {}, fnOf := {},
                         ifaces := {}, values := {}, kinds := {} }
  for fi in [0:files.size] do
    w := { w with byPath := w.byPath.insert s!"{files[fi]!.pkg}/{files[fi]!.path}" fi }
  -- the kinds of declarations first, for reading types
  for fi in [0:files.size] do
    let tf := files[fi]!
    for n in tf.src.nodes 0 do
      if itemKinds.contains (tf.src.kind n) then
        w := { w with kinds := w.kinds.insert (keyOf tf n) (tf.src.kind n) }
  -- the structs, enums and unions, with placeholders so that types refer
  -- to one another
  for fi in [0:files.size] do
    let tf := files[fi]!
    for n in tf.src.nodes 0 do
      if adtKinds.contains (tf.src.kind n) then
        let a : Adt := { (default : Adt) with key := keyOf tf n, generics := genericsIn tf.src n }
        w := { w with adts := w.adts.insert (keyOf tf n) a }
  for fi in [0:files.size] do
    let tf := files[fi]!
    for n in tf.src.nodes 0 do
      if adtKinds.contains (tf.src.kind n) then
        w := { w with adts := w.adts.insert (keyOf tf n) (collectAdt w fi n) }
  -- functions, and the methods of `impl` blocks
  for fi in [0:files.size] do
    let tf := files[fi]!
    let f := tf.src
    for n in f.nodes 0 do
      match f.kind n with
      | "FnItem" =>
        w := { w with fnOf := w.fnOf.insert (keyOf tf n) w.fns.size,
                      fns := w.fns.push (collectFn w fi n #[] none) }
      | "ImplItem" =>
        let gens := genericsOf w fi n
        let tys := (f.nodes n).filter (fun c => isType (f.kind c))
        let iface := tys.size > 1
        let selfNode := if iface then tys[1]? else tys[0]?
        let sc : TyScope := { file := fi, generics := gens, selfTy := none }
        let selfTy := (selfNode.map (readTy w sc)).getD .error
        if iface then
          if let (.adt k _, some i) := (selfTy, tys[0]?) then
            if let some last := (segments f i).1.back? then
              w := { w with ifaces := w.ifaces.insert k ((w.ifaces[k]?.getD #[]).push (f.text last)) }
              if let some d := tf.names[last]? then
                if let some name := comparisonTraitName w d then
                  w := { w with comparisonIfaces := w.comparisonIfaces.insert k ((w.comparisonIfaces[k]?.getD #[]).push name) }
        let some l := f.child n "ItemList" | continue
        for m in f.nodes l do
          if f.kind m != "FnItem" then continue
          let id := w.fns.size
          let mut sig := collectFn w fi m gens (some selfTy)
          if iface then
            if let some ip := tys[0]? then
              if let some tok := (segments f ip).1.back? then
                if let some (.item k) := tf.names[tok]? then
                  if let some (ifi, inode) := w.locate k then
                    sig := { sig with vis := visibility w.files[ifi]!.src inode, visFile := ifi }
          w := { w with fns := w.fns.push sig }
          if let .adt k _ := selfTy then
            if iface then
              w := { w with ifaceMethods := w.ifaceMethods.insert k ((w.ifaceMethods[k]?.getD #[]).push id) }
            else
              w := { w with methods := w.methods.insert k ((w.methods[k]?.getD #[]).push id) }
          if let .int name := selfTy then
            if iface then
              w := { w with intIfaceMethods := w.intIfaceMethods.insert name ((w.intIfaceMethods[name]?.getD #[]).push id) }
            else
              w := { w with intMethods := w.intMethods.insert name ((w.intMethods[name]?.getD #[]).push id) }
      | "ForeignBlock" =>
        let some l := f.child n "ItemList" | continue
        for m in f.nodes l do
          if f.kind m == "FnItem" then
            w := { w with fnOf := w.fnOf.insert (keyOf tf m) w.fns.size,
                          fns := w.fns.push (collectFn w fi m #[] none) }
      | "ConstItem" | "StaticItem" =>
        let sc : TyScope := { file := fi, generics := #[], selfTy := none }
        if let some t := (f.nodes n).find? (fun c => isType (f.kind c)) then
          w := { w with values := w.values.insert (keyOf tf n) (readTy w sc t) }
      | _ => pure ()
  for fi in [0:files.size] do
    let tf := files[fi]!
    for n in nestedFunctions tf.src 0 do
      if let some tok := tf.src.child n "Ident" then
        w := { w with localFns := w.localFns.insert (keyOf tf tok) w.fns.size,
                      fns := w.fns.push (collectFn w fi n #[] none) }
  return w

end Reference.Types

namespace Reference.Types

/-! ## The answer -/

structure FileResult where
  pkg : String
  path : String
  uses : Array (Nat × String)
  errors : Array (String × Nat)
  /-- Bodies not checked: from and to in the tree, the lines, and why.
  The final flag includes the declaration root when its signature,
  rather than only its body, is outside the reference's representation. -/
  skipped : Array (Nat × Nat × Nat × Nat × String × Bool)
  deriving Inhabited

def FnSig.text (s : FnSig) : String :=
  let recv := match s.receiver with
    | some (m, _) => [m.text ++ "self"]
    | none => []
  let ps := recv ++ (s.params.toList.map fun p => p.mode.text ++ p.ty.text)
  s!"fn{if s.logic then " logic" else ""} {s.name}<{s.generics.size}>({", ".intercalate ps}) -> {s.retMode.text}{s.ret.text}"

end Reference.Types
