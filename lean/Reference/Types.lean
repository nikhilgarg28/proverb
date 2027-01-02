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
  /-- `len` is a const argument -/
  | array (elem : Ty) (len : Ty)
  | slice (elem : Ty)
  /-- a struct, enum or union, by the key of its declaration -/
  | adt (key : String) (args : List Ty)
  /-- Receiver and trait arguments are part of an abstract projection's identity.
  The list starts with the receiver. Logical member arguments are separate,
  not represented as ordinary types by this frontend slice. -/
  | assoc (traitKey member : String) (arguments : List Ty)
  | ptr (target : Ty)
  /-- `Static<T>`, a handle to a `T` in the compiled program (`types.static`) -/
  | static (target : Ty)
  /-- `Snap<T>`, a snapshot of a `T` value (`logic.capture`), logical and
  apart from its model -/
  | snap (of : Ty)
  /-- the generic parameter at this position among those in scope -/
  | param (i : Nat)
  | indexConst (key : String)
  /-- A const argument (`types.arg.const`), which stands where a declaration
  has a const parameter and as an array's length: a number here, or a
  parameter, which is a `param`. It is never a type of a value. -/
  | number (n : Nat)
  | never
  | var (i : Nat)
  | unknown
  | error
  /-- the logical naturals, integers and propositions (`types.logical`) -/
  | nat
  | logicInt
  | prop
  /-- `@P`; the proposition is outside the type's identity, so every proof
  type agrees with every other here -/
  | proof
  /-- `A -> B`, a logical function -/
  | arrow (a b : Ty)
  /-- `Any<|S: B, ..| -> Body>` (`gen.any.type`): its binders, each a
  `hidden` or a `hiddenValue`, in order, and its body, in which a binder is
  a `bound`. Bounds are sorted, so two equal trait value types are one
  type. -/
  | any (binders : List Ty) (body : Ty)
  /-- A type binder of a trait value type: its bound's traits (`trait`),
  sorted by declaration, then its associated-type equalities (`equal`), and
  its classes (`hiddenLinear`, `hiddenCopy`, `hiddenLogical`). -/
  | hidden (entries : List Ty) (flags : Nat)
  /-- A logical binder of a trait value type, with its type. -/
  | hiddenValue (t : Ty)
  /-- A trait of a binder's bound, with its arguments after the receiver,
  which is the binder. Only in a `hidden`'s list. -/
  | trait (key : String) (args : List Ty)
  /-- `<S as Tr>::N = U` in a binder's bound. Only in a `hidden`'s list. -/
  | equal (a b : Ty)
  /-- A binder of a trait value type in its body or bounds: how many trait
  value types out from the innermost one around it, and its position
  there. -/
  | bound (depth i : Nat)
  /-- `fn(P1, .., Pn) -> R` (`fn.pointer`), or `extern fn(..) -> R` when
  `ext` (`fn.pointer.extern`): its parameters, each a type or a `lent` one,
  then the entries of its `needs` and of its `gives`, each an `entry`, and
  its result. -/
  | fnPtr (params : List Ty) (ret : Ty) (ext : Bool)
  /-- A parameter of a function pointer type passed by `&`, or by `&mut`
  when `mut_`. Only in a `fnPtr`'s parameter list. -/
  | lent (t : Ty) (mut_ : Bool)
  /-- `Some<|S: B, ..| -> Body>` as written (`gen.some.type`), binders and
  body as for `any`: only where its position replaces its binders, a
  `let`'s or a result's type, before it does. -/
  | someType (binders : List Ty) (body : Ty)
  /-- Binder `k` of the `Some` types of function `key`'s result, counted
  through them in order, at arguments for the function's generic
  parameters: a type that satisfies only the binder's bound
  (`gen.some.result`, `gen.some.opaque`). -/
  | opaqueTy (key : String) (k : Nat) (args : List Ty)
  /-- An entry of a function pointer type's `gives`, or of its `needs`: a
  type or a `lent` one. Only in a `fnPtr`'s list, after the parameters. -/
  | entry (t : Ty) (gives : Bool)
  deriving BEq, Inhabited, Repr

/-- A const argument's number. -/
def Ty.count : Ty → Option Nat
  | .number n => some n
  | _ => none

/-- A type binder's bound includes `?Discard`. -/
def hiddenLinear : Nat := 1
/-- A type binder's bound includes `Copy`. -/
def hiddenCopy : Nat := 2
/-- A type binder's bound includes `Logical`. -/
def hiddenLogical : Nat := 4
/-- A type binder's bound includes `?Send`. -/
def hiddenLocal : Nat := 8

def unit : Ty := .tuple []

def intNames : List String :=
  ["i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize"]

def signed (n : String) : Bool := n.startsWith "i"

/-- Representation width under the selected target. Nominal source type
identity remains the integer's name (`types.primitive`, T12/T12b). -/
def width (n : String) (pointerBits : Nat := 64) : Nat :=
  match n with
  | "i8" | "u8" => 8
  | "i16" | "u16" => 16
  | "i32" | "u32" => 32
  | "i128" | "u128" => 128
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
  | .array t n => s!"[{t.text}; {n.text}]"
  | .slice t => s!"[{t.text}]"
  | .adt k [] => k
  | .adt k as => k ++ "<" ++ ", ".intercalate (as.map Ty.text) ++ ">"
  | .assoc k m as => "assoc " ++ k ++ "::" ++ m ++ "<" ++ ", ".intercalate (as.map Ty.text) ++ ">"
  | .ptr t => s!"Ptr<{t.text}>"
  | .static t => s!"Static<{t.text}>"
  | .snap t => s!"Snap<{t.text}>"
  | .param i => s!"param {i}"
  | .never => "!"
  | .var _ | .indexConst _ => "_"
  | .number n => toString n
  | .unknown => "unknown"
  | .error => "error"
  | .nat => "Nat"
  | .logicInt => "Int"
  | .prop => "Prop"
  | .proof => "proof"
  | .arrow a b => s!"({a.text} -> {b.text})"
  | .any bs body => "Any<|" ++ ", ".intercalate (bs.map Ty.text) ++ "| -> " ++ body.text ++ ">"
  | .hidden es flags =>
    let named := [(hiddenLinear, "linear"), (hiddenCopy, "copy"), (hiddenLogical, "logical"), (hiddenLocal, "local")]
    let parts := es.map Ty.text ++ (named.filter (fun (bit, _) => flags &&& bit != 0)).map (·.2)
    "hidden(" ++ " + ".intercalate parts ++ ")"
  | .hiddenValue t => "value " ++ t.text
  | .trait k [] => "trait " ++ k
  | .trait k as => "trait " ++ k ++ "<" ++ ", ".intercalate (as.map Ty.text) ++ ">"
  | .equal a b => a.text ++ " = " ++ b.text
  | .bound d i => s!"bound {d}.{i}"
  | .fnPtr ps r ext =>
    (if ext then "extern " else "") ++ "fn(" ++ ", ".intercalate (ps.map Ty.text) ++ ") -> " ++ r.text
  | .lent t m => (if m then "&mut " else "&") ++ t.text
  | .someType bs body => "Some<|" ++ ", ".intercalate (bs.map Ty.text) ++ "| -> " ++ body.text ++ ">"
  | .opaqueTy key k [] => s!"opaque {key}.{k}"
  | .opaqueTy key k as => s!"opaque {key}.{k}<" ++ ", ".intercalate (as.map Ty.text) ++ ">"
  | .entry t g => (if g then "gives " else "needs ") ++ t.text

/-- Replace each parameter by its argument. A binder is not a parameter:
only the parameters around a trait value type are replaced. -/
partial def Ty.subst (args : Array Ty) : Ty → Ty
  | .param i => args[i]?.getD .error
  | .tuple ts => .tuple (ts.map (Ty.subst args))
  | .array t n => .array (t.subst args) (n.subst args)
  | .slice t => .slice (t.subst args)
  | .adt k as => .adt k (as.map (Ty.subst args))
  | .assoc k m as => .assoc k m (as.map (Ty.subst args))
  | .ptr t => .ptr (t.subst args)
  | .static t => .static (t.subst args)
  | .snap t => .snap (t.subst args)
  | .arrow a b => .arrow (a.subst args) (b.subst args)
  | .any bs body => .any (bs.map (Ty.subst args)) (body.subst args)
  | .hidden es flags => .hidden (es.map (Ty.subst args)) flags
  | .hiddenValue t => .hiddenValue (t.subst args)
  | .trait k as => .trait k (as.map (Ty.subst args))
  | .equal a b => .equal (a.subst args) (b.subst args)
  | .fnPtr ps r ext => .fnPtr (ps.map (Ty.subst args)) (r.subst args) ext
  | .lent t m => .lent (t.subst args) m
  | .someType bs body => .someType (bs.map (Ty.subst args)) (body.subst args)
  | .opaqueTy key k as => .opaqueTy key k (as.map (Ty.subst args))
  | .entry t g => .entry (t.subst args) g
  | t => t

/-- `t` with each binder `depth` or more trait value types out moved `by`
further out. -/
partial def Ty.shift (by_ : Nat) (cutoff : Nat := 0) : Ty → Ty
  | .bound d i => if d ≥ cutoff then .bound (d + by_) i else .bound d i
  | .tuple ts => .tuple (ts.map (Ty.shift by_ cutoff))
  | .array t n => .array (t.shift by_ cutoff) n
  | .slice t => .slice (t.shift by_ cutoff)
  | .adt k as => .adt k (as.map (Ty.shift by_ cutoff))
  | .assoc k m as => .assoc k m (as.map (Ty.shift by_ cutoff))
  | .ptr t => .ptr (t.shift by_ cutoff)
  | .static t => .static (t.shift by_ cutoff)
  | .snap t => .snap (t.shift by_ cutoff)
  | .arrow a b => .arrow (a.shift by_ cutoff) (b.shift by_ cutoff)
  | .any bs body => .any (bs.map (Ty.shift by_ (cutoff + 1))) (body.shift by_ (cutoff + 1))
  | .hidden es flags => .hidden (es.map (Ty.shift by_ cutoff)) flags
  | .hiddenValue t => .hiddenValue (t.shift by_ cutoff)
  | .trait k as => .trait k (as.map (Ty.shift by_ cutoff))
  | .equal a b => .equal (a.shift by_ cutoff) (b.shift by_ cutoff)
  | .fnPtr ps r ext => .fnPtr (ps.map (Ty.shift by_ cutoff)) (r.shift by_ cutoff) ext
  | .lent t m => .lent (t.shift by_ cutoff) m
  | .someType bs body => .someType (bs.map (Ty.shift by_ (cutoff + 1))) (body.shift by_ (cutoff + 1))
  | .opaqueTy key k as => .opaqueTy key k (as.map (Ty.shift by_ cutoff))
  | .entry t g => .entry (t.shift by_ cutoff) g
  | t => t

/-- `t`, a part of a trait value type, with that type's binders, `depth`
trait value types out, replaced by the witnesses. -/
partial def Ty.instantiate (witnesses : Array Ty) (depth : Nat := 0) : Ty → Ty
  | .bound d i =>
    if d == depth then ((witnesses[i]?).map (Ty.shift depth 0 ·)).getD .error
    else if d > depth then .bound (d - 1) i else .bound d i
  | .tuple ts => .tuple (ts.map (Ty.instantiate witnesses depth))
  | .array t n => .array (t.instantiate witnesses depth) n
  | .slice t => .slice (t.instantiate witnesses depth)
  | .adt k as => .adt k (as.map (Ty.instantiate witnesses depth))
  | .assoc k m as => .assoc k m (as.map (Ty.instantiate witnesses depth))
  | .ptr t => .ptr (t.instantiate witnesses depth)
  | .static t => .static (t.instantiate witnesses depth)
  | .snap t => .snap (t.instantiate witnesses depth)
  | .arrow a b => .arrow (a.instantiate witnesses depth) (b.instantiate witnesses depth)
  | .any bs body => .any (bs.map (Ty.instantiate witnesses (depth + 1))) (body.instantiate witnesses (depth + 1))
  | .hidden es flags => .hidden (es.map (Ty.instantiate witnesses depth)) flags
  | .hiddenValue t => .hiddenValue (t.instantiate witnesses depth)
  | .trait k as => .trait k (as.map (Ty.instantiate witnesses depth))
  | .equal a b => .equal (a.instantiate witnesses depth) (b.instantiate witnesses depth)
  | .fnPtr ps r ext => .fnPtr (ps.map (Ty.instantiate witnesses depth)) (r.instantiate witnesses depth) ext
  | .lent t m => .lent (t.instantiate witnesses depth) m
  | .someType bs body => .someType (bs.map (Ty.instantiate witnesses (depth + 1))) (body.instantiate witnesses (depth + 1))
  | .opaqueTy key k as => .opaqueTy key k (as.map (Ty.instantiate witnesses depth))
  | .entry t g => .entry (t.instantiate witnesses depth) g
  | t => t

/-- Where binder `i`, `depth` trait value types out, occurs in `t`: outside
any projection, inside one, and whether `t` has a part this stage does not
know, which may hold it. -/
partial def Ty.occurrences (depth i : Nat) (inside : Bool := false) : Ty → Bool × Bool × Bool
  | .bound d j => if d == depth && j == i then (if inside then (false, true, false) else (true, false, false)) else (false, false, false)
  | .tuple ts | .adt _ ts | .trait _ ts | .hidden ts _ | .opaqueTy _ _ ts => all ts depth inside
  | .assoc _ _ ts => all ts depth true
  | .array t _ | .slice t | .hiddenValue t | .ptr t | .static t | .snap t | .lent t _ | .entry t _ => t.occurrences depth i inside
  | .arrow a b | .equal a b => all [a, b] depth inside
  | .fnPtr ps r _ => all (ps ++ [r]) depth inside
  | .any bs body | .someType bs body => all (bs ++ [body]) (depth + 1) inside
  | .unknown | .error => (false, false, true)
  | _ => (false, false, false)
where
  all (ts : List Ty) (depth : Nat) (inside : Bool) : Bool × Bool × Bool :=
    ts.foldl (fun (a, b, c) t =>
      let (x, y, z) := t.occurrences depth i inside
      (a || x, b || y, c || z)) (false, false, false)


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
  unresolved : Bool := false
  deriving Inhabited

/-- `other` is a const parameter of another type than `usize`, whose
arguments this reference does not follow. -/
inductive GKind | type | const | other | logical
  deriving BEq, Inhabited

structure Generic where
  decl : Nat
  name : String
  kind : GKind
  boundNodes : Array Nat := #[]
  /-- the default written after `=`, a node of the declaring file
  (`gen.param.default`) -/
  default : Option Nat := none
  /-- a function's parameter that a `needs` or `gives` entry mentions -/
  inContract : Bool := false
  /-- a trait's `Self` whose trait has `Logical` among its supertraits -/
  logical : Bool := false
  /-- bounded `Closed` (`gen.any.closed`) -/
  closed : Bool := false
  /-- a hidden type taken apart (`gen.any.destructure`): its bound's
  classes, which it has no bound nodes to write -/
  copyClass : Bool := false
  maybeLinear : Bool := false
  /-- marked `?Send` without a bound node that says it: a hidden type taken
  apart, and a trait's `Self` (`types.class.send`) -/
  maybeLocal : Bool := false
  deriving Inhabited

/-- Source visibility, read independently of the resolver. -/
def visibility (f : SFile) (n : Nat) : Nat :=
  match f.child n "Vis" with
  | none => 0
  | some v =>
    let words := (f.children v).map f.text
    if words.contains "mod" then 1
    else if words.contains "pkg" || words.contains "crate" then 2 else 3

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

/-- A field for contracts: a logical one, or a logical function, which no
field of a C struct has as its type (`foreign.object.fields`). -/
def Field.describes (fl : Field) : Bool :=
  fl.logical || match fl.ty with | .arrow .. => true | _ => false

structure Adt where
  key : String
  name : String
  kind : String
  file : Nat
  node : Nat
  generics : Array Generic
  indices : Array (Nat × Ty) := #[]
  fields : Array Field
  variants : Array (String × List Ty)
  copy : Bool
  /-- declared `struct Name(T, ..);`, with fields `0`, `1`, ..
  (`types.struct.tuple`) -/
  tuple : Bool := false
  /-- declared in an `import` with no fields or with a field for contracts:
  an object that only foreign code makes (`foreign.object.foreign`) -/
  foreignObject : Bool := false
  /-- a foreign object with no `trusted` claim, which stays on its thread
  (`foreign.thread.object`) -/
  tied : Bool := false
  /-- declared in an `import` -/
  imported : Bool := false
  deriving Inhabited

structure Param where
  name : String
  decl : Nat
  mode : Mode
  ty : Ty
  mutable : Bool
  deriving Inhabited

structure TraitApplication where
  key : String
  receiver : Ty
  arguments : Array Ty := #[]
  deriving BEq, Inhabited

structure TraitInstance where
  generics : Array Generic
  application : TraitApplication
  file : Nat := 0
  node : Nat := 0
  /-- The consumed derive bound in the subject file, distinct from
  the implementation template in the producer file. -/
  deriveSite : Option (Nat × Nat) := none
  deriving Inhabited

/-- A bound's binding `Tr<N = U>`: the projection `<X as Tr<..>>::N` is
`value` wherever the bound is assumed; `file` and `node` are the binding. -/
structure Equality where
  projection : Ty
  value : Ty
  file : Nat
  node : Nat
  deriving BEq, Inhabited

/-- A binder of the `Some` types of a function's result: its opaque type
(`gen.some.result`, `gen.some.opaque`). -/
structure OpaqueSig where
  name : String
  /-- the binder's token -/
  decl : Option Nat
  /-- its bound, each with its opaque type at the function's own
  parameters as the receiver -/
  bounds : Array TraitApplication
  /-- what the bound fixes, `S: Iterator<Item = u32>` -/
  equalities : Array Equality
  copy : Bool
  maybeLinear : Bool
  maybeLocal : Bool
  logical : Bool
  deriving Inhabited

structure FnSig where
  vis : Nat
  visFile : Nat
  name : String
  file : Nat
  node : Nat
  generics : Array Generic
  receiver : Option (Mode × Nat)
  writtenReceiver : Option Ty := none
  params : Array Param
  ret : Ty
  retMode : Mode
  /-- the mode of each component of a result that is a tuple of places
  (`fn.accessor.one`); empty for any other result -/
  retPlaces : List Mode := []
  logic : Bool
  /-- `open logic fn` (`logic.fn.open`): proof search sees its body -/
  isOpen : Bool := false
  /-- the type of the `impl` block it is in -/
  owner : Option Ty
  traitOwner : Option String := none
  /-- it is in an implementation of a trait, also of one that the program
  does not have; `implementedTrait` names the trait it does have -/
  implementsTrait : Bool := false
  implementedTrait : Option String := none
  /-- A macro promises to emit this implementation. It is not evidence
  available while checking the producer or its generated methods. -/
  outputTrait : Option TraitApplication := none
  unusedIndices : Nat := 0
  traitContext : Option TraitApplication := none
  bounds : Array TraitApplication := #[]
  /-- what the bounds' bindings fix, `T: Tr<N = U>` -/
  equalities : Array Equality := #[]
  /-- the binders of the `Some` types in the result, each an opaque type
  (`gen.some.result`) -/
  opaques : Array OpaqueSig := #[]
  /-- how many of `generics`, at their end, the binders of the parameters'
  `Some` types make (`gen.some.param`) -/
  someParams : Nat := 0
  /-- the `Some` types written in the result, in order: their binders are
  `opaques`, numbered through them -/
  somes : Array Ty := #[]
  deriving Inhabited

/-- A constant declared in an implementation of a type (`const.assoc`). -/
structure InherentConst where
  /-- the type's name, resolved -/
  base : RDef
  name : String
  /-- the type the implementation is for -/
  head : Ty
  ty : Ty
  generics : Array Generic
  file : Nat
  node : Nat
  vis : Nat
  /-- how many functions were collected by the end of its implementation -/
  after : Nat
  /-- one of a logical type is a logic fn with no parameters
  (`const.logical`) -/
  logicFn : Option Nat := none
  deriving Inhabited

/-- An implementation of a type without a trait, where it is written. -/
structure ImplBlock where
  /-- the type's name, resolved -/
  base : RDef
  file : Nat
  node : Nat
  /-- the type as it is written -/
  type : Nat
  deriving Inhabited

/-- How many of a function's generic parameters are written, those of an
enclosing implementation included: the binders of its parameters' `Some`
types come after them (`gen.some.param`). -/
def FnSig.writtenGenerics (s : FnSig) : Nat := s.generics.size - s.someParams

structure World where
  files : Array TFile
  pointerBits : Nat := 64
  implBlocks : Array ImplBlock := #[]
  /-- some import declares an object of foreign code -/
  foreignObjects : Bool := false
  byPath : Std.HashMap String Nat
  adts : Std.HashMap String Adt
  fns : Array FnSig
  /-- Implementation struct to its open declaration (RFC 0051). -/
  structSpecs : Std.HashMap (Nat × Nat) (Nat × Nat) := {}
  traitMembers : Std.HashMap String (Array Nat) := {}
  instances : Array TraitInstance := #[]
  /-- All raw implementation heads in file order, including heads whose
  receiver or requirements the generic query model cannot represent. -/
  implSites : Std.HashMap String (Array (Nat × Nat)) := {}
  /-- some implementation's bound fixes an associated type,
  `impl<I: Tr<N = U>> ..`, which each use of it must meet -/
  implEqualities : Bool := false
  associatedBounds : Std.HashMap (String × String) (Array TraitApplication) := {}
  /-- Components rejected by the implementation form checks. None until
  those checks run. A raw declaration index cannot authorize normalization. -/
  invalidAssociated : Option (List String) := none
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
  ifaceReceivers : Std.HashMap String (Array (Ty × Option (Array String))) := {}
  ifaces : Std.HashMap String (Array String)
  /-- Resolved standard comparison traits, separately from the general
  trait names retained for existing method-lookup coverage. -/
  comparisonIfaces : Std.HashMap String (Array (String × TraitInstance)) := {}
  ptrMethods : Array Nat := #[]
  ptrIfaceMethods : Array Nat := #[]
  /-- the functions of `Static`, and those of its implementations of traits
  that the program does not have -/
  staticMethods : Array Nat := #[]
  staticIfaceMethods : Array Nat := #[]
  /-- Implementation blocks whose heads are declared in a paired spec. -/
  completions : Std.HashMap (Nat × Nat) Unit := {}
  /-- Functions a spec declares in an `impl` block, by file and node, that
  the paired implementation gives a body: the two are one function. -/
  completedBodies : Std.HashMap (Nat × Nat) Unit := {}
  sequenceMethods : Std.HashMap (Bool × String) (Array Nat) := {}
  /-- Inherent functions on fixed scalar carriers, including the logical
  integer types. Their receiver has no type parameters. -/
  scalarMethods : Std.HashMap String (Array Nat) := {}
  intMethods : Std.HashMap String (Array Nat) := {}
  /-- the language items `std` marks with `#[attr(Lang { item: ".." })]`
  (`mod.std.lang`), by item name -/
  lang : Std.HashMap String String := {}
  intIfaceMethods : Std.HashMap String (Array Nat) := {}
  /-- constants and statics -/
  values : Std.HashMap String Ty
  /-- the constants of implementations of types, in order -/
  inherentConsts : Array InherentConst := #[]
  /-- declarations by key, for what is neither of these -/
  kinds : Std.HashMap String String
  deriving Inhabited

/-- Whether a function has a body, written with it or, for one a spec
declares, in the paired implementation. -/
def World.hasBody (w : World) (s : FnSig) : Bool :=
  (w.files[s.file]!.src.child s.node "Block").isSome || w.completedBodies.contains (s.file, s.node)

/-- A declaration's file and node, from its key. -/
def World.locate (w : World) (key : String) : Option (Nat × Nat) := do
  let parts := key.splitOn "#"
  let node ← parts.getLast!.toNat?
  let fi ← w.byPath[("#".intercalate (parts.take (parts.length - 1)))]?
  return (fi, node)

/-- Ordinary source visibility is attached to the declaration, not an
implementation or an inherited member. File indices are identities in this
world; module/package identity comes from their source metadata. -/
def visibleFrom (w : World) (vis declFile useFile : Nat) : Bool :=
  let source := w.files[declFile]!
  let here := w.files[useFile]!
  -- The spec and its implementation are one organized module. Its
  -- private members are visible from that module and its descendants.
  vis == 3 || declFile == useFile ||
    (source.pkg == here.pkg && (vis == 2 || ((vis == 1 ||
      (source.src.block.isSome && here.src.block.isSome)) && source.src.dirs == here.src.dirs)))

/-- Compare resolved identities, including imports under an alias. -/
def comparisonTraitName (w : World) (d : RDef) : Option String := do
  let .item key := d | none
  let (fi, n) ← w.locate key
  if w.files[fi]!.src.kind n != "TraitItem" then none else
    ["cmp.partial_eq", "cmp.eq", "cmp.partial_ord", "cmp.ord"].find?
      (fun item => w.lang.get? item == some key)

/-- The operator trait of `std::ops` and its member that an operator calls
on a type that is not built in (`ops.trait`, `ops.trait.assign`): `op` is a
binary or compound assignment operator, or, with `pre`, a prefix one. -/
def operatorMember (op : String) (pre : Bool) : Option (String × String) :=
  if pre then
    match op with
    | "-" => some ("Neg", "neg")
    | "!" => some ("Not", "not")
    | _ => none
  else
    match op with
    | "+" => some ("Add", "add") | "-" => some ("Sub", "sub")
    | "*" => some ("Mul", "mul") | "/" => some ("Div", "div")
    | "%" => some ("Rem", "rem") | "&" => some ("BitAnd", "bitand")
    | "|" => some ("BitOr", "bitor") | "^" => some ("BitXor", "bitxor")
    | "<<" => some ("Shl", "shl") | ">>" => some ("Shr", "shr")
    | "+=" => some ("AddAssign", "add_assign") | "-=" => some ("SubAssign", "sub_assign")
    | "*=" => some ("MulAssign", "mul_assign") | "/=" => some ("DivAssign", "div_assign")
    | "%=" => some ("RemAssign", "rem_assign") | "&=" => some ("BitAndAssign", "bitand_assign")
    | "|=" => some ("BitOrAssign", "bitor_assign") | "^=" => some ("BitXorAssign", "bitxor_assign")
    | "<<=" => some ("ShlAssign", "shl_assign") | ">>=" => some ("ShrAssign", "shr_assign")
    | _ => none

/-- Whether `key` is the trait `name` of `std::ops`. -/
def isOpsTrait (w : World) (key : String) (name : String) : Bool := Id.run do
  let some (fi, n) := w.locate key | return false
  let tf := w.files[fi]!
  if !tf.standard || tf.path != "ops/ops.prvb" || tf.src.kind n != "TraitItem" then return false
  let some token := tf.src.child n "Ident" | return false
  return tf.src.text token == name

/-- Whether every type meets the trait `key`, asking nothing of an
implementation: Model (types.logical.model). -/
def metByEvery (w : World) (key : String) : Bool :=
  w.lang.get? "model" == some key

/-- Whether `key` is `foundation`'s `Typed` (`logic.typeid`), which a
type meets by its structure. -/
def isTyped (w : World) (key : String) : Bool := w.lang.get? "typed" == some key

/-- A blanket would replace evidence supplied by the compiler. -/
def structuralTrait (w : World) (key : String) : Bool :=
  ["typed", "model", "drop", "scope", "scope_mut", "fungible"].any (fun n => w.lang.get? n == some key)

/-- `Typed` by a type's structure (`logic.typeid`): none when `t` has no
key, else the type parameters and associated types it is made of, which
must have keys of their own. A type with a logical index, a function
pointer or a trait value has none. -/
partial def typedParts (w : World) : Ty → Option (List Ty)
  | .int _ | .float _ | .bool | .char | .str | .never | .unknown | .error => some []
  | t@(.param _) | t@(.assoc ..) => some [t]
  | .tuple ts => ts.foldlM (fun acc u => (acc ++ ·) <$> typedParts w u) []
  | .number _ => some []
  | .array e (.number _) | .slice e | .ptr e | .static e => typedParts w e
  | .adt k ts => do
    let a ← w.adts[k]?
    guard (a.indices.isEmpty && ts.length == a.generics.size)
    ts.foldlM (fun acc u => (acc ++ ·) <$> typedParts w u) []
  | _ => none

/-- Whether a name is the library's `Model`, the derive that generates a
type (`gen.derive.args`). -/
def isModelTrait (w : World) (d : RDef) : Bool := Id.run do
  let .item key := d | return false
  return w.lang.get? "model" == some key

/-- Whether an associated type takes indices of its own, `type Inside<k: Key>`.
They are part of the type (`gen.assoc`), and `Ty.assoc` does not hold them. -/
def associatedHasIndices (w : World) (traitKey member : String) : Bool := (do
  let (file, node) ← w.locate traitKey
  let f := (← w.files[file]?).src
  let members ← f.child node "ItemList"
  let declared ← (f.nodes members).find? fun m =>
    f.kind m == "TypeItem" && (f.child m "Ident").map f.text == some member
  f.child declared "Generics").isSome

/-- A body can represent a value index by its logical binder's position.
A literal, scoped value or absent argument still needs a term identity. -/
partial def unrepresentedIndices (w : World) (scope : Array Generic) : Ty → Bool
  -- the lifetime capability's one argument is its key (`perm Alive(k)`)
  | .adt "Alive" [_] => true
  | .adt key args =>
    ((w.adts[key]?).map (fun a =>
      let f := w.files[a.file]!.src
      (a.generics.zipIdx.any fun (g, i) =>
        g.kind == .logical && !(args[i]?.any fun
          | .param j => scope[j]?.any (·.kind != .type)
          | _ => false)) ||
        (f.child a.node "Params").any fun params => (f.nodes params).any (fun p => f.kind p == "Param"))).getD false ||
      args.any (unrepresentedIndices w scope)
  | .tuple parts | .hidden parts _ | .trait _ parts => parts.any (unrepresentedIndices w scope)
  | .any parts body => parts.any (unrepresentedIndices w scope) || unrepresentedIndices w scope body
  | .array t _ | .slice t | .ptr t | .static t | .snap t | .hiddenValue t | .lent t _ | .entry t _ => unrepresentedIndices w scope t
  | .assoc key member args => associatedHasIndices w key member || args.any (unrepresentedIndices w scope)
  | .equal a b => unrepresentedIndices w scope a || unrepresentedIndices w scope b
  | .fnPtr ps r _ => ps.any (unrepresentedIndices w scope) || unrepresentedIndices w scope r
  | _ => false

/-- At a declaration boundary no local index environment has been supplied. -/
def hasLogicalIndices (w : World) := unrepresentedIndices w #[]

def keyOf (f : TFile) (node : Nat) : String := s!"{f.pkg}/{f.path}#{node}"

/-! ## Written types -/

/-- What a `Some` type written where a type is read stands for
(`gen.some.position`). -/
inductive SomeAt where
  /-- it may not be written here -/
  | no
  /-- the signature of a trait's method or of an implementation of one -/
  | traitMethod
  /-- a parameter's type: each binder is a type parameter of the
  function, among the generics by its token (`gen.some.param`) -/
  | param
  /-- a result's type or a `let`'s: a `someType`, whose binders the
  position replaces (`gen.some.result`, `gen.some.let`) -/
  | value
  deriving BEq, Inhabited

/-- What a written type is read against: the generic parameters in scope
and the type `Self` means. -/
structure TyScope where
  file : Nat
  generics : Array Generic
  selfTy : Option Ty
  traitContext : Option TraitApplication := none
  /-- the binders of the trait value types around, innermost first: each
  binder's declaring token and, once read, its `hidden` or `hiddenValue` -/
  binders : List (Array (Nat × Option Ty)) := []
  /-- what a `Some` written here stands for -/
  someAt : SomeAt := .no
  deriving Inhabited

/-- The binder a token declares among those around: how many trait value
types out, its position, and its `hidden` once read. -/
def TyScope.binder (sc : TyScope) (decl : Nat) : Option (Nat × Nat × Option Ty) :=
  go sc.binders 0
where
  go : List (Array (Nat × Option Ty)) → Nat → Option (Nat × Nat × Option Ty)
    | [], _ => none
    | names :: rest, depth =>
      match names.findIdx? (·.1 == decl) with
      | some i => some (depth, i, names[i]!.2)
      | none => go rest (depth + 1)

/-- The order of declarations, as the compiler numbers them: by file, then
by position. -/
def World.order (w : World) (key : String) : Nat × Nat :=
  (w.locate key).getD (w.files.size, 0)

/-- Lexicographic order of pairs. -/
def pairLt (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- A stable insertion sort. -/
def stableSort {α : Type} (lt : α → α → Bool) (xs : List α) : List α :=
  xs.foldl (fun acc x =>
    let (before, after) := acc.span (fun y => !lt x y)
    before ++ x :: after) []

/-- The built-in logical types: the types of `std::logical` (`mod.std.builtin`).
A declared logical type says so with `#[derive(Logical)]`. -/
def logicalBuiltins : List String := ["Nat", "Int", "Set", "Prop", "Snap", "Held"]

/-- Whether a name of `std` with no source is a logical type. -/
def logicalStdDef : RDef → Bool
  | .builtin "logical" name => logicalBuiltins.contains name
  | _ => false

def logicalStd : List String := logicalBuiltins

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

/-- Whether an entry of a derive list may have a name: `!` stands before
`Discard` alone. Without it the entry names a class that a type declares or a
trait. The compiler works out `Send` and `Closed` from the parts of a type,
which is `Discard` without saying so (`types.class.derive`). -/
def derivable (w : World) (bang : Bool) : RDef → Bool
  | .unresolved => true
  | .builtin "marker" name =>
    if bang then name == "Discard"
    else ["Copy", "Logical", "Phantom", "Literal", "Ambient"].contains name
  | .planned module name =>
    !bang && [("iter", "Iterate"), ("iter", "IterateMut"), ("hash", "Hash"),
      ("fmt", "Debug"), ("logical", "ModelOf")].contains (module, name)
  | .item key => !bang && (w.kinds[key]? == some "TraitItem" || w.kinds[key]? == some "MacroItem")
  | _ => false

/-- The entries of a derive list, and of the lists in their arguments, whose
names say nothing there. -/
partial def deriveNameErrors (w : World) (fi list : Nat) : Array Nat :=
  let tf := w.files[fi]!
  let f := tf.src
  ((f.nodes list).filter (f.kind · == "Bound")).flatMap fun b =>
    let named : Option RDef := do
      let name ← (segments f (← f.child b "PathType")).1.back?
      tf.names[name]?
    let known := match f.child b "PathType" with
      | none => false
      | some _ => derivable w (f.has b "Bang") (named.getD .unresolved)
    if !known then #[b] else
      (((f.child b "DeriveArgs").map f.nodes).getD #[]).flatMap (deriveNameErrors w fi)

/-- Whether the entry `b` of a `derive` stands for implementations written
beside the declaration, or for the model that every type has. Either asks
nothing of the classes of the type itself (`gen.derive.impl`). A derived
`Drop` drops the parts, so the type is `Discard` as its parts say
(`values.drop.derive`). -/
def representedDerive (w : World) (fi b : Nat) : Bool := Id.run do
  let tf := w.files[fi]!
  let f := tf.src
  let names (b : Nat) : Array Nat := ((f.child b "PathType").map fun p => (segments f p).1).getD #[]
  let some name := (names b).back? | return false
  let some (.item key) := tf.names[name]? | return false
  let isAny (items : List String) := items.any (w.lang.get? · == some key)
  let some args := f.child b "DeriveArgs" |
    return isAny (["model", "drop", "fungible", "cmp.partial_eq", "cmp.eq", "bytes.into", "bytes.try", "bytes.from"] ++ modelRelations) ||
      w.instances.any fun i => i.deriveSite == some (fi,b) && i.application.key == key
  -- `Model(derive(R, ..))`, each `R` one of the relations by its own name
  let relations := modelRelations.filterMap fun item => do
    let (file, decl) ← w.locate (← w.lang.get? item)
    let source := w.files[file]!.src
    return source.text (← source.child decl "Ident")
  return isAny ["model"] && (f.nodes args).all fun a =>
    let nested := (f.nodes a).filter (f.kind · == "Bound")
    (f.child a "Ident").any (f.text · == "derive") && !nested.isEmpty &&
      nested.all fun r => match (names r).toList with
        | [name] => relations.contains (f.text name)
        | _ => false

/-- Whether the declaration `n` derives the relation `key`, for itself or for
its model with `Model(derive(R, ..))`. -/
def derivesRelation (w : World) (fi n : Nat) (key : String) : Bool :=
  let tf := w.files[fi]!
  let f := tf.src
  let last (b : Nat) : Option Nat := (f.child b "PathType").bind fun p => (segments f p).1.back?
  let names (b : Nat) : Bool := (last b).any fun tok => tf.names[tok]? == some (.item key)
  let nested (b : Nat) : Bool := Id.run do
    let some args := f.child b "DeriveArgs" | return false
    let some (file, decl) := w.locate key | return false
    let source := w.files[file]!.src
    let relation := (source.child decl "Ident").map source.text
    return (f.nodes args).any fun a => (f.nodes a).any fun r =>
      f.kind r == "Bound" && (last r).any fun tok => some (f.text tok) == relation
  (((f.child n "Bounds").map f.nodes).getD #[]).any fun b => names b || nested b

/-- Whether the type declared at `n` derives `Drop` (`values.drop.derive`). -/
def derivesDrop (w : World) (fi n : Nat) : Bool :=
  let (fi, n) := w.structSpecs.getD (fi, n) (fi, n)
  (w.lang.get? "drop").any (derivesRelation w fi n)

/-- The arguments written in a `GenericArgs` node, without its bindings
`N = U`. -/
def argNodes (f : SFile) (args : Option Nat) : Array Nat :=
  ((args.map f.nodes).getD #[]).filter (f.kind · != "TypeBinding")

/-- The binders' tokens of a `Some` or `Any` type written at `n`. -/
def someBinderTokens (f : SFile) (n : Nat) : Array Nat :=
  let forms := (argNodes f (segments f n).2).filter (f.kind · == "ClosureType")
  forms.flatMap fun form => ((f.nodes form).filter (f.kind · == "Param")).filterMap (f.child · "Ident")

/-- Whether `n` writes the prelude's trait value type `name`, `Any` or
`Some`. -/
def writesTraitValue (tf : TFile) (n : Nat) (name : String) : Bool :=
  tf.src.kind n == "PathType" &&
    (((segments tf.src n).1.back?).bind (tf.names[·]?)) == some (.builtin "any" name)

/-- The `Some` types written in the type at `n`, in order, but not inside
a function pointer type or a trait value type, where none may be
(`gen.some.position`). -/
partial def writtenSomes (tf : TFile) (n : Nat) : Array Nat := Id.run do
  let f := tf.src
  let mut out := #[]
  let mut i := n
  while i < f.elems[n]!.next do
    if writesTraitValue tf i "Some" then
      out := out.push i
      i := f.elems[i]!.next
    else if f.kind i == "FnType" || writesTraitValue tf i "Any" then
      i := f.elems[i]!.next
    else i := i + 1
  return out

/-- The binders' tokens of the `Some` types written in the type at `n`. -/
def writtenSomeBinders (tf : TFile) (n : Nat) : Array Nat :=
  (writtenSomes tf n).flatMap (someBinderTokens tf.src)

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
    let boundNodes := ((f.child p "Bounds").map (fun b => f.nodes b)).getD #[]
    let default := ((f.children p).toList.dropWhile (fun c => f.kind c != "Eq")).find? (fun c => !f.isToken c)
    out := out.push { decl := tok, name := f.text tok, kind, boundNodes, default }
  return out

/-- The one expression in parentheses or a block. -/
partial def soleExpr (f : SFile) (n : Nat) : Nat :=
  if ["Block", "ExprStmt", "ParenExpr"].contains (f.kind n) && !f.has n "Semi" then
    match (f.nodes n).toList with
    | [e] => soleExpr f e
    | _ => n
  else n

def isType (k : String) : Bool :=
  ["PathType", "MacroType", "NeverType", "RefType", "ProofType", "ArrayType", "SliceType", "TupleType", "FnType",
   "ClosureType", "ArrowType", "QualifiedType"].contains k

def proofAnnotation (f : SFile) (n : Nat) : Option Nat := do
  let t ← (f.nodes n).find? (fun c => isType (f.kind c))
  let inner := f.unparenthesized t
  if f.kind inner == "ProofType" then some inner else none

/-- The parts of a function's result that are themselves proofs, where
`final!` may stand (`fn.contract.final`). -/
def resultProofs (f : SFile) (decl : Nat) : Array Nat :=
  match f.child decl "Ret" with
  | none => #[]
  | some ret =>
    match proofAnnotation f ret with
    | some proof => #[proof]
    | none =>
      match f.child ret "NamedRet" with
      | some named => (f.nodes named).filterMap (proofAnnotation f)
      | none =>
        match f.child ret "TupleType" with
        | some tuple => ((f.nodes (f.unparenthesized tuple)).map f.unparenthesized).filter
            (f.kind · == "ProofType")
        | none => #[]

/-- Whether `?Send` is among these bounds (`types.class.send`). -/
def markedSend (tf : TFile) (nodes : Array Nat) : Bool :=
  let f := tf.src
  nodes.any fun b => f.has b "Question" &&
    ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).any fun tok =>
      match tf.names[tok]? with
      | some (.builtin _ "Send") | some (.planned _ "Send") => true
      | _ => false

/-- Whether a trait marks its `Self`, as in `trait T: ?Send`. -/
def traitLocal (w : World) (key : String) : Bool :=
  (w.locate key).any fun (fi, n) =>
    let tf := w.files[fi]!
    markedSend tf (((tf.src.child n "Bounds").map tf.src.nodes).getD #[])

/-- Class markers and logical bounds follow resolved declaration identity. -/
def hasClass (w : World) (fi n : Nat) (name : String) : Bool :=
  let (fi,n) := w.structSpecs.getD (fi,n) (fi,n)
  let tf := w.files[fi]!
  let f := tf.src
  (name == "Logical" && f.isPermRecord n) ||
  ((f.child n "Bounds").map fun bs => (f.nodes bs).any fun b =>
    !(f.has b "Bang") && !(f.has b "Question") &&
    (f.nodes b).any fun p => ((segments f p).1.back?.bind (fun t => tf.names[t]?)) == some (.builtin "marker" name)).getD false

/-- Whether trait `key` has `Logical` among its supertraits, directly or
through another trait. -/
partial def traitLogical (w : World) (key : String) (seen : List String := []) : Bool :=
  if seen.contains key || w.kinds[key]? != some "TraitItem" then false else
  match w.locate key with
  | none => false
  | some (fi, decl) =>
    let tf := w.files[fi]!
    let f := tf.src
    ((f.child decl "Bounds").map fun bs => (f.nodes bs).any fun b =>
      f.kind b == "Bound" && !(f.has b "Bang") &&
      ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).any fun tok =>
        match (tf.names[tok]? : Option RDef) with
        | some (RDef.item k) => traitLogical w k (key :: seen)
        | some (RDef.builtin _ "Logical") | some (RDef.planned _ "Logical") => true
        | _ => false).getD false

/-- Whether a type parameter, declared in file `fi`, is `Logical`, by a
bound or through a trait's supertraits: its snapshot is itself
(`types.logical.snapshot`). -/
def genericLogical (w : World) (fi : Nat) (g : Generic) : Bool :=
  let tf := w.files[fi]!
  g.logical || g.boundNodes.any fun b =>
    ((tf.src.child b "PathType").bind (fun p => (segments tf.src p).1.back?)).any fun tok =>
      match (tf.names[tok]? : Option RDef) with
      | some (RDef.builtin _ "Logical") | some (RDef.planned _ "Logical") => true
      | some (RDef.item k) => traitLogical w k
      | _ => false

/-- What `Snap<t>` is when it is not a type of its own
(`types.logical.snapshot`): a logical type, `bool` and a snapshot are their
own snapshots, a share's is the unit value (`types.logical.snapshot.perm`),
and so is a model. `none`: an opaque snapshot type, or one not known yet. -/
def snapReduce (w : World) (fi : Nat) (gens : Array Generic) (t : Ty) : Option Ty :=
  match t with
  | .nat | .logicInt | .prop | .proof | .arrow .. | .snap _ | .bool | .unknown | .error => some t
  | .adt "Share" [_] => some (.tuple [])
  | .adt k _ => match w.adts[k]? with
    | some a => if hasClass w a.file a.node "Logical" then some t else none
    | none => none
  | .param i => if (gens[i]?).any (genericLogical w fi) then some t else none
  -- a model, `ModelOf<T>`, is logical (`types.logical.model`)
  | .assoc k _ _ => if w.lang.get? "model" == some k then some t else none
  | _ => none

/-- What logical code sees of a value of a type: a handle is the value that it
leads to (`types.static`). -/
def Ty.led : Ty → Ty
  | .static t => t.led
  | t => t

/-- `Snap<t>`, reduced where it is not a type of its own. -/
def snapOf (w : World) (fi : Nat) (gens : Array Generic) (t : Ty) : Ty :=
  let t := t.led
  (snapReduce w fi gens t).getD (.snap t)

def logicalBound (w : World) (d : RDef) (fuel : Nat) : Bool :=
  match fuel, d with
  | _, d@(.builtin _ _) | _, d@(.planned _ _) => logicalStdDef d
  | _, .loc _ "generic" => true
  | fuel + 1, .item key =>
    match w.locate key with
    | none => false
    | some (fi, n) =>
      let tf := w.files[fi]!
      if tf.src.kind n == "TraitItem" then false else
      if hasClass w fi n "Logical" then true else
      if tf.src.kind n != "TypeItem" then false else
      match tf.src.child n "PathType" with
      | none => false
      | some p => match (segments tf.src p).1.back?.bind (fun t => tf.names[t]?) with
        | none => false
        | some target => logicalBound w target fuel
  | _, _ => false

/-- Whether `name` is an associated type that the trait enclosing node `n`
declares `Logical` (`type Key: Logical;`), so `Self::Key` names a logical
type there. -/
def logicalMember (w : World) (fi : Nat) (n : Nat) (name : String) : Bool :=
  let f := w.files[fi]!.src
  (Array.range n).any fun t =>
    f.kind t == "TraitItem" && n < f.elems[t]!.next &&
    ((f.child t "ItemList").map fun l => (f.nodes l).any fun c =>
      f.kind c == "TypeItem" && (f.child c "Ident").map f.text == some name &&
        hasClass w fi c "Logical").getD false

def genericsOf (w : World) (fi : Nat) (n : Nat) : Array Generic :=
  let tf := w.files[fi]!
  let f := tf.src
  let old := genericsIn f n
  match f.child n "Generics" with
  | none => old
  | some g => old.map fun generic =>
    let parameter := (f.nodes g).find? (fun p => f.child p "Ident" == some generic.decl)
    -- a parameter of a logical type. `Self`, an associated type (`k: Self::Key`,
    -- `k: S::Key`), a qualified one or a tuple type (`k: ()`) is never a
    -- trait, so its parameter is a value of it
    let logical := parameter.any fun p => ((f.child p "Bounds").map fun bs =>
      (f.nodes bs).any fun b => f.isTypeBound b || (f.nodes b).any fun p =>
        ((segments f p).1.back?.bind (fun t => tf.names[t]?)).any fun d =>
          match d with
          | .member | .selfType => true
          | d => logicalBound w d (w.kinds.size + 1)).getD false
    -- bounded `Closed`: each argument names nothing of its context
    -- (`gen.any.closed`)
    let closed := parameter.any fun p => ((f.child p "Bounds").map fun bs =>
      (f.nodes bs).any fun b => (f.nodes b).any fun p =>
        ((segments f p).1.back?.bind (fun t => tf.names[t]?)) == some (.builtin "marker" "Closed")).getD false
    let isUsize := (parameter.bind (f.child · "PathType")).any fun t =>
      match (segments f t).1.back?.bind (tf.names[·]?) with
      | some (.builtin "prim" "usize") => true
      | _ => false
    -- the classes that the declaration's `where` clause asks of it
    let asked := (((f.child n "WhereClause").map f.nodes).getD #[]).flatMap fun pred =>
      let subject := (f.child pred "PathType").bind fun p =>
        let names := (segments f p).1
        if names.size == 1 then names.back?.bind (tf.names[·]?) else none
      match subject with
      | some (.loc d "generic") => if d != generic.decl then #[] else
        (((f.child pred "Bounds").map f.nodes).getD #[]).filter fun b =>
          match ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).bind (tf.names[·]?) with
          | some (.builtin _ c) | some (.planned _ c) => ["Copy", "Discard", "Send"].contains c
          | _ => false
      | _ => #[]
    { generic with kind := if generic.kind == .const then (if isUsize then .const else .other)
                           else if logical then .logical else .type,
                   boundNodes := generic.boundNodes ++ asked
                   closed }

/-- Whether a field's type is logical: a proof, a permission, a logical
type of `std`, or a type of the program declared `Logical`. -/
partial def logicalTy (w : World) (fi : Nat) (n : Nat) : Bool :=
  let tf := w.files[fi]!
  let f := tf.src
  let n := f.unparenthesized n
  match f.kind n with
  | "ProofType" => true
  | "PathType" =>
    match (segments f n).1.back? with
    | some last => match tf.names[last]?.getD .unresolved with
      | .builtin "logical" _ => true
      | .builtin "marker" _ => true
      -- a model, `ModelOf<T>`, is a logical value (`types.logical.model`)
      | .planned "logical" "ModelOf" => true
      | .item key => w.kinds[key]? == some "PermItem" || w.kinds[key]? == some "PropItem" ||
        (w.locate key).any (fun (file,decl) =>
          ["StructItem", "EnumItem"].contains (w.files[file]!.src.kind decl) &&
          hasClass w file decl "Logical")
      | d => logicalStdDef d
    | none => false
  | _ => false

/-! ## The values of constant expressions

`const.expr` says which expressions are constant ones, and `const.eval` what
each computes. A value is worked out from what is written alone, since the
lengths in a type are read before any body is checked. The types here are
therefore only those that a value is read by. -/

/-- The value of a constant expression. -/
inductive ConstValue
  | int (v : Int)
  | char (c : Nat)
  | bool (b : Bool)
  /-- a text, by how many bytes it has -/
  | text (bytes : Nat)
  | tuple (parts : List ConstValue)
  | struct (fields : List (String × ConstValue))
  | variant (v : Nat) (payload : List ConstValue)
  | array (parts : List ConstValue)
  /-- `[e; n]`, its length if it is known -/
  | repeated (value : ConstValue) (count : Option Nat)
  /-- a handle, with the length of the array that one to a slice leads to -/
  | handle (value : ConstValue) (count : Option Nat)
  deriving Inhabited

/-- Why an expression has no value here. -/
inductive NoValue
  /-- it is no constant expression -/
  | notConstant
  /-- an operation in it has no result, which is this error -/
  | stops (code : String)
  /-- what a constant that it names is declared with has none, which is
  reported there -/
  | declared
  /-- a `static mut`, which has no handle -/
  | noHandle
  /-- the sizes of these types need each other in a circle -/
  | sizes (types : List (Nat × Nat))
  /-- this reference does not work it out -/
  | unsupported

abbrev Eval := Except NoValue

/-- The implementation that a declaration or a body is in, by the name of the
type it is for. -/
inductive Owner
  /-- with the type as it is written -/
  | block (base : RDef) (file type : Nat)
  | body (base : RDef) (self : Ty)
  deriving Inhabited

def Owner.base : Owner → RDef
  | .block base .. | .body base _ => base

/-- The type expected of an expression, or that one has. -/
inductive Want
  | unknown
  | int (name : String)
  /-- one written in a declaration, with what the parameters there and
  `Self` stand for, and the implementation it is, if it is one -/
  | written (file node : Nat) (params : List (Nat × Want)) (self : Option Want)
      (owner : Option Owner := none)
  /-- a struct, enum or union at these arguments -/
  | data (key : String) (args : List Want)
  /-- one of the body that a handle is formed in -/
  | type (t : Ty)
  deriving Inhabited

inductive Length
  | known (n : Nat)
  | written (file node : Nat) (params : List (Nat × Want)) (owner : Option Owner)
  | open

/-- A type by its outermost part, as far as values are read by it. -/
inductive Shape
  | int (name : String)
  | slice (elem : Want)
  | array (elem : Want) (len : Length)
  | tuple (parts : List Want)
  | data (key : String) (args : List Want)
  | static (target : Want)
  | pointer
  /-- a pointer to a function -/
  | function
  /-- a logical type, a proof or `!`, whose values take no bytes -/
  | empty
  /-- another type of the language -/
  | named (name : String)
  | other

/-- What a handle is formed from (`types.static.form`). -/
inductive Formed
  /-- the expression is a handle itself, or its branches form it -/
  | own
  | static (key : String)
  | value (node : Nat)

/-- How a type is laid out (`mach.value`). `pointer` says that a value is one
pointer and nothing else: an enum of it or nothing stores no tag. -/
structure Layout where
  size : Nat := 0
  align : Nat := 1
  pointer : Bool := false
  deriving Inhabited

namespace Layout

/-- The first multiple of `align` from `n` on. -/
def upTo (n align : Nat) : Nat := (n + align - 1) / align * align

/-- A number of so many bits, aligned to its size. -/
def scalar (bits : Nat) : Layout := { size := bits / 8, align := bits / 8 }

/-- A struct or a tuple of these fields. -/
def product (fields : List Layout) : Layout :=
  let all := fields.foldl (init := ({} : Layout)) fun all l =>
    { size := upTo all.size l.align + l.size
      align := max all.align l.align
      pointer := if l.size == 0 then all.pointer else all.size == 0 && l.pointer }
  { all with size := upTo all.size all.align }

/-- A union of these variants. -/
def over (variants : List Layout) : Layout :=
  let size := (variants.map (·.size)).foldl max 0
  let align := (variants.map (·.align)).foldl max 1
  { size := upTo size align, align }

/-- An enum of these variants: a pointer alone where the other variant is
nothing, and otherwise the variants after a tag of 32 bits. -/
def tagged (variants : List Layout) : Layout :=
  match variants with
  | [a, b] =>
    if a.pointer && b.size == 0 then { a with pointer := false }
    else if b.pointer && a.size == 0 then { b with pointer := false }
    else behindTag
  | _ => behindTag
where
  behindTag : Layout :=
    let all := over variants
    let size := (variants.map (·.size)).foldl max 0
    if size == 0 then scalar 32 else
      let align := max all.align 4
      { size := upTo (upTo 4 all.align + size) align, align }

end Layout

/-- Where a constant expression stands. -/
structure ConstCx where
  w : World
  file : Nat
  /-- the implementation that the expression belongs to -/
  owner : Option Owner := none
  /-- the constants being worked out, and the types whose sizes are, by file
  and declaration, the last first, with whether it is a type: one that needs
  itself has no value (`const.eval.order`) -/
  active : List ((Nat × Nat) × Bool) := []
  /-- how many were when the last array length was begun: the types after
  them are held inline, one by the other -/
  inline : Nat := 0
  /-- how deep the parts of a type may still nest -/
  depth : Nat := 64

/-- How many type aliases one type may stand for, one after another. -/
def aliasLimit : Nat := 64

/-- The declared or primitive type that a name is of, also by an alias without
parameters of one that is written without arguments. -/
partial def typeHead (w : World) (d : RDef) (fuel : Nat := aliasLimit) : Option RDef := do
  match d with
  | .builtin "prim" _ => return d
  | .item key =>
    let kind := w.kinds.getD key ""
    if ["StructItem", "EnumItem", "UnionItem"].contains kind then return d
    guard (kind == "TypeItem" && fuel > 0)
    let (fi, decl) ← w.locate key
    let f := w.files[fi]!.src
    guard (f.child decl "Generics").isNone
    let target ← (f.nodes decl).find? (isType <| f.kind ·)
    guard (f.kind target == "PathType" && !f.holds target "GenericArgs")
    typeHead w (← w.files[fi]!.names[← (segments f target).1.back?]?) (fuel - 1)
  | _ => none

/-- The implementation that the declaration `decl` stands in, whose `Self` it
may name (`const.local`). -/
def ownerAround (w : World) (fi decl : Nat) : Option Owner := do
  let tf ← w.files[fi]?
  let f := tf.src
  let type ← ((f.nodes (← f.implAround? decl)).filter (isType <| f.kind ·)).back?
  let base ← typeHead w (← tf.names[← (segments f type).1.back?]?)
  return .block base fi type

/-- What the parameters of a declaration stand for at these arguments: one
without an argument is its default. -/
def standing (w : World) (fi decl : Nat) (args : List Want) : List (Nat × Want) :=
  (genericsIn w.files[fi]!.src decl).toList.zipIdx.foldl (init := []) fun known (g, i) =>
    let default := (g.default.map (Want.written fi · known none)).getD .unknown
    known ++ [(g.decl, args[i]?.getD default)]

namespace ConstCx

def src (c : ConstCx) : SFile := c.w.files[c.file]!.src
def def? (c : ConstCx) (tok : Nat) : Option RDef := c.w.files[c.file]!.names[tok]?

/-- What `Self` stands for. -/
def self (c : ConstCx) : Option Want := c.owner.map fun
  | .block _ file type => .written file type [] none
  | .body _ self => .type self

/-- The last name of a path, or the name itself. -/
def nameTok (c : ConstCx) (n : Nat) : Option Nat :=
  if c.src.kind n == "Ident" then some n else (segments c.src n).1.back?

partial def unparen (f : SFile) (n : Nat) : Nat :=
  if f.kind n == "ParenExpr" then ((f.nodes n)[0]?.map (unparen f)).getD n else n

/-- An operator's tokens: `<<` is two. -/
def operator (f : SFile) (n : Nat) : String :=
  String.join (((f.children n).toList.filter f.isToken).map f.text)

/-! ### Types -/

def shape (w : World) (want : Want) (fuel : Nat := aliasLimit) : Shape :=
  match fuel, want with
  | _, .int name => .int name
  | _, .data key args => .data key args
  | _, .type t => match t with
    | .int name => .int name
    | .slice e => .slice (.type e)
    | .array e n => .array (.type e) ((n.count.map Length.known).getD .open)
    | .tuple ts => .tuple (ts.map .type)
    | .adt key args => .data key (args.map .type)
    | .static t => .static (.type t)
    | .ptr _ => .pointer
    | .fnPtr .. => .function
    | _ => .other
  | fuel + 1, .written fi n params self owner => Id.run do
    let tf := w.files[fi]!
    let f := tf.src
    let n := f.unparenthesized n
    let within (c : Nat) := Want.written fi c params self owner
    let first := ((f.nodes n)[0]?.map within).getD .unknown
    match f.kind n with
    | "ArrayType" =>
      return .array first (((f.nodes n)[1]?.map (Length.written fi · params owner)).getD .open)
    | "SliceType" => return .slice first
    | "TupleType" => return .tuple ((f.nodes n).toList.map fun c =>
        if f.kind c != "Param" then within c
        else (((f.nodes c).find? (isType <| f.kind ·)).map within).getD .unknown)
    | "FnType" => return .function
    | "NeverType" | "ProofType" => return .empty
    | "PathType" | "PathExpr" =>
      if logicalTy w fi n then return .empty
      let (toks, args) := segments f n
      let args := ((args.map f.nodes).getD #[]).toList.map within
      match toks.back?.bind (tf.names[·]?) with
      | some (.builtin kind name) =>
        if intNames.contains name then return .int name
        if name == "Static" then return .static (args.headD .unknown)
        if name == "Ptr" then return .pointer
        return if kind == "prim" then .named name else .other
      | some (.item key) =>
        let kind := w.kinds.getD key ""
        if ["StructItem", "EnumItem", "UnionItem"].contains kind then return .data key args
        if kind != "TypeItem" then return .other
        let some (gi, decl) := w.locate key | return .other
        let g := w.files[gi]!.src
        let some ty := (g.nodes decl).find? (isType <| g.kind ·) | return .other
        return shape w (.written gi ty (standing w gi decl args) none) fuel
      | some (.loc d "generic") => return shape w ((params.lookup d).getD .unknown) fuel
      | some .selfType => return shape w (self.getD .unknown) fuel
      | _ => return .other
    | _ => return .other
  | _, _ => .other

/-- How many `Static`s the type starts with. -/
partial def handles (w : World) (want : Want) : Nat :=
  match shape w want with
  | .static t => handles w t + 1
  | _ => 0

/-- The declaration of a field of a struct or union, in the declaration's
file. -/
def field? (w : World) (key name : String) : Option (Nat × Nat) := do
  let (fi, decl) ← w.locate key
  let f := w.files[fi]!.src
  let node ← match f.child decl "TupleFieldList" with
    | some list => ((f.nodes list).filter (f.kind · == "TupleField"))[← name.toNat?]?
    | none =>
      let fields := f.nodes (← f.child decl "FieldList")
      fields.find? fun d => f.kind d == "Field" && (f.child d "Ident").map f.text == some name
  return (fi, node)

/-- The type of a part of a struct, enum or union, written at a node of its
declaration. -/
def partWant (w : World) (key : String) (args : List Want) (fi ty : Nat) : Want :=
  let params := ((w.locate key).map fun (fi, decl) => standing w fi decl args).getD []
  .written fi ty params (some (.data key args))

def fieldWant (w : World) (of : Want) (name : String) : Want :=
  match shape w of with
  | .tuple parts => ((name.toNat?.bind (parts[·]?))).getD .unknown
  | .data key args => (do
      let (fi, node) ← field? w key name
      let f := w.files[fi]!.src
      let ty ← (f.nodes node).find? (isType <| f.kind ·)
      return partWant w key args fi ty).getD .unknown
  | _ => .unknown

/-- The type of a variant's or a tuple struct's part. -/
def payloadWant (w : World) (of : Want) (builds : RDef) (i : Nat) : Want :=
  match builds, shape w of with
  | .variant _ v, .data key args => (do
      let (fi, decl) ← w.locate key
      let f := w.files[fi]!.src
      let list ← f.child decl "VariantList"
      let variant ← ((f.nodes list).filter (f.kind · == "Variant"))[v]?
      let ty ← (f.nodes (← f.child variant "TupleType"))[i]?
      return partWant w key args fi ty).getD .unknown
  | _, _ => fieldWant w of (toString i)

/-- The type that a declaration, or a conversion `e as T`, writes. -/
def declaredWant (c : ConstCx) (decl : Nat) : Want :=
  match (c.src.nodes decl).find? (isType <| c.src.kind ·) with
  | some ty => .written c.file ty [] c.self c.owner
  | none => .unknown

/-- The type that a path names a member of. -/
def qualifier? (c : ConstCx) (n : Nat) : Option RDef := do
  match ← c.def? (← (segments c.src n).1.pop.back?) with
  | .selfType => c.owner.map (·.base)
  | named => typeHead c.w named

/-- The constant of an implementation that a path names, and its
implementation. -/
def member? (c : ConstCx) (n : Nat) : Option (ImplBlock × Nat) := do
  let base ← c.qualifier? n
  let name := c.src.text (← (segments c.src n).1.back?)
  c.w.implBlocks.findSome? fun i => do
    guard (i.base == base)
    let f := c.w.files[i.file]!.src
    let consts := (f.nodes (← f.child i.node "ItemList")).filter (f.kind · == "ConstItem")
    let decl ← consts.find? fun m => (f.child m "Ident").any (f.text · == name)
    return (i, decl)

/-- The context of the constant `decl` of an implementation. -/
def within (c : ConstCx) (i : ImplBlock) : ConstCx :=
  { c with file := i.file, owner := some (.block i.base i.file i.type) }

/-- The type that the constant or static named at `n` is declared with, and
the static. -/
def declaration? (c : ConstCx) (n : Nat) : Option (Want × Option String) := do
  match ← c.def? (← c.nameTok n) with
  | .member =>
    let (i, decl) ← c.member? n
    return (declaredWant (c.within i) decl, none)
  | .item key =>
    let kind := c.w.kinds.getD key ""
    guard (["ConstItem", "StaticItem"].contains kind)
    let (fi, decl) ← c.w.locate key
    return (declaredWant { c with file := fi, owner := ownerAround c.w fi decl } decl,
      if kind == "StaticItem" then some key else none)
  | _ => none

/-- Whether `n` calls `size_of` (`true`) or `align_of`, and the type
arguments that it writes. -/
def sizeCall? (c : ConstCx) (n : Nat) : Option (Bool × Array Nat) := do
  let f := c.src
  guard (f.kind n == "CallExpr")
  let callee ← (f.nodes n).find? (f.kind · == "PathExpr")
  let .item key ← c.def? (← c.nameTok callee) | none
  let size := c.w.lang.get? "mem.size_of" == some key
  guard (size || c.w.lang.get? "mem.align_of" == some key)
  return (size, argNodes f (segments f callee).2)

/-- The type that `size_of<T>()` or `align_of<T>()` asks about, and whether
it asks for the size. -/
def query? (c : ConstCx) (n : Nat) : Option (Bool × Nat) := do
  let (size, #[ty]) ← c.sizeCall? n | none
  guard (c.src.nodes (← c.src.child n "Args")).isEmpty
  return (size, ty)

/-- The type of an expression, as far as it says it by itself. -/
partial def typeOf (c : ConstCx) (n : Nat) : Want :=
  let f := c.src
  let parts := f.nodes n
  let part (i : Nat) := ((parts[i]?.map c.typeOf)).getD .unknown
  let either (a b : Want) := if a matches .unknown then b else a
  match f.kind n with
  | "Lit" => (((f.child n "Int").bind fun tok => suffix (f.text tok)).filter
      intNames.contains |>.map .int).getD .unknown
  | "ParenExpr" | "PrefixExpr" | "Block" | "ExprStmt" => part 0
  | "BinExpr" =>
    let op := operator f n
    -- a count's type says nothing of the result's
    if ["<<", ">>"].contains op then part 0
    else if ["+", "-", "*", "/", "%", "&", "|", "^"].contains op then either (part 0) (part 1)
    else .unknown
  | "IfExpr" => if parts.size == 3 then either (part 1) (part 2) else .unknown
  | "CastExpr" => c.declaredWant n
  | "PathExpr" | "PathType" | "Ident" => ((c.declaration? n).map Prod.fst).getD .unknown
  -- `len()` is the only call of a method that has a value
  | "MethodCall" => .int "usize"
  | "FieldExpr" => (do
      let base := unparen f (← parts[0]?)
      let name := f.text (← fieldTok f n)
      if f.kind base == "TupleExpr" then
        return c.typeOf (← (f.nodes base)[← name.toNat?]?)
      return fieldWant c.w (c.typeOf base) name).getD .unknown
  | "IndexExpr" => (do
      let base := unparen f (← parts[0]?)
      if f.kind base == "ArrayExpr" then return c.typeOf (← (f.nodes base)[0]?)
      match shape c.w (c.typeOf base) with
      | .array elem _ => some elem
      | _ => none).getD .unknown
  | "StructExpr" | "CallExpr" =>
    if (c.query? n).isSome then .int "usize" else (do
      let path ← parts.find? fun p => ["PathExpr", "PathType"].contains (f.kind p)
      match ← c.def? (← c.nameTok path) with
      | .variant key _ => some (Want.data key [])
      | .item _ | .selfType =>
        some (Want.written c.file path [] c.self c.owner)
      | _ => none).getD .unknown
  | _ => .unknown
where
  fieldTok (f : SFile) (n : Nat) : Option Nat :=
    ((f.children n).toList.dropWhile (f.kind · != "Dot")).find?
      fun t => ["Ident", "Int"].contains (f.kind t)

def int? (c : ConstCx) (n : Nat) : Option String :=
  match shape c.w (c.typeOf n) with
  | .int name => some name
  | _ => none

/-- Whether an expression is made only of numbers without a type. -/
partial def untyped (c : ConstCx) (n : Nat) : Bool :=
  let f := c.src
  match f.kind n with
  | "Lit" => f.has n "Int" && ((c.typeOf n) matches .unknown)
  | "IfExpr" => ((f.nodes n).toList.drop 1).all c.untyped
  | "ParenExpr" | "PrefixExpr" | "Block" | "ExprStmt" | "BinExpr" => (f.nodes n).all c.untyped
  | _ => false

/-! ### Sizes -/

/-- The types of a struct's fields, in their order. -/
def fields (w : World) (key : String) (args : List Want) : List Want := (do
  let (fi, decl) ← w.locate key
  let f := w.files[fi]!.src
  let lists := (f.nodes decl).toList.filter (["FieldList", "TupleFieldList"].contains <| f.kind ·)
  let fields := (lists.flatMap fun l => (f.nodes l).toList).filter
    (["Field", "TupleField"].contains <| f.kind ·)
  return fields.map fun d => match (f.nodes d).find? (isType <| f.kind ·) with
    | some ty => partWant w key args fi ty
    | none => .unknown).getD []

/-- The types in each variant of an enum or union. -/
def variants (w : World) (key : String) (args : List Want) : List (List Want) := (do
  let (fi, decl) ← w.locate key
  let f := w.files[fi]!.src
  let list ← f.child decl "VariantList"
  return ((f.nodes list).toList.filter (f.kind · == "Variant")).map fun v =>
    match f.child v "TupleType" with
    | some payload => match shape w (partWant w key args fi payload) with
      | .tuple parts => parts
      | _ => []
    | none => []).getD []

/-- Whether a value of the type does not exist when the program runs
(`types.class.phantom`). -/
def phantom (w : World) (want : Want) : Nat → Bool
  | 0 => false
  | fuel + 1 => match shape w want with
    | .empty => true
    | .tuple parts => parts.all (phantom w · fuel)
    | .array elem _ => phantom w elem fuel
    | .data key args => (w.locate key).any fun (fi, decl) =>
      hasClass w fi decl "Logical" || hasClass w fi decl "Phantom" &&
        match w.kinds.getD key "" with
        | "StructItem" => (fields w key args).all (phantom w · fuel)
        | "EnumItem" =>
          let variants := variants w key args
          variants.length ≤ 1 && variants.flatten.all (phantom w · fuel)
        | _ => false
    | _ => false

/-! ### What is a constant expression -/

/-- Whether a name is one of a constant or a variant. -/
def named (c : ConstCx) (n : Nat) : Eval Unit :=
  match (c.nameTok n).bind c.def? with
  | some .member | some (.variant ..) => pure ()
  | some (.item key) => match c.w.kinds.getD key "" with
    | "ConstItem" => pure ()
    | "StaticItem" => throw .notConstant
    | _ => throw .unsupported
  -- the parameters of an implementation (`const.impl`)
  | some (.loc _ "generic") => throw .unsupported
  | some (.loc ..) => throw .notConstant
  | _ => throw .unsupported

/-- The variant or tuple struct that a call builds. -/
def builds? (c : ConstCx) (n : Nat) : Option RDef := do
  let callee ← (c.src.nodes n).find? (c.src.kind · == "PathExpr")
  let d ← c.def? (← c.nameTok callee)
  match d with
  | .variant .. => some d
  | .item key =>
    let (fi, decl) ← c.w.locate key
    guard (c.w.kinds[key]? == some "StructItem" && c.w.files[fi]!.src.has decl "TupleFieldList")
    return d
  | _ => none

/-- The parts of a constant expression, each with the type expected of it.
Whatever the parts are, one of another form is none (`const.expr`). -/
def parts (c : ConstCx) (n : Nat) (want : Want) : Eval (List (Nat × Want)) := do
  let f := c.src
  let nodes := (f.nodes n).toList
  let plain (ps : List Nat) := ps.map (·, Want.unknown)
  match f.kind n with
  | "Lit" => return []
  | "PathExpr" | "PathType" | "Ident" => c.named n; return []
  | "ParenExpr" => return nodes.map (·, want)
  | "Block" => match nodes with
    | [only] =>
      if f.kind only == "ExprStmt" then
        if f.has only "Semi" then throw .notConstant
        let some e := (f.nodes only)[0]? | throw .unsupported
        return [(e, want)]
      if (f.kind only).endsWith "Stmt" || (f.kind only).endsWith "Item" then throw .notConstant
      return [(only, want)]
    | _ => throw .notConstant
  | "TupleExpr" =>
    let types := match shape c.w want with
      | .tuple ts => ts
      | _ => []
    return nodes.zipIdx.map fun (e, i) => (e, types[i]?.getD .unknown)
  | "ArrayExpr" | "RepeatExpr" =>
    let elem := match shape c.w want with
      | .array e _ | .slice e => e
      | _ => .unknown
    return nodes.zipIdx.map fun (e, i) =>
      (e, if f.kind n == "RepeatExpr" && i == 1 then .int "usize" else elem)
  | "StructExpr" =>
    if f.has n "DotDot" then throw .unsupported
    (nodes.filter (f.kind · == "FieldInit")).mapM fun init => do
      let some name := f.child init "Ident" | throw .unsupported
      -- `P { x }` names the constant `x`
      return (((f.nodes init).back?).getD name, fieldWant c.w want (f.text name))
  | "CallExpr" =>
    if (c.query? n).isSome then return []
    let some d := c.builds? n | throw .notConstant
    let args := ((f.child n "Args").map f.nodes).getD #[]
    return args.toList.zipIdx.map fun (e, i) => (e, payloadWant c.w want d i)
  | "PrefixExpr" | "ChainExpr" => return plain nodes
  | "CastExpr" => return plain (nodes.take 1)
  | "BinExpr" =>
    -- a proof written with the operator (`by`) is a third part
    if nodes.length != 2 then throw .unsupported
    return plain nodes
  | "IfExpr" => match nodes with
    | [test, yes, no] => return [(test, .unknown), (yes, want), (no, want)]
    | _ => throw .notConstant
  | "FieldExpr" | "IndexExpr" =>
    let some base := nodes.head? | throw .unsupported
    if handles c.w (c.typeOf base) > 0 then throw .notConstant
    match nodes with
    | [base] => return plain [base]
    | [base, i] =>
      if f.kind i == "RangeExpr" then throw .notConstant
      return [(base, .unknown), (i, .int "usize")]
    | _ => throw .unsupported
  | "MethodCall" =>
    let some of := nodes.head? | throw .unsupported
    -- `NAME.*.len()` and `NAME.len()` are the same
    let of := if f.kind of == "DerefExpr" then ((f.nodes of)[0]?).getD of else of
    let name := ((f.children n).toList.dropWhile (f.kind · != "Dot")).find? (f.kind · == "Ident")
    let args := ((f.child n "Args").map f.nodes).getD #[]
    if (name.map f.text) != some "len" || !args.isEmpty ||
        (shape c.w (c.typeOf of)) matches .data .. then throw .notConstant
    return plain [of]
  | k =>
    if ["DerefExpr", "LetExpr", "MatchExpr", "WhileExpr", "LoopExpr", "ForExpr", "TryExpr",
        "TryBlockExpr", "ClosureExpr", "RefExpr"].contains k then throw .notConstant
    throw .unsupported

/-- What an expression does where a `Static<target>` is expected. -/
def forms (c : ConstCx) (n : Nat) (target : Want) : Eval Formed := do
  let f := c.src
  let bare := unparen f n
  if ["IfExpr", "Block"].contains (f.kind bare) ||
      handles c.w (c.typeOf bare) > handles c.w target then return .own
  if ["PathExpr", "Ident"].contains (f.kind bare) then
    if let some (_, some key) := c.declaration? bare then
      if let some (fi, decl) := c.w.locate key then
        if c.w.files[fi]!.src.has decl "Mut" then throw .noHandle
      return .static key
  return .value bare

/-- An expression that is not computed is still a constant one. -/
partial def isConstant (c : ConstCx) (n : Nat) (want : Want) : Eval Unit := do
  if let .static target := shape c.w want then
    match ← c.forms n target with
    | .own => pure ()
    | .static _ => return
    | .value e => return ← c.isConstant e target
  (← c.parts n want).forM fun (p, want) => c.isConstant p want

/-! ### Values -/

/-- `v` if it is a value of the type. Values past `i128::MAX` are not held. -/
def fit (c : ConstCx) (name : String) (v : Int) : Eval ConstValue := do
  let bits := width name c.w.pointerBits
  let (lo, hi) : Int × Int := if signed name then (-(2 ^ (bits - 1)), 2 ^ (bits - 1) - 1)
    else (0, 2 ^ bits - 1)
  if v < lo || v > hi then throw (.stops "P0207")
  if v ≥ 2 ^ 127 then throw .unsupported
  return .int v

/-- A bit operator on the two's complement forms. -/
def bitwise (name : String) (op : Nat → Nat → Nat) (a b : Int) : Int :=
  let code (v : Int) := (v % 2 ^ 128).toNat
  let v := op (code a) (code b)
  if signed name && v ≥ 2 ^ 127 then (v : Int) - 2 ^ 128 else v

/-- The integer operators (`ops.int`). -/
def arithmetic (c : ConstCx) (op name : String) (a b : Int) : Eval ConstValue :=
  let bits := width name c.w.pointerBits
  match op with
  | "+" => c.fit name (a + b)
  | "-" => c.fit name (a - b)
  | "*" => c.fit name (a * b)
  | "/" => if b == 0 then throw (.stops "P0207") else c.fit name (a.tdiv b)
  | "%" =>
    if b == 0 || (signed name && b == -1 && a == -(2 ^ (bits - 1))) then throw (.stops "P0207")
    else c.fit name (a.tmod b)
  -- `a << b` is `a * 2^b`, and `a >> b` is `floor(a / 2^b)`
  | "<<" =>
    if b < 0 then throw .unsupported
    else if a == 0 then return .int 0
    else if b ≥ bits then throw (.stops "P0207") else c.fit name (a * 2 ^ b.toNat)
  | ">>" => if b < 0 then throw .unsupported else return .int (a.fdiv (2 ^ min b.toNat 128))
  | "&" => return .int (bitwise name (· &&& ·) a b)
  | "|" => return .int (bitwise name (· ||| ·) a b)
  | "^" => return .int (bitwise name (· ^^^ ·) a b)
  | _ => throw .unsupported

/-- What an operator that the compiler does not supply is, for these
operands: one that a type defines, unless they are scalars. -/
def undefined (operands : List ConstValue) : NoValue :=
  if operands.all fun v => v matches .int _ | .bool _ | .char _ then .unsupported
  else .notConstant

def hex (digits : List Char) : Option Nat :=
  digits.foldlM (init := 0) fun n c => do
    let d := if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87
    guard (d < 16)
    return 16 * n + d

partial def unescape : List Char → Option (List Nat)
  | [] => some []
  | '\\' :: 'x' :: a :: b :: rest => do return (← hex [a, b]) :: (← unescape rest)
  | '\\' :: 'u' :: '{' :: rest => do
    let digits := rest.takeWhile (· != '}')
    return (← hex (digits.filter (· != '_'))) :: (← unescape (rest.drop (digits.length + 1)))
  | '\\' :: c :: rest => do
    let v ← [('n', 10), ('r', 13), ('t', 9), ('0', 0), ('\\', 92), ('\'', 39), ('"', 34)].lookup c
    return v :: (← unescape rest)
  | c :: rest => do return c.toNat :: (← unescape rest)

/-- What stands between the quotes of a character or text token, as the
number of each character. -/
def quoted (text : String) : Option (List Nat) :=
  let inner := ((text.toList.dropWhile fun c => c != '"' && c != '\'').drop 1).dropLast
  if text.startsWith "r" then some (inner.map Char.toNat) else unescape inner

mutual

partial def value (c : ConstCx) (n : Nat) (want : Want) : Eval ConstValue := do
  if let .static target := shape c.w want then
    if let some handle ← c.formed n target then return handle
  let f := c.src
  let parts ← c.parts n want
  match f.kind n, parts with
  | "Lit", _ => c.literal n false
  | "PathExpr", _ | "PathType", _ | "Ident", _ => c.nameValue n
  | "ParenExpr", [(e, want)] | "Block", [(e, want)] => c.value e want
  | "TupleExpr", _ => return .tuple (← c.all parts)
  | "ArrayExpr", _ => return .array (← c.all parts)
  | "RepeatExpr", [(e, elem), (count, usize)] =>
    let v ← c.value e elem
    -- a length that is a parameter is known only in its type
    return .repeated v (← match c.value count usize with
      | .ok (.int n) => pure (some n.toNat)
      | .ok _ | .error .unsupported => pure none
      | .error why => throw why)
  | "StructExpr", _ =>
    let names := ((f.nodes n).filter (f.kind · == "FieldInit")).toList.filterMap
      fun init => (f.child init "Ident").map f.text
    return .struct (names.zip (← c.all parts))
  | "CallExpr", _ =>
    if let some (size, ty) := c.query? n then
      let l ← c.layout (.written c.file ty [] c.self c.owner)
      return .int (if size then l.size else l.align)
    let vs ← c.all parts
    match c.builds? n with
    | some (.variant _ v) => return .variant v vs
    | _ => return .struct (vs.zipIdx.map fun (v, i) => (toString i, v))
  | "PrefixExpr", [(e, _)] =>
    let minus := f.has n "Minus"
    if minus && f.kind e == "Lit" then return ← c.literal e true
    let int := c.intIn e want
    match ← c.operand e int, int with
    | .bool b, _ => if f.has n "Bang" then return .bool (!b) else throw .unsupported
    | .int v, some name =>
      if minus then c.fit name (-v)
      else if !f.has n "Bang" then throw .unsupported
      else c.fit name (if signed name then -v - 1 else 2 ^ width name c.w.pointerBits - 1 - v)
    | v, _ => throw (undefined [v])
  | "BinExpr", [(l, _), (r, _)] => c.binary n l r want
  | "ChainExpr", _ =>
    -- each neighbors' comparison, up to the first that fails
    let mut holds := true
    let mut left := none
    let mut op := ""
    for t in f.children n do
      if f.isToken t then op := op ++ f.text t
      else
        if let some l := left then
          if holds then holds ← c.compare l op t else c.isConstant t .unknown
        left := some t
        op := ""
    return .bool holds
  | "CastExpr", [(e, _)] =>
    let some to := c.int? n | throw .unsupported
    -- a number written under `as` has the type it is converted to
    let number := if f.kind e == "PrefixExpr" && f.has e "Minus" then ((f.nodes e)[0]?).getD e else e
    let from? := (c.int? e).orElse fun _ =>
      if f.kind number == "Lit" then some to else if c.untyped e then some "i32" else none
    match ← c.operand e from? with
    | .int v => c.fit to v
    | .char v => c.fit to v
    | _ => throw .unsupported
  | "IfExpr", [(test, _), (yes, want), (no, _)] =>
    let holds ← c.truth test
    c.isConstant (if holds then no else yes) want
    c.value (if holds then yes else no) want
  | "FieldExpr", [(base, _)] =>
    let some name := typeOf.fieldTok f n | throw .unsupported
    let v := match ← c.value base .unknown with
      | .struct fields => fields.lookup (f.text name)
      | .tuple vs => (f.text name).toNat?.bind (vs[·]?)
      | _ => none
    let some v := v | throw .unsupported
    return v
  | "IndexExpr", [(base, _), (i, usize)] =>
    let array ← c.value base .unknown
    let .int i ← c.value i usize | throw .unsupported
    let found ← match array with
      | .array vs => pure (if i < 0 then none else vs[i.toNat]?)
      | .repeated v (some len) => pure (if 0 ≤ i && i < len then some v else none)
      | .struct _ | .variant .. => throw .notConstant
      | _ => throw .unsupported
    let some v := found | throw (.stops "P0207")
    return v
  | "MethodCall", [(of, _)] => return .int (← length (← c.value of .unknown))
  | _, _ => throw .unsupported

partial def all (c : ConstCx) (parts : List (Nat × Want)) : Eval (List ConstValue) :=
  parts.mapM fun (p, want) => c.value p want

partial def truth (c : ConstCx) (n : Nat) : Eval Bool := do
  let .bool b ← c.value n .unknown | throw .unsupported
  return b

/-- An operand in an integer type, unless it has another. -/
partial def operand (c : ConstCx) (n : Nat) (int : Option String) : Eval ConstValue :=
  c.value n ((int.map .int).getD .unknown)

partial def intIn (c : ConstCx) (n : Nat) (want : Want) : Option String :=
  (c.int? n).orElse fun _ => match shape c.w want with
    | .int name => some name
    | _ => none

partial def compare (c : ConstCx) (l : Nat) (op : String) (r : Nat) : Eval Bool := do
  let int := (c.int? l).orElse fun _ => (c.int? r).orElse fun _ =>
    if c.untyped l && c.untyped r then some "i32" else none
  let a ← c.operand l int
  let b ← c.operand r int
  let (a, b) : Int × Int ← match a, b with
    | .int a, .int b => pure (a, b)
    | .bool a, .bool b => pure ((a.toNat : Int), (b.toNat : Int))
    | .char a, .char b => pure ((a : Int), (b : Int))
    | a, b => throw (undefined [a, b])
  match op with
  | "==" => return a == b
  | "!=" => return a != b
  | "<" => return a < b
  | "<=" => return a ≤ b
  | ">" => return a > b
  | ">=" => return a ≥ b
  | _ => throw .unsupported

partial def binary (c : ConstCx) (n l r : Nat) (want : Want) : Eval ConstValue := do
  let op := operator c.src n
  -- the right side is computed only where the program would run it
  if ["&&", "||"].contains op then
    let left ← c.truth l
    if left == (op == "&&") then return .bool (← c.truth r)
    c.isConstant r .unknown
    return .bool left
  if ["==", "!=", "<", "<=", ">", ">="].contains op then
    return .bool (← c.compare l op r)
  let int := c.intIn n want
  let a ← c.operand l int
  -- a count without a type is a `u32` (`ops.int.bits`)
  let b ← c.operand r
    (if ["<<", ">>"].contains op then some ((c.int? r).getD "u32") else int)
  match a, b, int with
  | .bool a, .bool b, _ => match op with
    | "&" => return .bool (a && b)
    | "|" => return .bool (a || b)
    | "^" => return .bool (a != b)
    | _ => throw .unsupported
  | .int a, .int b, some name => c.arithmetic op name a b
  | a, b, _ => throw (undefined [a, b])

partial def literal (c : ConstCx) (n : Nat) (negative : Bool) : Eval ConstValue := do
  let f := c.src
  let some tok := (f.children n).back? | throw .unsupported
  let text := f.text tok
  let v := match f.kind tok with
    | "Int" => (intValue text).bind fun v =>
      if v < 2 ^ 127 then some (ConstValue.int (if negative then -(v : Int) else v)) else none
    | "Char" => if negative then none else (quoted text).bind fun (cs : List Nat) => match cs with
      | [v] => some (if text.startsWith "b" then .int v else .char v)
      | _ => none
    | "Str" => if negative then none else (quoted text).map fun (cs : List Nat) =>
      if text.startsWith "b" then .array (cs.map fun v => .int (Int.ofNat v))
      else .text (String.ofList (cs.map Char.ofNat)).utf8ByteSize
    | "True" => if negative then none else some (.bool true)
    | "False" => if negative then none else some (.bool false)
    | _ => none
  let some v := v | throw NoValue.unsupported
  return v

/-- What a constant or static is declared with. -/
partial def declared (c : ConstCx) (decl : Nat) : Eval ConstValue := do
  if c.active.contains ((c.file, decl), false) then throw .declared
  let c := { c with active := ((c.file, decl), false) :: c.active }
  let f := c.src
  let some init := ((f.children decl).toList.dropWhile (f.kind · != "Eq")).find?
    (!f.isToken ·) | throw .unsupported
  match c.value init (c.declaredWant decl) with
  | .error .unsupported => throw .unsupported
  | .error _ => throw .declared
  | .ok v => return v

partial def item (c : ConstCx) (key : String) : Eval ConstValue := do
  let some (fi, decl) := c.w.locate key | throw .unsupported
  declared { c with file := fi, owner := ownerAround c.w fi decl } decl

partial def nameValue (c : ConstCx) (n : Nat) : Eval ConstValue := do
  match (c.nameTok n).bind c.def? with
  | some (.item key) => c.item key
  | some (.variant _ v) => return .variant v []
  | some .member =>
    let some (i, decl) := c.member? n | throw .unsupported
    declared (c.within i) decl
  | _ => throw .unsupported

/-- The handle that an expression forms where a `Static<target>` is
expected, or none if it is one itself or its branches form it. -/
partial def formed (c : ConstCx) (n : Nat) (target : Want) : Eval (Option ConstValue) := do
  let slice := (shape c.w target) matches .slice _
  match ← c.forms n target with
  | .own => return none
  | .static key =>
    let some (fi, decl) := c.w.locate key | throw .unsupported
    let there := { c with file := fi, owner := ownerAround c.w fi decl }
    let len := match slice, shape c.w (there.declaredWant decl) with
      | true, .array _ len => (c.lengthOf len).toOption
      | _, _ => none
    -- its value is read only for its length
    return some (.handle (((c.item key).toOption).getD (.tuple [])) len)
  | .value e =>
    let v ← c.value e target
    return some (.handle v (← if slice then some <$> length v else pure none))

/-- An array's length, as its type has it. -/
partial def lengthOf (c : ConstCx) : Length → Eval Nat
  | .known n => pure n
  | .open => throw .unsupported
  | .written fi e params owner => do
    let c := { c with file := fi }
    let e := soleExpr c.src e
    -- a const parameter is what stands for it where the type is written
    if let some (.loc d "generic") := (c.nameTok e).bind c.def? then
      match params.lookup d with
      | some (.written fi e params _ owner) => return ← c.lengthOf (.written fi e params owner)
      | some (.type (.number n)) => return n
      | _ => throw .unsupported
    let .int n ← value { c with owner, inline := c.active.length } e (.int "usize")
      | throw .unsupported
    return n.toNat

/-- How a value of a type is laid out. -/
partial def layout (c : ConstCx) (want : Want) : Eval Layout := do
  if c.depth == 0 then throw .unsupported
  let c := { c with depth := c.depth - 1 }
  let bits := c.w.pointerBits
  let word := Layout.scalar bits
  let fits (l : Layout) : Eval Layout := do
    if l.size < 2 ^ (bits - 1) then return l
    throw .unsupported
  let product (parts : List Want) := do fits (Layout.product (← parts.mapM c.layout))
  match shape c.w want with
  | .empty => return {}
  | .int name => return .scalar (width name bits)
  | .named "bool" => return .scalar 8
  | .named "char" | .named "f32" => return .scalar 32
  | .named "f64" => return .scalar 64
  | .pointer => return { word with pointer := true }
  | .function => return word
  | .static target => match shape c.w target with
    | .slice _ | .named "str" => return .product [word, word]
    | .other => throw .unsupported
    | _ => return { word with pointer := true }
  | .array elem len =>
    let elem ← c.layout elem
    let len ← c.lengthOf len
    if elem.size * len == 0 then return {}
    fits { size := elem.size * len, align := elem.align }
  | .tuple parts => product parts
  | .slice _ | .named _ | .other => throw .unsupported
  | .data key args =>
    let some at_ := c.w.locate key | throw .unsupported
    let (fi, decl) := at_
    if hasClass c.w fi decl "Logical" then return {}
    -- with arguments, one type may hold another of the same declaration
    let c ← if !args.isEmpty then pure c else
      match c.active.findIdx? (· == (at_, true)) with
      | none => pure { c with active := (at_, true) :: c.active }
      | some i =>
        -- a type that holds itself is refused where it is declared
        -- (`types.decl.finite`)
        if c.active.length - 1 - i ≥ c.inline then throw .unsupported
        let circle := c.active.take (i + 1)
        throw (if circle.all (·.2) then .sizes (circle.map (·.1)) else .declared)
    let product (parts : List Want) := do fits (Layout.product (← parts.mapM c.layout))
    match c.w.kinds.getD key "" with
    | "StructItem" =>
      let l ← product (fields c.w key args)
      -- what lies in a cell gives no spare values (`cell.bytes`)
      let l := if c.w.files[fi]!.src.langAttr decl == some "cell.content" then { l with pointer := false } else l
      let (si, spec) := c.w.structSpecs.getD at_ at_
      let some n := c.w.files[si]!.src.declaredAlign spec | return l
      let n ← c.lengthOf (.written si n (standing c.w si spec args) none)
      if l.size == 0 || n ≤ l.align || n > 2 ^ 28 || n != 2 ^ n.log2 then return l
      fits { size := Layout.upTo l.size n, align := n }
    | kind =>
      if kind == "EnumItem" && phantom c.w want 64 then return {}
      let variants ← (variants c.w key args).mapM product
      fits (if kind == "UnionItem" then Layout.over variants else Layout.tagged variants)

/-- The length of a text or an array, or of one that a handle leads to. -/
partial def length : ConstValue → Eval Nat
  | .text n => pure n
  | .array vs => pure vs.length
  | .repeated _ (some n) | .handle _ (some n) => pure n
  | .handle v none => length v
  | _ => throw .unsupported

end

/-- The count that a constant expression stands for, or `P0200` for a value
of another type than `usize`. -/
def count (c : ConstCx) (n : Nat) : Eval Nat :=
  match shape c.w (c.typeOf n) with
  | .int "usize" => do
    let .int v ← c.value n (.int "usize") | throw .unsupported
    return v.toNat
  | .pointer | .function | .empty | .other => throw .unsupported
  | _ => throw (.stops "P0200")

/-- Whether an implementation of the type has a function of this name. -/
def hasFunction (w : World) (base : RDef) (name : String) : Bool :=
  let all := match base with
    | .item key => (w.methods.getD key #[]) ++ (w.ifaceMethods.getD key #[])
    | .builtin _ prim => (w.intMethods.getD prim #[]) ++ (w.intIfaceMethods.getD prim #[]) ++
        (w.scalarMethods.getD prim #[])
    | _ => #[]
  all.any fun i => w.fns[i]!.name == name

/-- Check the name of an implementation's constant, `Type::NAME`, where no body
checks it. That the type has it is clear without comparing type arguments. -/
def namesMember (c : ConstCx) (n : Nat) : Eval Unit := do
  let some (i, decl) := c.member? n
    | throw (if (c.qualifier? n).isSome then .stops "P0203" else .unsupported)
  let there := c.w.files[i.file]!.src
  if there.has i.node "Generics" || c.src.holds n "GenericArgs" then throw .unsupported
  let own := i.file == c.file && c.src.within n i.node
  if c.src.holds n "SelfUpper" && !own && there.holds i.type "GenericArgs" then
    throw .unsupported
  if !visibleFrom c.w (visibility there decl) i.file c.file then throw (.stops "P0204")

/-- The fields, the elements and the length that an expression reads from a
constant by its name, where no body checks it: each is one that a value of
the type has. Gives the indices, which are counts themselves. -/
partial def reads (c : ConstCx) (n : Nat) : Eval (List Nat) := do
  let f := c.src
  let n := unparen f n
  if ["PathExpr", "Ident"].contains (f.kind n) then
    c.named n
    if (c.nameTok n).bind c.def? matches some .member then c.namesMember n
    return []
  let parts ← c.parts n .unknown
  let some (base, _) := parts.head? | throw .unsupported
  let of := c.typeOf base
  let indices ← match f.kind n, parts, shape c.w of with
    | "FieldExpr", _, .tuple ts =>
      let some name := typeOf.fieldTok f n | throw .unsupported
      if (((f.text name).toNat?.bind (ts[·]?))).isNone then throw (.stops "P0203")
      pure []
    | "FieldExpr", _, .data key _ =>
      let some name := typeOf.fieldTok f n | throw .unsupported
      let some (fi, node) := field? c.w key (f.text name) | throw (.stops "P0203")
      let g := c.w.files[fi]!.src
      let some (_, decl) := c.w.locate key | throw .unsupported
      if !visibleFrom c.w (min (visibility g node) (visibility g decl)) fi c.file then
        throw (.stops "P0204")
      pure []
    | "IndexExpr", [_, (i, _)], .array .. => pure [i]
    -- the dot follows one `Static`, and `.*` before it another
    | "MethodCall", _, _ =>
      let steps := if f.has n "DerefExpr" then 1 else 0
      let n := handles c.w of
      if n < steps || n > steps + 1 then throw .unsupported
      pure []
    | _, _, _ => throw .unsupported
  return (← c.reads base) ++ indices

end ConstCx

/-- Why a written const argument gives no number: another expression is
wanted there (the error's code), or this reference does not work it out. -/
abbrev Count := Except (Option String)

/-- The value of a constant expression of type `usize` (`const.eval`): a
number, a constant of that type or a part of one, and an integer operator on
two such expressions where the result is a `usize` (`P0207` where it is
none). -/
partial def countValue (w : World) (fi n : Nat) : Count Nat := do
  let tf := w.files[fi]!
  let f := tf.src
  let n := soleExpr f n
  let fits (v : Nat) : Count Nat := if v < 2 ^ w.pointerBits then pure v else throw (some "P0207")
  let owner := (w.implBlocks.find? fun i => i.file == fi && f.within n i.node).map fun i =>
    Owner.block i.base fi i.type
  let c : ConstCx := { w, file := fi, owner }
  let read {α} (e : Eval α) : Count α := e.mapError fun
    | .stops code => some code
    | .notConstant => some "P0330"
    -- a circle without a constant, at the type in it that is declared first
    | .sizes types =>
      let first := types.foldl (fun a b => if pairLt b a then b else a) types.head!
      if first.1 == fi && f.within n first.2 then some "P0337" else none
    | _ => none
  match f.kind n with
  | "Lit" =>
    let some tok := f.child n "Int" | throw (some "P0200")
    if (suffix (f.text tok)).any (· != "usize") then throw (some "P0200")
    if f.has n "Minus" then throw (some "P0207")
    match intValue (f.text tok) with
    | some v => fits v
    | none => throw none
  | "PathExpr" | "PathType" =>
    let some last := (segments f n).1.back? | throw none
    match tf.names[last]?.getD .unresolved with
    | .builtin .. | .selfType => throw (some "P0209")
    -- no type computes with a const parameter (`types.arg.const`)
    | .loc d "generic" => throw (some (if (f.constParam d).isSome then "P0294" else "P0209"))
    | .item key =>
      if w.kinds[key]? != some "ConstItem" then
        throw (if ["StructItem", "EnumItem", "UnionItem", "TypeItem", "TraitItem"].contains
          (w.kinds.getD key "") then some "P0209" else none)
      read (c.count n)
    | .member =>
      read (c.namesMember n)
      read (c.count n)
    | _ => throw none
  | "FieldExpr" | "IndexExpr" | "MethodCall" =>
    for i in ← read (c.reads n) do let _ ← countValue w fi i
    read (c.count n)
  | "CallExpr" =>
    match c.sizeCall? n with
    | some (_, #[]) => throw (some "P0334")
    | some (_, #[_]) => if (c.query? n).isSome then read (c.count n) else throw none
    | some _ => throw (some "P0201")
    | none => throw none
  | "BinExpr" =>
    let [a, b] := (f.nodes n).toList | throw none
    let op := String.join (((f.children n).toList.filter f.isToken).map f.text)
    let a ← countValue w fi a
    let b ← match countValue w fi b with
      -- a shift's count is of any unsigned type (`ops.int.bits`)
      | .error (some "P0200") => throw (if op == "<<" || op == ">>" then none else some "P0200")
      | b => b
    match op with
    | "+" => fits (a + b)
    | "-" => if b ≤ a then pure (a - b) else throw (some "P0207")
    | "*" => fits (a * b)
    | "/" => if b == 0 then throw (some "P0207") else pure (a / b)
    | "%" => if b == 0 then throw (some "P0207") else pure (a % b)
    | "<<" => if a == 0 then pure 0 else
      if b < w.pointerBits then fits (a <<< b) else throw (some "P0207")
    | ">>" => pure (if b < w.pointerBits then a >>> b else 0)
    | "&" => pure (a &&& b)
    | "|" => pure (a ||| b)
    | "^" => pure (a ^^^ b)
    | _ => throw none
  | k => throw (if isType k then some "P0209" else none)

/-- The const parameter in scope that a const argument names, `N` or
`{ N }` (`types.arg.const`). -/
def countParameter (w : World) (sc : TyScope) (n : Nat) : Option Nat := do
  let tf := w.files[sc.file]!
  let n := soleExpr tf.src n
  guard (["PathType", "PathExpr"].contains (tf.src.kind n))
  let #[last] := (segments tf.src n).1 | none
  let some (.loc d "generic") := tf.names[last]? | none
  sc.generics.findIdx? fun g => g.decl == d && (g.kind == .const || g.kind == .other)

/-- A const argument (`types.arg.const`): a const parameter by its name, or
a constant expression's value. -/
def readCount (w : World) (sc : TyScope) (n : Nat) : Count Ty :=
  match countParameter w sc n with
  | some i => if sc.generics[i]!.kind == .const then pure (.param i) else throw (some "P0200")
  | none => return .number (← countValue w sc.file n)

/-- A const argument as part of a type. -/
def constArg (w : World) (sc : TyScope) (n : Nat) : Ty :=
  match readCount w sc n with
  | .ok t => t
  | .error (some _) => .error
  | .error none => .unknown

/-- The error of a written const argument. -/
def countError (w : World) (fi n : Nat) (scope : Option TyScope) : Array (String × Nat) :=
  match readCount w (scope.getD { file := fi, generics := #[], selfTy := none }) n with
  | .error (some "P0337") =>
    let f := w.files[fi]!.src
    let decl := (List.range n).reverse.find? fun d =>
      ["StructItem", "EnumItem", "UnionItem"].contains (f.kind d) && f.within n d
    #[("P0337", ((decl.bind (f.child · "Ident")).getD n))]
  | .error (some code) => #[(code, n)]
  | _ => #[]

/-- The types whose size or alignment an expression asks for. -/
partial def measured (w : World) (fi n : Nat) : Array Nat :=
  match ({ w, file := fi } : ConstCx).query? n with
  | some (_, ty) => #[ty]
  | none => (w.files[fi]!.src.nodes n).flatMap (measured w fi)

def logicalConstant (w : World) (key : String) : Bool := Id.run do
  if w.kinds[key]? != some "ConstItem" then return false
  let some (fi,n) := w.locate key | return false
  let f := w.files[fi]!.src
  return ((f.nodes n).find? (fun i => isType (f.kind i))).any (logicalTy w fi)

/-- Trait applications, and those of the traits' supertraits at the same
receiver and arguments. `read` reads a type in a scope. `none`: more than the
compiler follows. -/
private def withSupertraits (w : World) (read : TyScope → Nat → Ty)
    (applications : List TraitApplication) : Option (List TraitApplication) := Id.run do
  let mut all := applications.toArray
  let mut next := 0
  while next < all.size do
    if all.size > 256 then return none
    let app := all[next]!
    next := next + 1
    let some (fi, decl) := w.locate app.key | continue
    let tf := w.files[fi]!
    let f := tf.src
    let own := genericsIn f decl
    if own.size != app.arguments.size then continue
    let self : Generic := {decl := f.elems.size, name := "Self", kind := .type}
    let sc : TyScope := {file := fi, generics := #[self] ++ own, selfTy := some (.param 0)}
    for b in ((f.child decl "Bounds").map f.nodes).getD #[] do
      if f.kind b != "Bound" then continue
      let some path := f.child b "PathType" | continue
      let (names, args) := segments f path
      let some (.item key) := names.back?.bind (tf.names[·]?) | continue
      if w.kinds[key]? != some "TraitItem" then continue
      let arguments := (argNodes f args).map fun a =>
        (read sc a).subst (#[app.receiver] ++ app.arguments)
      let inherited : TraitApplication := {key, receiver := app.receiver, arguments}
      if !all.contains inherited then all := all.push inherited
  return some all.toList

/-- Candidate identity comes from the source scope, never from the desired output. -/
private def shortAssociatedCandidates (w : World) (sc : TyScope) (n : Nat)
    (read : TyScope → Nat → Ty) : Option (List Ty) := Id.run do
  let tf := w.files[sc.file]!
  let f := tf.src
  let (segs,_) := segments f n
  let some last := segs.back? | return none
  if segs.size > 2 then return none
  -- only an associated type with logical parameters takes arguments, its
  -- index terms, outside its identity (`A::Bound<{P}>`)
  let pathSegs := (f.nodes n).filter (f.kind · == "PathSeg")
  let indexed := pathSegs.size == 2 && (f.child pathSegs[1]! "GenericArgs").isSome
  if (f.child n "ValueArgs").isSome || (pathSegs.mapIdx (fun i s => (i, s))).any (fun (i, s) =>
      (f.child s "ValueArgs").isSome || ((f.child s "GenericArgs").isSome && !(indexed && i == 1))) then
    return none
  let name := f.text last
  let mut applications : List TraitApplication := []
  let mut concrete := false
  if let some context := sc.traitContext then
    if segs.size == 1 || (segs.size == 2 && tf.names[segs[0]!]? == some .selfType) then
      applications := [context]
  if segs.size == 2 then
    match tf.names[segs[0]!]? with
    | some (.item key) => if !w.adts.contains key then return none
    | some (.builtin "prim" name) =>
      if !(intNames ++ ["bool","char","f32","f64"]).contains name then return none
    | some (.loc _ "generic") | some .selfType | some (.loc _ "binder") => pure ()
    | _ => return none
    -- `S::Item` for a hidden type: its bound's traits
    if let some (.loc decl "binder") := tf.names[segs[0]!]? then
      if let some (depth, i, some (.hidden entries _)) := sc.binder decl then
        for e in entries do
          if let .trait key args := e then
            applications := applications ++
              [{key, receiver := .bound depth i, arguments := (args.map (·.shift depth 0)).toArray}]
    if let some (.loc decl "generic") := tf.names[segs[0]!]? then
      if let some i := sc.generics.findIdx? (·.decl == decl) then
        for b in sc.generics[i]!.boundNodes do
          let some path := f.child b "PathType" | continue
          let (names,args) := segments f path
          let some tok := names.back? | continue
          let some (.item key) := tf.names[tok]? | continue
          if w.kinds[key]? != some "TraitItem" then continue
          -- Defensive declaration-reading cycle detection; no fallback
          -- identity is manufactured from a recursive query.
          let arguments := (argNodes f args).map (read sc)
          applications := applications ++ [{key,receiver := .param i,arguments}]
    -- Concrete lookup uses already collected implementation identities. It
    -- does not inspect associated outputs or the expected result. Collecting
    -- all heads before signatures makes this independent of declaration order.
    let named : Option Ty := match tf.names[segs[0]!]? with
      | some (.item key) => do
        let a ← w.adts[key]?
        if a.generics.isEmpty then some (.adt key []) else none
      | some (.builtin "prim" name) =>
        if intNames.contains name then some (.int name)
        else if name == "bool" then some .bool
        else if name == "char" then some .char
        else if name == "f32" then some (.float 32)
        else if name == "f64" then some (.float 64) else none
      | some .selfType => if sc.traitContext.isNone then sc.selfTy else none
      | _ => none
    if let some receiver := named then
      concrete := true
      for candidate in w.instances do
        if candidate.application.receiver != receiver then continue
        let app := candidate.application
        let some (fi,decl) := w.locate app.key | return none
        let source := w.files[fi]!
        if !visibleFrom w (visibility source.src decl) fi sc.file then continue
        let members := ((source.src.child decl "ItemList").map source.src.nodes).getD #[]
        if !members.any (fun m => source.src.kind m == "TypeItem" &&
            ((source.src.child m "Ident").map source.src.text == some name)) then continue
        -- This first concrete slice covers declarations in the same module,
        -- with no implementation or trait arguments. A relevant unsupported
        -- candidate is never silently dropped to make another one unique.
        let implementationFile := w.files[candidate.file]!
        if !candidate.generics.isEmpty || !app.arguments.isEmpty ||
            !(genericsIn source.src decl).isEmpty || (source.src.child decl "Params").isSome ||
            source.pkg != tf.pkg || source.src.dirs != tf.src.dirs ||
            implementationFile.pkg != tf.pkg || implementationFile.src.dirs != tf.src.dirs ||
            (implementationFile.src.child candidate.node "WhereClause").isSome then return none
        applications := applications ++ [app]
  if !concrete then
    let some all := withSupertraits w read applications | return none
    applications := all
  let mut candidates : List Ty := []
  for app in applications do
    let some (fi,decl) := w.locate app.key | continue
    let source := w.files[fi]!.src
    if !visibleFrom w (visibility source decl) fi sc.file then continue
    let some members := source.child decl "ItemList" | continue
    let some member := (source.nodes members).find? (fun m => source.kind m == "TypeItem" &&
      ((source.child m "Ident").map source.text == some name)) | continue
    let logicalParameters := (source.child member "Params").isNone &&
      (source.child member "Generics").isSome &&
      (genericsOf w fi member).all (·.kind == .logical)
    let given := (((pathSegs[1]?).bind (f.child · "GenericArgs")).map (fun a => (f.nodes a).size)).getD 0
    -- a member with no parameters takes no index terms; one with logical
    -- parameters takes one term for each (`.error` stands for the count)
    if indexed && (source.child member "Generics").isNone && (source.child member "Params").isNone then
      return some [.error]
    if ((source.child member "Generics").isSome || (source.child member "Params").isSome) &&
        !(logicalParameters && indexed) || (indexed && !logicalParameters) then return none
    if indexed && given != (genericsOf w fi member).size then return some [.error]
    let projection := Ty.assoc app.key name (app.receiver :: app.arguments.toList)
    if !candidates.contains projection then candidates := candidates ++ [projection]
  return some candidates

/-- Whether `d` is std's language item `name` (`mod.std.lang`). -/
def isLang (w : World) (d : RDef) (name : String) : Bool :=
  match d with
  | .item key => w.lang.get? name == some key
  | _ => false

def standardItem (w : World) (d : RDef) (module kind name : String) : Bool :=
  match d with
  | .item key => (w.locate key).any fun (fi, node) =>
    let tf := w.files[fi]!
    tf.standard && tf.src.dirs == [module] && tf.src.kind node == kind &&
      (tf.src.children node).any (fun child => tf.src.kind child == "Ident" && tf.src.text child == name)
  | _ => false

/-- A declared item with no value indices, `(index: T)`, after its name. -/
private def takesNoIndices (w : World) (declaration : RDef) : Bool := Id.run do
  let .item key := declaration | return false
  let some (fi, node) := w.locate key | return false
  return (w.files[fi]!.src.child node "Params").isNone

private def logicalStructIndices (w : World) (declaration : RDef) : Option Nat := do
  let .item key := declaration | none
  let (fi, node) ← w.locate key
  let f := w.files[fi]!.src
  if f.kind node != "StructItem" || !hasClass w fi node "Logical" then none else do
    let params ← f.child node "Params"
    return ((f.nodes params).filter (fun p => f.kind p == "Param")).size

/-- The associated type of std's `Model` (`M`), by the trait's key. -/
def modelMember (w : World) (key : String) : Option String := do
  let (fi, decl) ← w.locate key
  let f := w.files[fi]!.src
  let items ← f.child decl "ItemList"
  let m ← (f.nodes items).find? fun m => f.kind m == "TypeItem"
  return f.text (← f.child m "Ident")

def traitGenerics (w : World) (key : String) : Array Generic :=
  ((w.locate key).map fun (file, decl) => genericsOf w file decl).getD #[]

/-- The associated types a trait declares, by name. -/
def declaredAssociated (w : World) (key : String) : Array String := Id.run do
  let some (fi, decl) := w.locate key | return #[]
  let f := w.files[fi]!.src
  let members := ((f.child decl "ItemList").map f.nodes).getD #[]
  return (members.filter (f.kind · == "TypeItem")).filterMap fun m => (f.child m "Ident").map f.text

-- In an expression or variable handle the bare prelude name Any is an index,
-- distinct from the existential type constructor Any<|...| -> ...>.
def erasedCodeType (w : World) (tf : TFile) (decl : RDef) (args : Option Nat) : Option Ty := do
  let .item key := decl | none
  guard (some key == w.lang["macros.expr"]? || (args.isSome && some key == w.lang["macros.var"]?))
  if args.isSome then
    let #[arg] := argNodes tf.src args | none
    guard (tf.src.kind arg == "PathType")
    let (path, more) := segments tf.src arg
    let tok ← path.back?
    guard (more.isNone && tf.names[tok]? == some (.builtin "any" "Any"))
  let marker ← w.lang["macros.any"]?
  return .adt key [.adt marker []]

def erasedIndex (w : World) : Ty → Bool
  | .adt key [] => w.lang["macros.any"]? == some key
  | _ => false

def erasedHandle (w : World) : Ty → Bool
  | .adt key [x] => w.lang["macros.expr"]? == some key && erasedIndex w x
  | _ => false

/-- A closed type template depends only on declarations from its defining
file. The result marker is a language item. A local named Type grants no
authority to place a type in a signature. -/
def typeMarker (w : World) (tf : TFile) (n : Nat) : Bool := Id.run do
  let f := tf.src
  let some t := f.child n "PathType" | return false
  let (path, args) := segments f t
  let some tok := path.back? | return false
  let some (.item key) := tf.names[tok]? | return false
  return args.isNone && !f.has t "ValueArgs" && w.lang["macros.type"]? == some key

def typeEntry (w : World) (tf : TFile) (n : Nat) : Bool :=
  tf.src.kind n == "MacroItem" && ((tf.src.child n "Ret").any (typeMarker w tf))

private partial def closedType (tf : TFile) (n : Nat) : Bool := Id.run do
  let f := tf.src
  if f.kind n == "TupleType" then return (f.nodes n).all (closedType tf)
  if f.kind n != "PathType" || f.has n "ValueArgs" then return false
  let (#[tok], none) := segments f n | return false
  let some (.builtin "prim" _) := tf.names[tok]? | return false
  return true

/-- Recognize a quoted type and typed local forwarding. The latter must
return exactly the binding introduced by the let. -/
private def fixedQuote (tf : TFile) (n : Nat) (marker : Nat → Bool) : Option Nat := do
  let f := tf.src
  guard (f.kind n == "MacroItem" && (f.child n "Ret").any marker)
  guard (!["Attr", "Generics", "WhereClause", "Needs", "Gives"].any (f.has n ·))
  guard ((f.nodes (← f.child n "Params")).isEmpty)
  let body := f.nodes (← f.child n "Block")
  let finalStmt ← body.back?
  guard (f.kind finalStmt == "ExprStmt" && !f.has finalStmt "Semi")
  let quote ← match body with
    | #[s] => f.child s "TemplateExpr"
    | #[binding, tail] => do
      guard (f.kind binding == "LetStmt" && marker binding)
      let pat ← f.child binding "IdentPat"
      guard (!f.has pat "Mut" && !f.has binding "Mut")
      let name ← f.child pat "Ident"
      let path ← f.child tail "PathExpr"
      let (#[tok], none) := segments f path | none
      let .loc decl _ ← tf.names[tok]? | none
      guard (name == decl)
      f.child binding "TemplateExpr"
    | _ => none
  let #[target] := f.nodes quote | none
  return target

def fixedType (w : World) (fi n : Nat) : Option Nat := do
  let tf := w.files[fi]!
  let target ← fixedQuote tf n (typeMarker w tf)
  guard (closedType tf target)
  return target

private def fixedCallee (w : World) (tf : TFile) (n : Nat) : Option (Nat × Nat) := do
  let f := tf.src
  let call ← f.child n "BangExpr"
  let #[callee] := f.nodes call | none
  let (#[tok], none) := segments f callee | none
  let .item key ← tf.names[tok]? | none
  w.locate key

def placedType (w : World) (tf : TFile) (n : Nat) : Option (Nat × Nat) := do
  let (fi, decl) ← fixedCallee w tf n
  return (fi, ← fixedType w fi decl)

/-- The same placed pattern is used for coverage and for execution. -/
inductive BoolPattern where
  | wild
  | lit (value : Bool)
  deriving Inhabited, BEq

def BoolPattern.accepts : BoolPattern → Bool → Bool
  | .wild, _ => true
  | .lit b, x => x == b

theorem BoolPattern.complete (x : Bool) :
    ((BoolPattern.lit true).accepts x || (BoolPattern.lit false).accepts x) = true := by cases x <;> decide

theorem BoolPattern.disjoint (x : Bool) :
    ((BoolPattern.lit true).accepts x && (BoolPattern.lit false).accepts x) = false := by cases x <;> decide

def patMarker (w : World) (tf : TFile) (n : Nat) : Bool := Id.run do
  let f := tf.src
  let some t := f.child n "PathType" | return false
  let (path, some args) := segments f t | return false
  let some tok := path.back? | return false
  let some (.item key) := tf.names[tok]? | return false
  let #[arg] := f.nodes args | return false
  let (#[prim], none) := segments f arg | return false
  return !f.has t "ValueArgs" && w.lang["macros.pat"]? == some key &&
    tf.names[prim]? == some (.builtin "prim" "bool")

def patEntry (w : World) (tf : TFile) (n : Nat) : Bool :=
  tf.src.kind n == "MacroItem" && (tf.src.child n "Ret").any (patMarker w tf)

def fixedPat (w : World) (fi n : Nat) : Option BoolPattern := do
  let tf := w.files[fi]!
  let f := tf.src
  let target ← fixedQuote tf n (patMarker w tf)
  if f.kind target == "WildPat" then return .wild
  guard (f.kind target == "LitPat" && !f.has target "Minus")
  if f.has target "True" then return .lit true
  guard (f.has target "False")
  return .lit false

def placedPat (w : World) (tf : TFile) (n : Nat) : Option BoolPattern := do
  let (fi, decl) ← fixedCallee w tf n
  fixedPat w fi decl

/-- Read a written type with exact declaration-reading cycle keys. -/
partial def readTy (w : World) (sc : TyScope) (n : Nat) (busy : List String := []) : Ty :=
  let tf := w.files[sc.file]!
  let f := tf.src
  match f.kind n with
  | "NeverType" => .never
  | "MacroType" =>
    match placedType w tf n with
    | none => .error
    | some (fi, t) => readTy w {file := fi, generics := #[], selfTy := none} t busy
  | "PathType" =>
    let (names, generics) := segments f n
    let declaration := (names.back?.bind (fun tok => tf.names[tok]?)).getD .unresolved
    if let some code := erasedCodeType w tf declaration generics then code
    else if declaration == .builtin "any" "Any" then anyTy w { sc with someAt := .no } n busy
    else if declaration == .builtin "any" "Some" then someTy w sc n busy
    else if isLang w declaration "macros.some" then
      -- Same binder scope and alpha-equivalence as Any. The outer
      -- handle distinguishes static evidence from a runtime package.
      match declaration, anyTy w sc n busy with
      | .item key, payload@(.any ..) => .adt key [payload]
      | _, _ => .error
    else match f.child n "ValueArgs" with
      | some args =>
        -- a type without value indices takes its logical arguments
        -- between `<` and `>` (`types.param.index`)
        if takesNoIndices w declaration then .error
        else match logicalStructIndices w declaration with
        | some count => if (f.nodes args).size == count then pathTy w sc n busy else .error
        | none => .unknown
      | none => pathTy w sc n busy
  | "QualifiedType" => Id.run do
    let ts := (f.nodes n).filter (fun c => isType (f.kind c))
    let some receiver := ts[0]? | return .error
    let some traitPath := ts[1]? | return .error
    let some tok := (segments f traitPath).1.back? | return .error
    let some (.item key) := tf.names[tok]? | return .unknown
    let some (fi,decl) := w.locate key | return .unknown
    if w.kinds[key]? != some "TraitItem" then return .unknown
    let source := w.files[fi]!.src
    let some name := f.child n "Ident" | return .error
    let member := f.text name
    let members := ((source.child decl "ItemList").map source.nodes).getD #[]
    let some own := members.find? (fun m => source.kind m == "TypeItem" &&
      ((source.child m "Ident").map source.text) == some member) | return .unknown
    -- the member's own logical arguments are part of the type
    -- (`gen.assoc`); they are not compared, as the reference reads no terms
    let ownParameters := genericsOf w fi own
    let given := ((f.child n "GenericArgs").map f.nodes).getD #[]
    if (f.child n "ValueArgs").isSome || (source.child own "Params").isSome then return .unknown
    if ownParameters.any (·.kind == .type) || given.size != ownParameters.size then return .unknown
    let parameters := genericsIn source decl
    if parameters.any (fun p => p.kind != .type) then return .unknown
    let arguments := (argNodes f (segments f traitPath).2).toList
    if arguments.length != parameters.size then return .unknown
    return .assoc key member (readTy w sc receiver busy :: arguments.map (readTy w sc · busy))
  -- a named component `x: T` is a component of type `T`
  -- (`types.tuple.dependent`)
  -- `(T)` is a parenthesized type and `(T,)` a tuple of one
  | "TupleType" =>
    let part := fun c =>
      if f.kind c == "Param" then
        (((f.nodes c).find? (fun t => isType (f.kind t))).map (readTy w sc · busy)).getD .unknown
      else readTy w sc c busy
    let inner := f.unparenthesized n
    if inner != n then readTy w sc inner busy else .tuple ((f.nodes n).toList.map part)
  | "ArrayType" =>
    let parts := f.nodes n
    .array (readTy w sc parts[0]! busy) ((parts[1]?.map (constArg w sc)).getD .unknown)
  | "SliceType" => .slice (readTy w sc (f.nodes n)[0]! busy)
  -- `fn(P1, .., Pn) -> R needs(..) gives(..)` (`fn.pointer`): a parameter keeps its mode, and
  -- the result is `()` when it is not written
  | "FnType" => Id.run do
    -- no `Some` inside a function pointer type (`gen.some.position`)
    let sc := { sc with someAt := .no }
    let ext := f.has n "Extern"
    let mut params : List Ty := []
    let mut result : Ty := .tuple []
    let mut afterArrow := false
    for c in f.children n do
      let k := f.kind c
      if k == "Arrow" then afterArrow := true
      else if !isType k then pure ()
      else if afterArrow then
        -- `-> (r: u32)` is a `u32` with a name
        let only := match (f.nodes c).toList with
          | [p] => if f.kind p == "Param" then (f.nodes p).find? (isType <| f.kind ·) else none
          | _ => none
        result := readTy w sc (only.getD c) busy
      else if k == "RefType" then
        let inner := ((f.nodes c)[0]?).map (readTy w sc · busy) |>.getD .unknown
        params := params ++ [.lent inner (f.has c "Mut")]
      else params := params ++ [readTy w sc c busy]
    -- an entry keeps its mode, as a parameter does
    for (clause, gives) in [("Needs", false), ("Gives", true)] do
      let some c := f.child n clause | continue
      for e in (f.nodes c).filter (f.kind · == "ContractItem") do
        let some t := (f.nodes e).find? (fun c => isType (f.kind c)) | continue
        let ty := if f.kind t == "RefType" then
            Ty.lent (((f.nodes t)[0]?).map (readTy w sc · busy) |>.getD .unknown) (f.has t "Mut")
          else readTy w sc t busy
        params := params ++ [.entry ty gives]
    return .fnPtr params result ext
  -- a mode is not part of a type (`values.modes.syntax`)
  | "RefType" => .error
  -- the proposition is typed where the proof is checked
  | "ProofType" => .proof
  | "ArrowType" =>
    match (f.nodes n).toList.filter (fun c => isType (f.kind c)) with
    | a :: b :: _ => .arrow (readTy w sc a busy) (readTy w sc b busy)
    | _ => .unknown
  | _ => .unknown
where
  /-- `Some<|S: B, ..| -> Body>` (`gen.some.type`), read as `Any` is,
  where its position allows one (`gen.some.position`): a `someType` whose
  binders the position replaces, or, in a parameter's type, its body with
  each binder the type parameter its token declares (`gen.some.param`).
  A Some has type binders only. -/
  someTy (w : World) (sc : TyScope) (n : Nat) (busy : List String) : Ty :=
    match sc.someAt with
    | .no | .traitMethod => .error
    | at_ =>
      match anyTy w { sc with someAt := .no } n busy with
      | .any binders body =>
        if binders.any (fun b => match b with | .hiddenValue _ => true | _ => false) then .error
        else if at_ == .value then .someType binders body
        else
          let f := w.files[sc.file]!.src
          let params := (someBinderTokens f n).map fun t =>
            match sc.generics.findIdx? (·.decl == t) with
            | some p => Ty.param p
            | none => .unknown
          body.instantiate params
      | t => t
  /-- `Any<|S: B, ..| -> Body>` (`gen.any.type`): one type, whose binders
  are found by position and whose bounds are sorted, so that two trait
  value types equal up to renaming are one type. Name resolution has
  reported a malformed argument (`syntax.any.type`). -/
  anyTy (w : World) (sc : TyScope) (n : Nat) (busy : List String) : Ty := Id.run do
    let f := w.files[sc.file]!.src
    let some written := (segments f n).2 | return .unknown
    let found : Option Nat := match (f.nodes written).toList with
      | [one] => if f.kind one == "ClosureType" then some one else none
      | _ => none
    let some form := found | return .unknown
    let params := (f.nodes form).filter (f.kind · == "Param")
    let names := params.filterMap (f.child · "Ident")
    let afterArrow := (f.children form).toList.dropWhile (f.kind · != "Arrow")
    let some body := afterArrow.find? (fun c => isType (f.kind c)) | return .unknown
    if names.size != params.size || names.isEmpty then return .unknown
    let mut inner : Array (Nat × Option Ty) := names.map (·, none)
    let mut binders : Array Ty := #[]
    for i in [:params.size] do
      let here := { sc with binders := inner :: sc.binders }
      let h := hiddenTy w here params[i]! i busy
      inner := inner.set! i (names[i]!, some h)
      binders := binders.push h
    let bodyTy := readTy w { sc with binders := inner :: sc.binders } body busy
    for i in [:binders.size] do
      if let .hiddenValue _ := binders[i]! then continue
      let (outside, _, unknown) := bodyTy.occurrences 0 i
      -- a part this stage does not know may hold it
      if !outside && !unknown then return .error
    return .any binders.toList bodyTy
  /-- One binder of a trait value type, at position `i`: a `hidden` type
  with its sorted bound, or a `hiddenValue` when a bound is a logical
  type. -/
  hiddenTy (w : World) (sc : TyScope) (p i : Nat) (busy : List String) : Ty := Id.run do
    let tf := w.files[sc.file]!
    let f := tf.src
    let nodes : Array Nat := match f.child p "Bounds" with
      | some bs => (f.nodes bs).filter (f.kind · == "Bound")
      | none => #[p]
    let mut flags := 0
    for b in nodes do
      let some path := f.child b "PathType" | continue
      let d := ((segments f path).1.back?.bind (tf.names[·]?)).getD .unresolved
      if logicalStdDef d || logicalBound w d (w.kinds.size + 1) then
        return .hiddenValue (readTy w sc path busy)
      match d with
      | .builtin _ "Copy" | .planned _ "Copy" => flags := flags ||| hiddenCopy
      | .builtin _ "Discard" | .planned _ "Discard" =>
        if f.has b "Question" then flags := flags ||| hiddenLinear
      | .builtin _ "Send" | .planned _ "Send" =>
        if f.has b "Question" then flags := flags ||| hiddenLocal
      | .builtin _ "Logical" | .planned _ "Logical" => flags := flags ||| hiddenLogical
      | _ => pure ()
    let receiver := Ty.bound 0 i
    let mut traits : Array (String × List Ty) := #[]
    let mut fixed : Array ((Nat × Nat) × Nat × Ty) := #[]
    for b in nodes do
      let some path := f.child b "PathType" | continue
      let (segs, args) := segments f path
      let some (.item key) := (segs.back?.bind (tf.names[·]?)) | continue
      if w.kinds[key]? != some "TraitItem" then continue
      let parameters := traitGenerics w key
      let mut arguments : Array Ty := (argNodes f args).mapIdx fun k a =>
        if (parameters[k]?).any (·.kind == .logical) then
          match (segments f a).1.back?.bind (tf.names[·]?) with
          | some (.loc d "binder") => match sc.binder d with
            | some (depth, j, _) => .bound depth j
            | none => .unknown
          | some (.loc d "generic") =>
            match sc.generics.findIdx? (fun g => g.decl == d && g.kind == .logical) with
            | some j => .param j
            | none => .unknown
          | _ => .unknown
        else readTy w sc a busy
      if let some (fi, _) := w.locate key then
        let selfParam : Generic := {decl := w.files[fi]!.src.elems.size, name := "Self", kind := .type, maybeLocal := traitLocal w key}
        let scope : TyScope := {file := fi, generics := #[selfParam] ++ parameters, selfTy := some (.param 0)}
        for k in [arguments.size:parameters.size] do
          let t := match parameters[k]!.default, parameters[k]!.kind with
            | some d, .type => (readTy w scope d).subst (#[receiver] ++ arguments)
            | _, _ => .unknown
          arguments := arguments.push t
      traits := traits.push (key, arguments.toList)
      -- each binding `N = U` fixes one associated type of the trait, once
      let some written := args | continue
      let declared := declaredAssociated w key
      let mut seen : Array String := #[]
      for c in f.nodes written do
        if f.kind c != "TypeBinding" then continue
        let some name := (f.child c "Ident").map f.text | continue
        let some at_ := declared.findIdx? (· == name) | continue
        if seen.contains name then continue
        seen := seen.push name
        let value := match (f.nodes c).find? (fun t => isType (f.kind t)) with
          | some t => readTy w sc t busy
          | none => .unknown
        let projection := Ty.assoc key name (receiver :: arguments.toList)
        fixed := fixed.push (w.order key, at_, .equal projection value)
    let sorted := stableSort (fun (a : String × List Ty) b => pairLt (w.order a.1) (w.order b.1)) traits.toList
    -- one trait, two times, is reported where the type is checked
    let unique := sorted.foldl (fun acc t => if acc.any (·.1 == t.1) then acc else acc ++ [t]) []
    let equalities := stableSort (fun (a : (Nat × Nat) × Nat × Ty) b =>
      pairLt a.1 b.1 || (a.1 == b.1 && a.2.1 < b.2.1)) fixed.toList
    return .hidden (unique.map (fun (k, as) => Ty.trait k as) ++ equalities.map (·.2.2)) flags
  /-- The arguments of a reference, with the missing trailing ones taken
  from the parameters' defaults, each read where it is declared with the
  earlier arguments in place (`gen.param.default.type`). -/
  withDefaults (w : World) (fi : Nat) (gens : Array Generic) (args : List Ty)
      (busy : List String) : List Ty := Id.run do
    let mut out := (args.take gens.size).toArray
    for i in [out.size:gens.size] do
      let g := gens[i]!
      let t := match g.default, g.kind with
        | some d, .type => (readTy w { file := fi, generics := gens, selfTy := none } d busy).subst out
        | some d, .const => (constArg w { file := fi, generics := gens, selfTy := none } d).subst out
        -- left out with no default: the type is in error, which is reported
        | _, _ => .error
      out := out.push t
    return out.toList
  /-- The arguments that `gargs` writes for the parameters `params`. -/
  writtenArgs (w : World) (sc : TyScope) (params : Array Generic) (gargs : Option Nat)
      (busy : List String) : List Ty :=
    let tf := w.files[sc.file]!
    let f := tf.src
    -- a type argument; a constant one is not a type this stage follows
    let arg (a : Nat) : Ty :=
      if isType (f.kind a) then
        match f.kind a, (segments f a).1.back? with
        | "PathType", some t => match tf.names[t]? with
          | some (.loc d "generic") =>
            if (sc.generics.find? (·.decl == d)).any (·.kind matches .const | .other) then .unknown
            else readTy w sc a busy
          | _ => readTy w sc a busy
        | _, _ => readTy w sc a busy
      else .unknown
    match gargs with
      | some g =>
        (f.nodes g).toList.mapIdx fun i node =>
          if params[i]?.any (·.kind == .const) then constArg w sc node
          else if params[i]?.any (·.kind == .logical) && f.kind node == "PathType" then
            match (segments f node).1.back?.bind (tf.names[·]?) with
            | some (.item k) => if logicalConstant w k then .indexConst k else arg node
            | _ => (((countParameter w sc node).filter (sc.generics[·]!.kind == .const)).map
                Ty.param).getD (arg node)
          else arg node
      | none => []
  /-- The struct, enum or union `key` at the arguments that `gargs` writes. -/
  adtTy (w : World) (sc : TyScope) (key : String) (gargs : Option Nat) (busy : List String) : Ty :=
    match w.adts[key]? with
    | some a =>
      .adt key (withDefaults w a.file a.generics (writtenArgs w sc a.generics gargs busy) busy)
    | none => .error
  pathTy (w : World) (sc : TyScope) (n : Nat) (busy : List String) : Ty :=
    let tf := w.files[sc.file]!
    let f := tf.src
    let (segs, gargs) := segments f n
    match segs.back? with
    | none => .error
    | some last =>
      let params := (tf.names[last]?.bind fun
        | .item key => w.adts[key]?.map (·.generics)
        | _ => none).getD #[]
      let args := writtenArgs w sc params gargs busy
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
      | .builtin "mem" "Static" => .static ((fit 1).head!)
      | .builtin "logical" "Nat" => .nat
      | .builtin "logical" "Int" => .logicInt
      | .builtin "logical" "Prop" => .prop
      | .builtin "logical" "Snap" => snapOf w sc.file sc.generics ((fit 1).head!)
      | .builtin _ _ => .unknown
      -- `ModelOf<T>`, which std is still to declare as `<T as Model>::M`
      | .planned "logical" "ModelOf" => match args, w.lang.get? "model" with
        | [a], some key => match modelMember w key with
          | some m => .assoc key m [a]
          | none => .unknown
        | _, _ => .unknown
      | .planned _ _ => .unknown
      | .loc _ "associated" | .member =>
        let query := s!"short:{sc.file}:{n}"
        if busy.contains query then .unknown else
          match shortAssociatedCandidates w sc n (readTy w · · (query :: busy)) with
          | some [t] => t
          | some _ => .error
          | none => .unknown
      | .selfType => sc.selfTy.getD .error
      | .loc d "generic" | .loc d "hidden" =>
        match sc.generics.findIdx? (·.decl == d) with
        | some i => if sc.generics[i]!.kind matches .const | .other then .unknown else .param i
        | none => .unknown
      -- a binder of a trait value type around (`gen.any.type`)
      | .loc d "binder" =>
        match sc.binder d with
        | some (depth, i, _) => .bound depth i
        -- a binder of a parameter's `Some`, in its own bound, is a type
        -- parameter of the function (`gen.some.param`)
        | none => match sc.generics.findIdx? (·.decl == d) with
          | some i => .param i
          | none => .unknown
      | .item key =>
        match w.adts[key]? with
        | some _ => adtTy w sc key gargs busy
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
                  let given := writtenArgs w sc gens gargs busy
                  inner.subst ((List.range gens.size).map (given.getD · .unknown)).toArray
          | _ => .error
      | .unresolved => .error
      | _ => .unknown

/-- Whether the alias `key` stands for a trait value type, through other
aliases. -/
def traitValueAlias (w : World) (key : String) : Nat → Bool
  | 0 => false
  | fuel + 1 => Id.run do
    if w.kinds[key]? != some "TypeItem" then return false
    let some (fi, node) := w.locate key | return false
    let tf := w.files[fi]!
    let f := tf.src
    let some target := (f.nodes node).find? (fun c =>
      !["Generics", "Vis", "Attr", "Bounds"].contains (f.kind c)) | return false
    if f.kind target != "PathType" then return false
    match (segments f target).1.back?.bind (tf.names[·]?) with
    | some (.builtin "any" "Any") => return true
    | some (.item next) => return traitValueAlias w next fuel
    | _ => return false

/-- The form `|S: B, ..| -> Body` of a written `Any<..>`. -/
def anyFormOf (w : World) (fi n : Nat) : Option Nat := do
  let tf := w.files[fi]!
  let f := tf.src
  guard (f.kind n == "PathType")
  let last ← (segments f n).1.back?
  let d ← tf.names[last]?
  guard (d == .builtin "any" "Any" || isLang w d "macros.some")
  let written ← (segments f n).2
  let [form] := (f.nodes written).toList | none
  guard (f.kind form == "ClosureType")
  return form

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
  if f.kind n == "PathSeg" then
    if let some tok := f.child n "Ident" then
      if let some (.item key) := tf.names[tok]? then
        if let some a := w.adts[key]? then
          for (node,i) in (argNodes f (f.child n "GenericArgs")).toList.zipIdx do
            if a.generics[i]?.any (·.kind == .const) then continue
            if a.generics[i]?.any (·.kind == .logical) && f.kind node == "PathType" then
              if let some (.item k) := (segments f node).1.back?.bind (tf.names[·]?) then
                if logicalConstant w k then continue
            if isType (f.kind node) then out := out ++ notTypes w fi node
          return out
  for c in f.nodes n do
    if f.kind c == "GenericArgs" || isType (f.kind c) || f.kind c == "PathSeg" then
      out := out ++ notTypes w fi c
  return out

/-- The errors of a written type: a name that is not a type (`P0209`), and
a type given the wrong number of arguments (`P0201`). -/
partial def typeErrors (w : World) (fi : Nat) (n : Nat) (scope : Option TyScope := none) : Array (String × Nat) := Id.run do
  let tf := w.files[fi]!
  let f := tf.src
  let mut out := (notTypes w fi n).map ("P0209", ·)
  let count (scope : Option TyScope) (n : Nat) :=
    countError w fi n scope ++ (measured w fi n).flatMap (typeErrors w fi · scope)
  let rec walk (scope : Option TyScope) (n : Nat) : Array (String × Nat) := Id.run do
    let mut acc := #[]
    if f.kind n == "MacroType" && (placedType w tf n).isNone then
      return #[("P0272", f.line n)]
    if f.kind n == "PathType" then
      let (segs, gargs) := segments f n
      if let some last := segs.back? then
        if let some sc := scope then
          let associated := match tf.names[last]? with
            | some (.loc _ "associated") | some .member => true
            | _ => false
          if associated then
            if let some candidates := shortAssociatedCandidates w sc n (readTy w · ·) then
              if candidates == [.error] then
                let pathSegs := (f.nodes n).filter (f.kind · == "PathSeg")
                acc := acc.push ("P0201", ((pathSegs[1]?).bind (f.child · "GenericArgs")).getD last)
              else if candidates.length != 1 then
                acc := acc.push (if candidates.isEmpty then "P0203" else "P0219",last)
        if let some (.item key) := tf.names[last]? then
          -- value indices on a declaration without them: the one error
          let noIndices := (f.child n "ValueArgs").isSome && takesNoIndices w (.item key)
          if noIndices then acc := acc.push ("P0201", n)
          if let some a := (if noIndices then none else w.adts[key]?) then
            let given := match gargs with
              | some g => (f.nodes g).size
              | none => 0
            let required := (a.generics.filter (·.default.isNone)).size
            let omitted := gargs.isNone && (erasedCodeType w tf (.item key) gargs).isSome
            if !omitted && (given > a.generics.size || given < required) then acc := acc.push ("P0201", n)
            for (g, node) in a.generics.zip (argNodes f gargs) do
              if g.kind == .const then acc := acc ++ count scope node
          if let (some arguments, some count) := (f.child n "ValueArgs", logicalStructIndices w (.item key)) then
            if (f.nodes arguments).size != count then acc := acc.push ("P0201", n)
    if f.kind n == "ArrayType" then
      if let some len := (f.nodes n)[1]? then acc := acc ++ count scope len
    -- inside a trait value type, its binders are in scope
    if let some form := anyFormOf w fi n then
      let params := (f.nodes form).filter (f.kind · == "Param")
      let names := params.filterMap (f.child · "Ident")
      let inner := if names.size != params.size then scope else scope.map fun sc => Id.run do
        let mut binders : Array (Nat × Option Ty) := names.map (·, none)
        for i in [:params.size] do
          let h := readTy.hiddenTy w { sc with binders := binders :: sc.binders } params[i]! i []
          binders := binders.set! i (names[i]!, some h)
        return { sc with binders := binders :: sc.binders }
      -- each trait once in a bound, each binder in the body outside a
      -- projection (`gen.any.type`)
      if let some sc := inner then
        for p in params do
          let keys := (((f.child p "Bounds").map f.nodes).getD #[]).filterMap fun b => do
            let path ← f.child b "PathType"
            let .item key ← (segments f path).1.back?.bind (tf.names[·]?) | none
            guard (w.kinds[key]? == some "TraitItem")
            return key
          if keys.toList.any (fun k => keys.toList.count k > 1) then acc := acc.push ("P0254", p)
        let afterArrow := (f.children form).toList.dropWhile (f.kind · != "Arrow")
        if let some body := afterArrow.find? (fun c => isType (f.kind c)) then
          let bodyTy := readTy w sc body
          let binders := (sc.binders.head?.getD #[])
          for i in [:binders.size] do
            if let some (.hiddenValue _) := binders[i]!.2 then continue
            let (outside, _, unknown) := bodyTy.occurrences 0 i
            if !outside && !unknown then
              acc := acc.push ("P0254", body)
              break
      for p in params do
        for b in ((f.child p "Bounds").map f.nodes).getD #[] do
          for t in f.nodes b do
            if isType (f.kind t) then acc := acc ++ walk inner t
      for c in f.nodes form do
        if isType (f.kind c) then acc := acc ++ walk inner c
      return acc
    for c in f.nodes n do
      if f.kind c == "GenericArgs" || isType (f.kind c) || f.kind c == "PathSeg" then
        acc := acc ++ walk scope c
    return acc
  out := out ++ walk scope n
  return out

/-- The errors of a written const argument, also in the types that it asks the
size of. -/
def countErrors (w : World) (fi n : Nat) (scope : Option TyScope) : Array (String × Nat) :=
  countError w fi n scope ++ (measured w fi n).flatMap (typeErrors w fi · scope)

/-- Explicit coverage boundary for short forms whose relevant candidates this
reference cannot yet represent. `unknown` must not masquerade as success. -/
def unsupportedShortAssociated (w : World) (sc : TyScope) (root : Nat) : Bool :=
  let tf := w.files[sc.file]!
  let f := tf.src
  (List.range (f.elems[root]!.next - root)).any fun offset =>
    let n := root + offset
    f.kind n == "PathType" && match (segments f n).1.back?.bind (fun tok => tf.names[tok]?) with
      | some (.loc _ "associated") | some .member =>
        (shortAssociatedCandidates w sc n (readTy w · ·)).isNone
      | _ => false

partial def hasInvalidAssociated (w : World) : Ty → Bool
  | .assoc key _ args => w.invalidAssociated.any (·.contains key) || args.any (hasInvalidAssociated w)
  | .adt _ args | .tuple args => args.any (hasInvalidAssociated w)
  | .ptr t | .static t | .snap t | .slice t | .array t _ => hasInvalidAssociated w t
  | .arrow a b => hasInvalidAssociated w a || hasInvalidAssociated w b
  | _ => false

def readTraitArgument (w : World) (sc : TyScope) (parameter : Option Generic) (node : Nat) : Ty :=
  if parameter.any (·.kind == .const) then constArg w sc node else
  if parameter.any (·.kind == .logical) then Id.run do
    let tf := w.files[sc.file]!
    let some token := (segments tf.src node).1.back? | return .unknown
    let some (.loc binder "generic") := tf.names[token]? | return .unknown
    let some index := sc.generics.findIdx? (fun g => g.decl == binder && g.kind == .logical)
      | return .unknown
    return .param index
  else readTy w sc node

/-- The arguments of a written trait reference, the missing trailing ones
taken from the trait's defaults with `receiver` for `Self`
(`gen.param.default.type`). -/
def readTraitArguments (w : World) (sc : TyScope) (key : String) (nodes : Array Nat)
    (receiver : Ty) : Array Ty := Id.run do
  let parameters := traitGenerics w key
  let mut out := nodes.mapIdx fun i n => readTraitArgument w sc parameters[i]? n
  let some (fi, _) := w.locate key | return out
  let selfParam : Generic := {decl := w.files[fi]!.src.elems.size, name := "Self", kind := .type, maybeLocal := traitLocal w key}
  let scope : TyScope := {file := fi, generics := #[selfParam] ++ parameters, selfTy := some (.param 0)}
  for i in [out.size:parameters.size] do
    let t := match parameters[i]!.default, parameters[i]!.kind with
      | some d, .type => (readTy w scope d).subst (#[receiver] ++ out)
      | _, _ => .unknown
    out := out.push t
  return out

/-- A parameter's mode and type. -/
def modeTy (w : World) (sc : TyScope) (n : Nat) : Mode × Ty :=
  let f := w.files[sc.file]!.src
  if f.kind n == "RefType" then
    let m := if f.has n "Mut" then Mode.mut else .shr
    (m, readTy w sc (f.nodes n)[0]!)
  else (.val, readTy w sc n)

/-- A contract entry of type `()`, by value or borrowed (`fn.contract.unit`):
its mode, or none for any other entry. -/
def unitNeed (f : SFile) (entry : Nat) : Option Mode := do
  let reference := f.child entry "RefType"
  let tuple ← f.child (reference.getD entry) "TupleType"
  let tuple := f.unparenthesized tuple
  if f.kind tuple != "TupleType" || !(f.nodes tuple).isEmpty then none
  return match reference with
    | some r => if f.has r "Mut" then .mut else .shr
    | none => .val

/-! ## Signatures -/

def adtKinds : List String := ["StructItem", "EnumItem", "UnionItem"]

/-- Whether a declaration's class list says `Copy`. -/
def declaresCopy (w : World) (fi n : Nat) : Bool := hasClass w fi n "Copy"

def collectAdt (w : World) (fi : Nat) (n : Nat) (imported : Bool := false) : Adt := Id.run do
  let tf := w.files[fi]!
  let f := tf.src
  let gens := genericsOf w fi n
  let selfTy := Ty.adt (keyOf tf n) ((List.range gens.size).map Ty.param)
  let sc : TyScope := { file := fi, generics := gens, selfTy := some selfTy }
  let mut indices := #[]
  if f.isPermRecord n then
    if let some ps := f.child n "Params" then
      for p in f.nodes ps do
        if f.kind p != "Param" then continue
        let some token := f.child p "Ident" | continue
        let some t := (f.nodes p).find? (fun c => isType (f.kind c)) | continue
        indices := indices.push (token, readTy w sc t)
  let mut fields := #[]
  if let some l := f.child n "FieldList" then
    for fl in f.nodes l do
      if f.kind fl != "Field" then continue
      let some tok := f.child fl "Ident" | continue
      let some t := (f.nodes fl).find? (fun c => isType (f.kind c)) | continue
      let specVis : Option Nat := do
        let (si,d) ← w.structSpecs[(fi,n)]?
        let spec := w.files[si]!.src
        let list ← spec.child d "FieldList"
        let field ← (spec.nodes list).find? fun j =>
          spec.kind j == "Field" && (spec.child j "Ident").map spec.text == some (f.text tok)
        return visibility spec field
      fields := fields.push { vis := specVis.getD (visibility f fl), name := f.text tok, ty := readTy w sc t, logical := logicalTy w fi t }
  if let some l := f.child n "TupleFieldList" then
    for fl in f.nodes l do
      if f.kind fl != "TupleField" then continue
      let some t := (f.nodes fl).find? (fun c => isType (f.kind c)) | continue
      fields := fields.push { vis := visibility f fl, name := toString fields.size, ty := readTy w sc t, logical := logicalTy w fi t }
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
           indices, fields, variants, copy := declaresCopy w fi n,
           tuple := (f.child n "TupleFieldList").isSome, imported,
           foreignObject := imported && f.kind n == "StructItem" &&
             (fields.isEmpty || fields.any (·.describes)),
           tied := imported && f.kind n == "StructItem" &&
             (fields.isEmpty || fields.any (·.describes)) && (f.child n "TrustedNote").isNone }

/-- Resolve ordinary trait requirements in the declaration's own scope.
Logical index and associated constraints remain explicitly separate work. -/
def boundsOf (w : World) (sc : TyScope) : Array TraitApplication := Id.run do
  let tf := w.files[sc.file]!
  let f := tf.src
  let mut out := #[]
  for i in [:sc.generics.size] do
    let g := sc.generics[i]!
    for b in g.boundNodes do
      let some path := f.child b "PathType" | continue
      let (names, args) := segments f path
      let some name := names.back? | continue
      let some (.item key) := tf.names[name]? | continue
      if w.kinds[key]? != some "TraitItem" then continue
      let arguments := readTraitArguments w sc key (argNodes f args) (.param i)
      out := out.push { key, receiver := .param i, arguments }
  return out

/-- The trait a written bound requires of `receiver`, if it names one. -/
def boundApplication (w : World) (sc : TyScope) (receiver : Ty) (b : Nat) : Option TraitApplication := do
  let tf := w.files[sc.file]!
  let f := tf.src
  let path ← f.child b "PathType"
  let (names, args) := segments f path
  let name ← names.back?
  let some (.item key) := tf.names[name]? | none
  guard (w.kinds[key]? == some "TraitItem")
  return { key, receiver, arguments := readTraitArguments w sc key (argNodes f args) receiver }

/-- The type parameters a type names. -/
partial def parameterNames : Ty → List Nat
  | .param i => [i]
  | .tuple ts | .adt _ ts | .assoc _ _ ts => ts.flatMap parameterNames
  | .array e _ | .slice e | .ptr e | .static e | .snap e | .lent e _ => parameterNames e
  | .arrow a b => parameterNames a ++ parameterNames b
  | .fnPtr ps r _ => ps.flatMap parameterNames ++ parameterNames r
  | _ => []

/-- The trait bounds of a declaration: its generic parameters' bounds, then
the predicates of its `where` clause, whatever their receiver
(`gen.trait.assoc-bound`). -/
def declarationBounds (w : World) (sc : TyScope) (decl : Nat) : Array TraitApplication := Id.run do
  let f := w.files[sc.file]!.src
  let mut out := boundsOf w sc
  for p in ((f.child decl "WhereClause").map f.nodes).getD #[] do
    if f.kind p != "WherePred" then continue
    let some r := (f.nodes p).find? (fun c => isType (f.kind c)) | continue
    let receiver := readTy w sc r
    for b in ((f.child p "Bounds").map f.nodes).getD #[] do
      if f.kind b != "Bound" then continue
      if let some a := boundApplication w sc receiver b then out := out.push a
  return out

/-- Both Drop checks use the resolved language item (values.drop.trait). -/
def namesDrop (w : World) (fi tok : Nat) : Bool :=
  w.files[fi]!.names[tok]?.any (fun d => isLang w d "drop")

/-- What a trait requires of `Self`: its parameters' bounds, its `where`
clause and its supertraits, in the scope of `Self` then its parameters. -/
def traitRequirements (w : World) (key : String) : Array TraitApplication := Id.run do
  let some (fi, decl) := w.locate key | return #[]
  let gs := genericsOf w fi decl
  let selfParam : Generic := {decl := w.files[fi]!.src.elems.size, name := "Self", kind := .type, maybeLocal := traitLocal w key}
  let selfApp : TraitApplication :=
    {key, receiver := .param 0, arguments := (Array.range gs.size).map (fun i => .param (i+1))}
  let sc : TyScope := {file := fi, generics := #[selfParam] ++ gs, selfTy := some (.param 0),
                       traitContext := some selfApp}
  let f := w.files[fi]!.src
  let mut out := declarationBounds w sc decl
  for b in ((f.child decl "Bounds").map f.nodes).getD #[] do
    if f.kind b != "Bound" then continue
    if let some a := boundApplication w sc (.param 0) b then out := out.push a
  return out


/-- What a written bound's bindings `Tr<N = U>` fix: the projection of each
associated type of the trait they name, at `receiver` and the bound's
arguments, the first binding of each name. -/
def boundEqualities (w : World) (sc : TyScope) (receiver : Ty) (b : Nat) : Array Equality := Id.run do
  let f := w.files[sc.file]!.src
  let some app := boundApplication w sc receiver b | return #[]
  let some path := f.child b "PathType" | return #[]
  let some args := (segments f path).2 | return #[]
  let declared := declaredAssociated w app.key
  let mut names : Array String := #[]
  let mut out : Array Equality := #[]
  for c in f.nodes args do
    if f.kind c != "TypeBinding" then continue
    let some name := (f.child c "Ident").map f.text | continue
    if !declared.contains name || names.contains name then continue
    names := names.push name
    let value := match (f.nodes c).find? (fun t => isType (f.kind t)) with
      | some t => readTy w sc t
      | none => .unknown
    out := out.push {projection := .assoc app.key name (app.receiver :: app.arguments.toList),
                     value, file := sc.file, node := c}
  return out

/-- What the bindings of a declaration's bounds fix, in the order of
`declarationBounds`. -/
def declarationEqualities (w : World) (sc : TyScope) (decl : Nat) : Array Equality := Id.run do
  let f := w.files[sc.file]!.src
  let mut out := #[]
  for i in [:sc.generics.size] do
    for b in sc.generics[i]!.boundNodes do
      out := out ++ boundEqualities w sc (.param i) b
  for p in ((f.child decl "WhereClause").map f.nodes).getD #[] do
    if f.kind p != "WherePred" then continue
    let some r := (f.nodes p).find? (fun c => isType (f.kind c)) | continue
    let receiver := readTy w sc r
    for b in ((f.child p "Bounds").map f.nodes).getD #[] do
      if f.kind b != "Bound" then continue
      out := out ++ boundEqualities w sc receiver b
  return out

/-- What a trait's bounds fix, its supertraits' included, in the scope of
`Self` then the trait's parameters. -/
def traitDeclEqualities (w : World) (sc : TyScope) (decl : Nat) : Array Equality := Id.run do
  let f := w.files[sc.file]!.src
  let mut out := declarationEqualities w sc decl
  for b in ((f.child decl "Bounds").map f.nodes).getD #[] do
    if f.kind b != "Bound" then continue
    out := out ++ boundEqualities w sc (.param 0) b
  return out

/-- The bounds of a trait's associated types, in the scope of `Self` then the
trait's parameters, each with what it fixes, as
`type Part: Source<Item = Self::Item>` (`gen.assoc`). -/
def associatedBindings (w : World) (key : String) (sc : TyScope) (decl : Nat) :
    Array (TraitApplication × Array Equality) := Id.run do
  let f := w.files[sc.file]!.src
  let parts := (List.range sc.generics.size).map Ty.param
  let mut out := #[]
  for m in ((f.child decl "ItemList").map f.nodes).getD #[] do
    if f.kind m != "TypeItem" then continue
    let some name := (f.child m "Ident").map f.text | continue
    let receiver := Ty.assoc key name parts
    for b in ((f.child m "Bounds").map f.nodes).getD #[] do
      if f.kind b != "Bound" then continue
      if let some a := boundApplication w sc receiver b then
        out := out.push (a, boundEqualities w sc receiver b)
  return out

/-- `t` with each projection an equality fixes replaced by what it is fixed
to, a projection whose parts were fixed tried again. -/
partial def equalitiesApplied (eqs : Array Equality) (t : Ty) : Ty :=
  if eqs.isEmpty then t else
  match eqs.find? (·.projection == t) with
  | some e => equalitiesApplied eqs e.value
  | none =>
    let go := equalitiesApplied eqs
    match t with
    | .assoc k m ts =>
      let out := Ty.assoc k m (ts.map go)
      if out != t then go out else out
    | .tuple ts => .tuple (ts.map go)
    | .adt n ts => .adt n (ts.map go)
    | .array e n => .array (go e) n
    | .slice e => .slice (go e)
    | .ptr e => .ptr (go e)
    | .static e => .static (go e)
    | .snap e => .snap (go e)
    | .arrow a b => .arrow (go a) (go b)
    | t => t

/-- Call evidence does not depend on the value indices of an impl when
a static method mentions none of them. Only recognize a direct trailing
sequence, so every type parameter keeps its declaration position. -/
private def unusedReceiverIndices (tf : TFile) (owner : Option Nat) (m : Nat)
    (gens : Array Generic) : Nat := Id.run do
  let f := tf.src
  let some head := owner | return 0
  let some indices := f.child head "ValueArgs" | return 0
  let args := f.nodes indices
  if args.size > gens.size || (f.child m "Generics").isSome ||
      ((f.child m "Params").bind (fun p => f.child p "SelfParam")).isSome then return 0
  for (idx, g) in args.zip (gens.extract (gens.size - args.size) gens.size) do
    if f.kind idx != "PathExpr" then return 0
    let (path, arguments) := segments f idx
    if arguments.isSome || path.size != 1 || tf.names[path[0]!]? != some (.loc g.decl "generic") then return 0
    for i in [m:f.elems[m]!.next] do
      if tf.names[i]? == some (.loc g.decl "generic") || f.kind i == "SelfUpper" then return 0
  return args.size

/-- A constant of a logical type (`const.logical`): a logic fn with no
parameters. -/
def constantFn (f : SFile) (fi n : Nat) (generics : Array Generic) (ty : Ty) : FnSig :=
  let name := (f.child n "Ident").map f.text |>.getD ""
  { vis := visibility f n, visFile := fi, name, file := fi, node := n, generics,
    receiver := none, params := #[], ret := ty, retMode := .val, logic := true, owner := none }

/-- Read the predicate inside a macro result separately from the
declaration's bounds. A helper passes the indexed type to its caller. -/
private def implementationResult (w : World) (sc : TyScope) (n : Nat) :
    Option (Ty × TraitApplication) := do
  let tf := w.files[sc.file]!
  let f := tf.src
  guard (f.kind n == "MacroItem" || f.kind n == "FnItem")
  let ret ← f.child n "Ret"
  let path ← f.child ret "PathType"
  let (names, args) := segments f path
  let .item key ← tf.names[← names.back?]? | none
  guard (w.lang["macros.impl"]? == some key)
  let #[pred] := f.nodes (← args) | none
  guard (f.kind pred == "WherePred")
  let subject ← f.child pred "PathType"
  let receiver := readTy w sc subject
  let #[b] := f.nodes (← f.child pred "Bounds") | none
  guard (!f.has b "Question")
  let traitPath ← f.child b "PathType"
  guard ((segments f traitPath).2.isNone && !f.has traitPath "ValueArgs")
  let output ← boundApplication w sc receiver b
  return (.adt key [receiver, .trait output.key []], output)

/-- The type parameters the `Some` types in a function's parameters make
(`gen.some.param`), after its written ones: each binder of each, in the
order written. -/
def someParamGenerics (tf : TFile) (decl : Nat) : Array Generic := Id.run do
  let f := tf.src
  let mut out := #[]
  let some ps := f.child decl "Params" | return #[]
  for p in f.nodes ps do
    if f.kind p != "Param" then continue
    for some_ in writtenSomes tf p do
      for form in (argNodes f (segments f some_).2).filter (f.kind · == "ClosureType") do
        for binder in (f.nodes form).filter (f.kind · == "Param") do
          let some tok := f.child binder "Ident" | continue
          -- a binder with one bound has it in place (`|S: Show|`)
          let boundNodes := match f.child binder "Bounds" with
            | some bs => (f.nodes bs).filter (f.kind · == "Bound")
            | none => if (f.child binder "PathType").isSome then #[binder] else #[]
          out := out.push { decl := tok, name := f.text tok, kind := .type, boundNodes }
  return out

/-- `t` with each `someType` in it replaced by its body, each binder an
opaque type of function `key` at `args`, numbered on from `out`'s size;
`out` gets each binder's entries, in terms of its opaque type, and flags,
`somes` each `someType` (`gen.some.result`). -/
partial def hideResult (key : String) (args : List Ty) (t : Ty)
    (out : Array (List Ty × Nat)) (somes : Array Ty) : Ty × Array (List Ty × Nat) × Array Ty :=
  match t with
  | .someType binders body => Id.run do
    let first := out.size
    let opened := ((List.range binders.length).map fun k => Ty.opaqueTy key (first + k) args).toArray
    let mut out := out
    for b in binders do
      match b with
      | .hidden entries flags => out := out.push (entries.map (·.instantiate opened), flags)
      | _ => out := out.push ([], 0)
    return (body.instantiate opened, out, somes.push t)
  | .tuple ts => let (ts, o, s) := each ts out somes; (.tuple ts, o, s)
  | .adt k ts => let (ts, o, s) := each ts out somes; (.adt k ts, o, s)
  | .assoc k m ts => let (ts, o, s) := each ts out somes; (.assoc k m ts, o, s)
  | .array e n => let (e, o, s) := hideResult key args e out somes; (.array e n, o, s)
  | .slice e => let (e, o, s) := hideResult key args e out somes; (.slice e, o, s)
  | t => (t, out, somes)
where
  each (ts : List Ty) (out : Array (List Ty × Nat)) (somes : Array Ty) : List Ty × Array (List Ty × Nat) × Array Ty :=
    ts.foldl (fun (acc, o, s) t => let (t, o, s) := hideResult key args t o s; (acc ++ [t], o, s)) ([], out, somes)

def collectFn (w : World) (fi : Nat) (n : Nat) (outer : Array Generic) (owner : Option Ty) (traitContext : Option TraitApplication := none) : FnSig :=
  Id.run do
  let f := w.files[fi]!.src
  let tf := w.files[fi]!
  let mut gens := outer ++ genericsOf w fi n
  -- A constraint on a binder in a method's where clause refines
  -- that binder for the body, including inherited Self and class bounds.
  let context : TyScope := {file := fi, generics := gens, selfTy := owner, traitContext}
  for pred in ((f.child n "WhereClause").map f.nodes).getD #[] do
    let some subject := (f.nodes pred).find? (fun c => isType (f.kind c)) | continue
    let .param i := readTy w context subject | continue
    let bs := ((f.child pred "Bounds").map f.nodes).getD #[]
    gens := gens.modify i fun g => {g with boundNodes := g.boundNodes ++ bs}
  -- where a `Some` type may be written in the signature
  -- (`gen.some.position`): each binder of a parameter's is a type
  -- parameter after the written ones (`gen.some.param`)
  let someAt : SomeAt := if f.has n "Logic" then .no
    else if traitContext.isSome then .traitMethod else .param
  let made := if someAt == .param then someParamGenerics tf n else #[]
  gens := gens ++ made
  -- the parameters a `needs` or `gives` entry mentions
  for clause in (f.nodes n).filter (fun c => f.kind c == "Needs" || f.kind c == "Gives") do
    for tok in [clause:f.elems[clause]!.next] do
      if let some (.loc d "generic") := tf.names[tok]? then
        gens := gens.map fun g => if g.decl == d then {g with inContract := true} else g
  let sc : TyScope := { file := fi, generics := gens, selfTy := owner, traitContext }
  let psc := { sc with someAt }
  let rsc := { sc with someAt := if someAt == .param then .value else someAt }
  let mut receiver := none
  let mut writtenReceiver := none
  let mut params := #[]
  if let some ps := f.child n "Params" then
    for p in f.nodes ps do
      if f.kind p == "SelfParam" then
        let tok := (f.child p "SelfLower" <|> f.child p "Splice").getD p
        let m := if f.has p "Amp" then (if f.has p "Mut" then Mode.mut else .shr) else .val
        receiver := some (m, tok)
        unless f.has n "Logic" && (m != .val || f.has p "RefType") do
          writtenReceiver := ((f.nodes p).find? (fun c => isType (f.kind c))).map (readTy w sc ·)
      else
        let some tok := f.child p "Ident" <|> f.child p "Splice" | continue
        let some t := (f.nodes p).find? (fun c => isType (f.kind c)) | continue
        let (m, ty) := modeTy w psc t
        params := params.push { name := f.text tok, decl := tok, mode := m, ty, mutable := f.has p "Mut" }
  -- a tuple whose every component is a place is a tuple of places
  -- (`fn.accessor.one`): each component keeps its own mode, and the
  -- result is borrowed `&mut` only when every component is
  let places (values : List (Mode × Ty)) : Mode × Ty × List Mode :=
    let modes := values.map Prod.fst
    if values.length > 1 && modes.all (· != .val) then
      (if modes.all (· == .mut) then .mut else .shr, .tuple (values.map Prod.snd), modes)
    else (.val, .tuple (values.map Prod.snd), [])
  let implementation := implementationResult w sc n
  let (retMode, ret, retPlaces) := match implementation, f.child n "Ret" with
    | some (ty, _), _ => (Mode.val, ty, [])
    | none, none => (Mode.val, unit, [])
    | none, some r => match f.child r "NamedRet" with
      | some nr =>
        let parts := (f.nodes nr).filterMap fun p =>
          (f.nodes p).find? (fun c => isType (f.kind c))
        let values := parts.toList.map fun t =>
          let (mode, ty) := modeTy w rsc t
          (mode, ty)
        match values with
        | [(m, t)] => (m, t, [])
        | _ => places values
      | none => match (f.nodes r)[0]? with
        | some t =>
          let parts := (f.nodes t).toList
          if f.kind t == "TupleType" && parts.length > 1 && parts.all (f.kind · == "RefType") then
            places (parts.map (modeTy w rsc ·))
          else let (m, ty) := modeTy w rsc t; (m, ty, [])
        | none => (.val, unit, [])
  -- each binder of a `Some` in the result is an opaque type of this
  -- function at its own parameters (`gen.some.result`)
  let key := keyOf tf n
  let identity := (List.range gens.size).map Ty.param
  let (ret, hidden, somes) := hideResult key identity ret #[] #[]
  let tokens := ((f.child n "Ret").map (writtenSomeBinders tf)).getD #[]
  let opaques := hidden.mapIdx fun k (entries, flags) =>
    let receiver := Ty.opaqueTy key k identity
    let bounds := entries.filterMap fun e => match e with
      | .trait tk args => some ({key := tk, receiver, arguments := args.toArray} : TraitApplication)
      | _ => none
    let equalities := entries.filterMap fun e => match e with
      | .equal p v => some ({projection := p, value := v, file := fi, node := (tokens[k]?).getD 0} : Equality)
      | _ => none
    { name := ((tokens[k]?).map f.text).getD "S", decl := tokens[k]?, bounds := bounds.toArray,
      equalities := equalities.toArray, copy := flags &&& hiddenCopy != 0,
      maybeLinear := flags &&& hiddenLinear != 0, maybeLocal := flags &&& hiddenLocal != 0, logical := flags &&& hiddenLogical != 0 : OpaqueSig }
  let name := (f.child n "Ident").map f.text |>.getD ""
  return { vis := visibility f n, visFile := fi, name, file := fi, node := n, generics := gens, receiver, writtenReceiver, params, ret, retMode, retPlaces,
           logic := f.has n "Logic", isOpen := f.has n "OpenMark", owner, traitContext, outputTrait := implementation.map Prod.snd,
           -- Closure lowering can put a where bound on an associated
           -- output. A binder's boundNodes alone cannot represent it.
           bounds := (declarationBounds w sc n).toList.eraseDups.toArray,
           equalities := declarationEqualities w sc n, opaques, someParams := made.size, somes }

def itemKinds : List String :=
  ["FnItem", "MacroItem", "StructItem", "EnumItem", "UnionItem", "TraitItem", "TypeItem",
   "ConstItem", "StaticItem", "PropItem", "PermItem", "ImplItem"]

/-- Named functions inside lexical blocks, independently collected before bodies. -/
partial def nestedFunctions (f : SFile) (n : Nat) (inside : Bool := false) : Array Nat := Id.run do
  let mut out := #[]
  for child in f.nodes n do
    -- A quoted implementation introduces methods in the generated
    -- implementation, never local functions in the producer.
    if f.kind n == "TemplateExpr" && f.kind child == "ImplItem" then continue
    if inside && f.kind child == "FnItem" then out := out.push child
    out := out ++ nestedFunctions f child (inside || f.kind child == "Block")
  return out

/-- The spec owns the associated types and method signatures. A matching
implementation block contributes bodies to that same instance. Compare the
written heads token by token within their declared module. -/
private def implHead (tf : TFile) (n : Nat) : String × List String × Array String := Id.run do
  let f := tf.src
  let mut tokens := #[]
  for i in [n:(f.child n "ItemList").getD n] do
    if f.isToken i then tokens := tokens.push (f.text i)
  return (tf.pkg, f.dirs, tokens)

def macroScalar : Ty → Bool
  | .bool | .char | .int _ => true
  | _ => false

-- The shape is known from the parameter. A tuple of values has the
-- standard structural equality only through arity twelve.
partial def macroConstant : Ty → Bool
  | .tuple parts => parts.length <= 12 && parts.all macroConstant
  | t => macroScalar t

-- A final written record takes named fields. Inspect the declaration
-- before projecting Expr<Record> to its index.
def macroOptions (w : World) (s : FnSig) : Option Adt := do
  let last ← s.params.back?
  let .adt key [] := last.ty | none
  guard (w.lang["macros.name"]? != some key && w.lang["macros.error"]? != some key)
  let a ← w.adts[key]?
  guard (w.files[a.file]!.src.kind a.node == "StructItem")
  return a

-- An error is a possible result of evaluation, never a branch of
-- the value the generated expression computes.
def macroSuccess (w : World) : Ty → Option Ty
  | .adt key [ok@(.adt expr [_]), .adt error []] =>
    if w.lang["result"]? == some key && w.lang["macros.expr"]? == some expr &&
        w.lang["macros.error"]? == some error then some ok else none
  | _ => none

def optionPayload (w : World) : Ty → Option Ty
  | .adt key [t] => if w.lang["option"]? == some key then some t else none
  | _ => none

-- The final positional parameter can stand before the options record.
def macroRest (f : SFile) (n : Nat) : Bool :=
  (f.child n "Params").any fun ps => (f.nodes ps).any fun p => f.has p "DotDot"

/-- Enter the constant or static `n` with its type. -/
def declareValue (w : World) (fi n : Nat) : World := Id.run do
  let tf := w.files[fi]!
  let f := tf.src
  let some t := (f.nodes n).find? (isType <| f.kind ·) | return w
  let around := (f.implAround? n).bind fun i => ((f.nodes i).filter (isType <| f.kind ·)).back?
  let sc : TyScope := { file := fi, generics := #[], selfTy := none }
  let selfTy := around.map (readTy w sc)
  let ty := readTy w { sc with selfTy } t
  -- the name of a `static mut` is its handle (`static.mut.handle`)
  let ty := match w.lang.get? "mem.static_mut" with
    | some handle => if f.kind n == "StaticItem" && f.has n "Mut" then .adt handle [ty] else ty
    | none => ty
  let w := { w with values := w.values.insert (keyOf tf n) ty }
  -- a constant of a logical type is a logical constant (`const.logical`): a
  -- logic fn with no parameters
  if f.kind n != "ConstItem" || !logicalTy w fi t then return w
  return { w with
    fnOf := w.fnOf.insert (keyOf tf n) w.fns.size
    fns := w.fns.push { constantFn f fi n #[] ty with owner := selfTy } }

def build (files : Array TFile) (pointerBits : Nat := 64) : World := Id.run do
  let mut w : World := { files, pointerBits, byPath := {}, adts := {}, fns := #[], methods := {}, ifaceMethods := {}, localFns := {}, fnOf := {},
                         ifaces := {}, values := {}, kinds := {} }
  for fi in [0:files.size] do
    w := { w with byPath := w.byPath.insert s!"{files[fi]!.pkg}/{files[fi]!.path}" fi }
  -- the language items std marks
  for tf in files do
    if !tf.standard then continue
    for n in fileDecls tf.src 0 do
      if let some item := tf.src.langAttr n then
        w := { w with lang := w.lang.insert item (keyOf tf n) }
  -- the kinds of declarations first, for reading types
  for fi in [0:files.size] do
    let tf := files[fi]!
    for n in fileDecls tf.src 0 do
      if itemKinds.contains (tf.src.kind n) then
        w := { w with kinds := w.kinds.insert (keyOf tf n) (tf.src.kind n) }
    for n in tf.src.localConstants do
      w := { w with kinds := w.kinds.insert (keyOf tf n) (tf.src.kind n) }
  -- the implementations without a trait, whose constants types may name
  for fi in [0:files.size] do
    let tf := files[fi]!
    let f := tf.src
    for n in f.nodes 0 do
      if f.kind n != "ImplItem" then continue
      let #[type] := (f.nodes n).filter (isType <| f.kind ·) | continue
      let named := ((segments f type).1.back?).bind (tf.names[·]?)
      let some base := named.bind (typeHead w ·) | continue
      -- only std has one of a primitive type
      if base matches .item _ || tf.standard then
        w := { w with implBlocks := w.implBlocks.push { base, file := fi, node := n, type } }
  -- An open struct has its public fields and classes in the spec.
  for fi in [:files.size] do
    let tf := files[fi]!
    if tf.src.block != some "impl" then continue
    for si in [:files.size] do
      let spec := files[si]!
      if spec.src.block != some "spec" || spec.pkg != tf.pkg || spec.src.dirs != tf.src.dirs then continue
      for d in spec.src.nodes 0 do
        if spec.src.kind d != "StructItem" then continue
        let some l := spec.src.child d "FieldList" | continue
        if !spec.src.has l "Elided" then continue
        let some tok := spec.src.child d "Ident" | continue
        for n in tf.src.nodes 0 do
          if tf.src.kind n == "StructItem" &&
              (tf.src.child n "Ident").map tf.src.text == some (spec.src.text tok) then
            w := {w with structSpecs := w.structSpecs.insert (fi,n) (si,d)}
            -- the language item written on the spec is this declaration
            if let some item := spec.src.langAttr d then
              w := {w with lang := w.lang.insert item (keyOf tf n)}
  -- the structs, enums and unions, with placeholders so that types refer
  -- to one another
  for fi in [0:files.size] do
    let tf := files[fi]!
    for n in fileDecls tf.src 0 do
      if adtKinds.contains (tf.src.kind n) then
        -- Implementation heads already read omitted arguments. Default
        -- nodes are relative to this declaration's file.
        let a : Adt := { (default : Adt) with
          key := keyOf tf n, file := fi, node := n, generics := genericsOf w fi n }
        w := { w with adts := w.adts.insert (keyOf tf n) a }
  let mut specs : Std.HashMap (String × List String × Array String) (Array String) := {}
  let mut specFns : Std.HashMap ((String × List String × Array String) × String) (Nat × Nat) := {}
  for (tf, fi) in files.zipIdx do
    if tf.src.block != some "spec" then continue
    for n in tf.src.nodes 0 do
      if tf.src.kind n != "ImplItem" then continue
      let key := implHead tf n
      let mut names := specs.getD key #[]
      if let some items := tf.src.child n "ItemList" then
        for m in tf.src.nodes items do
          if tf.src.kind m != "FnItem" then continue
          if let some name := tf.src.child m "Ident" then
            names := names.push (tf.src.text name)
            specFns := specFns.insert (key, tf.src.text name) (fi, m)
      specs := specs.insert key names
  let completes (tf : TFile) (n : Nat) :=
    tf.src.block == some "impl" && specs.contains (implHead tf n)
  -- All implementation heads precede type/signature reading. In particular,
  -- `S::Out` is not affected by whether its implementation occurs later.
  for fi in [:files.size] do
    let tf := files[fi]!
    let f := tf.src
    for n in f.nodes 0 do
      if f.kind n != "ImplItem" then continue
      if completes tf n then
        w := { w with completions := w.completions.insert (fi, n) () }
        continue
      if !(f.has n "For") then continue
      let ts := (f.nodes n).filter (fun c => isType (f.kind c))
      let some traitPath := ts[0]? | continue
      let some tok := (segments f traitPath).1.back? | continue
      let some (.item key) := tf.names[tok]? | continue
      let sites := (w.implSites.getD key #[]).push (fi,n)
      w := {w with implSites := w.implSites.insert key sites}
      let some selfNode := ts[1]? | continue
      if w.kinds[key]? != some "TraitItem" then continue
      let gens := genericsOf w fi n
      let sc : TyScope := {file := fi,generics := gens,selfTy := none}
      let receiver := readTy w sc selfNode
      let application : TraitApplication := {
        key,receiver
        arguments := readTraitArguments w sc key (argNodes f (segments f traitPath).2) receiver}
      let candidate : TraitInstance := {generics := gens,application,file := fi,node := n}
      w := {w with instances := w.instances.push candidate}
      if let .adt owner _ := application.receiver then
        if let some name := comparisonTraitName w (.item key) then
          let entries := (w.comparisonIfaces[owner]?.getD #[]).push (name,candidate)
          w := {w with comparisonIfaces := w.comparisonIfaces.insert owner entries}
  for fi in [0:files.size] do
    let tf := files[fi]!
    let imports := (tf.src.nodes 0).any fun n => tf.src.kind n == "ForeignBlock"
    for n in fileDecls tf.src 0 do
      if adtKinds.contains (tf.src.kind n) then
        let imported := imports && !(tf.src.nodes 0).contains n
        let a := collectAdt w fi n imported
        w := { w with adts := w.adts.insert (keyOf tf n) a,
                      foreignObjects := w.foreignObjects || a.foreignObject }
  -- functions, and the methods of `impl` blocks
  for fi in [0:files.size] do
    let tf := files[fi]!
    let f := tf.src
    for n in f.nodes 0 do
      match f.kind n with
      | "FnItem" | "MacroItem" =>
        -- Store the declared types for all bodies, including a single quote.
        w := { w with fnOf := w.fnOf.insert (keyOf tf n) w.fns.size,
                      fns := w.fns.push (collectFn w fi n #[] none) }
      | "TraitItem" =>
        let key := keyOf tf n
        let selfParam : Generic :=
          {decl := f.elems.size, name := "Self", kind := .type, maybeLocal := traitLocal w key, logical := traitLogical w key}
        let outer := #[selfParam] ++ genericsOf w fi n
        let selfBound : TraitApplication := {
          key := key
          receiver := .param 0
          arguments := (Array.range (outer.size - 1)).map (fun i => .param (i + 1)) }
        let some list := f.child n "ItemList" | continue
        for m in f.nodes list do
          if f.kind m == "TypeItem" then
            let some tok := f.child m "Ident" | continue
            let sc : TyScope := {file := fi,generics := outer,selfTy := some (.param 0),traitContext := some selfBound}
            let receiver := Ty.assoc key (f.text tok) ((List.range outer.size).map Ty.param)
            let mut promised := #[]
            if let some bs := f.child m "Bounds" then
              for b in f.nodes bs do
                let some path := f.child b "PathType" | continue
                let (names,args) := segments f path
                let some name := names.back? | continue
                let some (.item boundKey) := tf.names[name]? | continue
                if w.kinds[boundKey]? != some "TraitItem" then continue
                promised := promised.push {
                  key := boundKey,receiver
                  arguments := (argNodes f args).map (readTy w sc)}
            w := {w with associatedBounds := w.associatedBounds.insert (key,f.text tok) promised}
          if f.kind m != "FnItem" then continue
          let sig := collectFn w fi m outer (some (.param 0)) (some selfBound)
          let traitSc : TyScope := {file := fi, generics := outer, selfTy := some (.param 0), traitContext := some selfBound}
          let sig := { sig with
            -- what the trait's bounds fix holds in its members too
            equalities := sig.equalities ++ traitDeclEqualities w traitSc n
            traitOwner := some key
            bounds := #[selfBound] ++ sig.bounds
            vis := visibility f n
            visFile := fi }
          w := { w with
            traitMembers := w.traitMembers.insert key ((w.traitMembers[key]?.getD #[]).push w.fns.size)
            fns := w.fns.push sig }
      | "ImplItem" =>
        let completing := w.completions.contains (fi, n)
        let gens := genericsOf w fi n
        let tys := (f.nodes n).filter (fun c => isType (f.kind c))
        let iface := tys.size > 1
        let selfNode := if iface then tys[1]? else tys[0]?
        let sc : TyScope := { file := fi, generics := gens, selfTy := none }
        let selfTy := (selfNode.map (readTy w sc)).getD .error
        let implementedTrait := do
          if !iface then none else
            let path ← tys[0]?
            let tok ← (segments f path).1.back?
            let .item key ← tf.names[tok]? | none
            if w.kinds[key]? == some "TraitItem" then some key else none
        if (selfTy matches .param _) && implementedTrait.any (structuralTrait w) then continue
        let traitContext := implementedTrait.map fun key =>
          let (_, args) := segments f tys[0]!
          {key,receiver := selfTy,arguments := (argNodes f args).map (readTy w sc) : TraitApplication}
        if iface && !completing then
          if let (.adt k _, some i) := (selfTy, tys[0]?) then
            let members : Option (Array String) := do
              let last ← (segments f i).1.back?
              let .item traitKey ← tf.names[last]? | none
              let (tfi,tn) ← w.locate traitKey
              let traitFile := w.files[tfi]!.src
              let body ← traitFile.child tn "ItemList"
              return ((traitFile.nodes body).filter (fun m => traitFile.kind m == "FnItem")).filterMap
                (fun m => (traitFile.child m "Ident").map traitFile.text)
            w := { w with ifaceReceivers := w.ifaceReceivers.insert k ((w.ifaceReceivers[k]?.getD #[]).push (selfTy,members)) }
            if let some last := (segments f i).1.back? then
              w := { w with ifaces := w.ifaces.insert k ((w.ifaces[k]?.getD #[]).push (f.text last)) }
        let some l := f.child n "ItemList" | continue
        let mut constants : Array InherentConst := #[]
        for m in f.nodes l do
          if f.kind m == "ConstItem" && !iface then
            let some head := selfNode | continue
            let some tok := (segments f head).1.back? | continue
            let some base := (tf.names[tok]?).bind (typeHead w ·) | continue
            let some name := f.child m "Ident" | continue
            let some ty := (f.nodes m).find? (fun c => isType (f.kind c)) | continue
            constants := constants.push {
              base, name := f.text name, head := selfTy, ty := readTy w { sc with selfTy := some selfTy } ty,
              generics := gens, file := fi, node := m, vis := visibility f m, after := 0 }
          if f.kind m != "FnItem" then continue
          let id := w.fns.size
          let unusedIndices := if iface || (f.child n "WhereClause").isSome then 0
            else unusedReceiverIndices tf selfNode m gens
          let mut sig := { (collectFn w fi m gens (some selfTy) traitContext) with implementsTrait := iface, implementedTrait, unusedIndices }
          -- the implementation's `where` clause holds in its members, as
          -- the bounds on its parameters do
          let implScope := {sc with selfTy := some selfTy, traitContext}
          sig := { sig with bounds := sig.bounds ++
            (declarationBounds w implScope n).extract (boundsOf w implScope).size }
          if iface then
            if let some ip := tys[0]? then
              if let some tok := (segments f ip).1.back? then
                if let some (.item k) := tf.names[tok]? then
                  if let some (ifi, inode) := w.locate k then
                    sig := { sig with vis := visibility w.files[ifi]!.src inode, visFile := ifi }
          w := { w with fns := w.fns.push sig }
          -- A paired impl can also define private helpers. Only a
          -- member declared by the spec already has a lookup entry.
          if completing && (specs.getD (implHead tf n) #[]).contains sig.name then
            if let some declared := specFns.get? (implHead tf n, sig.name) then
              if f.has sig.node "Block" then
                w := { w with completedBodies := w.completedBodies.insert declared () }
            continue
          if let .adt k _ := selfTy then
            if iface then
              w := { w with ifaceMethods := w.ifaceMethods.insert k ((w.ifaceMethods[k]?.getD #[]).push id) }
            else
              w := { w with methods := w.methods.insert k ((w.methods[k]?.getD #[]).push id) }
          if let .ptr _ := selfTy then
            if iface then
              w := { w with ptrIfaceMethods := w.ptrIfaceMethods.push id }
            else
              w := { w with ptrMethods := w.ptrMethods.push id }
          if let .static _ := selfTy then
            if iface then
              w := { w with staticIfaceMethods := w.staticIfaceMethods.push id }
            else
              w := { w with staticMethods := w.staticMethods.push id }
          if !iface then
            if [.nat, .logicInt, .bool, .char].contains selfTy then
              let k := selfTy.text
              w := { w with scalarMethods := w.scalarMethods.insert k ((w.scalarMethods.getD k #[]).push id) }
            let sequence := match selfTy with
              | .array .. => some true
              | .slice _ => some false
              | _ => none
            if let some array := sequence then
              let k := (array, sig.name)
              w := { w with sequenceMethods := w.sequenceMethods.insert k ((w.sequenceMethods[k]?.getD #[]).push id) }
          if let .int name := selfTy then
            if iface then
              w := { w with intIfaceMethods := w.intIfaceMethods.insert name ((w.intIfaceMethods[name]?.getD #[]).push id) }
            else
              w := { w with intMethods := w.intMethods.insert name ((w.intMethods[name]?.getD #[]).push id) }
        let after := w.fns.size
        for c in constants do
          let logical := ((f.nodes c.node).find? (fun t => isType (f.kind t))).any (logicalTy w fi)
          if logical then
            w := { w with fns := w.fns.push (constantFn f fi c.node c.generics c.ty) }
          let logicFn := if logical then some (w.fns.size - 1) else none
          w := { w with inherentConsts := w.inherentConsts.push { c with after, logicFn } }
      | "ForeignBlock" =>
        let some l := f.child n "ItemList" | continue
        for m in f.nodes l do
          if f.kind m == "FnItem" then
            w := { w with fnOf := w.fnOf.insert (keyOf tf m) w.fns.size,
                          fns := w.fns.push (collectFn w fi m #[] none) }
      | "ConstItem" | "StaticItem" => w := declareValue w fi n
      | _ => pure ()
    for n in f.localConstants do w := declareValue w fi n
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
  /-- the warnings (RFC 0050 U2, G5), which reject nothing -/
  warnings : Array (String × Nat) := #[]
  /-- Bodies not checked: from and to in the tree, the lines, and why.
  The final flag includes the declaration root when its signature,
  rather than only its body, is outside the reference's representation. -/
  skipped : Array (Nat × Nat × Nat × Nat × String × Bool)
  deriving Inhabited

def FnSig.text (s : FnSig) : String :=
  let recv := match s.receiver with
    | some (m, _) => [m.text ++ "self" ++ (s.writtenReceiver.map (":" ++ ·.text)).getD ""]
    | none => []
  let ps := recv ++ (s.params.toList.map fun p => p.mode.text ++ p.ty.text)
  s!"fn{if s.logic then " logic" else ""} {s.name}<{s.generics.size}>({", ".intercalate ps}) -> {s.retMode.text}{s.ret.text}"

end Reference.Types
