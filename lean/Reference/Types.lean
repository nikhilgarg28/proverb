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
  /-- Receiver and trait arguments are part of an abstract projection's identity.
  The list starts with the receiver. Logical member arguments are separate,
  not represented as ordinary types by this frontend slice. -/
  | assoc (traitKey member : String) (arguments : List Ty)
  | ptr (target : Ty)
  /-- `Snap<T>`, a snapshot of a `T` value (`logic.capture`), logical and
  apart from its model -/
  | snap (of : Ty)
  /-- the generic parameter at this position among those in scope -/
  | param (i : Nat)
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
  and its result. -/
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
  deriving BEq, Inhabited, Repr

/-- A type binder's bound includes `?Discard`. -/
def hiddenLinear : Nat := 1
/-- A type binder's bound includes `Copy`. -/
def hiddenCopy : Nat := 2
/-- A type binder's bound includes `Logical`. -/
def hiddenLogical : Nat := 4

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
  | .array t n => s!"[{t.text}; {match n with | some n => toString n | none => "_"}]"
  | .slice t => s!"[{t.text}]"
  | .adt k [] => k
  | .adt k as => k ++ "<" ++ ", ".intercalate (as.map Ty.text) ++ ">"
  | .assoc k m as => "assoc " ++ k ++ "::" ++ m ++ "<" ++ ", ".intercalate (as.map Ty.text) ++ ">"
  | .ptr t => s!"Ptr<{t.text}>"
  | .snap t => s!"Snap<{t.text}>"
  | .param i => s!"param {i}"
  | .never => "!"
  | .var _ => "_"
  | .unknown => "unknown"
  | .error => "error"
  | .nat => "Nat"
  | .logicInt => "Int"
  | .prop => "Prop"
  | .proof => "proof"
  | .arrow a b => s!"({a.text} -> {b.text})"
  | .any bs body => "Any<|" ++ ", ".intercalate (bs.map Ty.text) ++ "| -> " ++ body.text ++ ">"
  | .hidden es flags =>
    let named := [(hiddenLinear, "linear"), (hiddenCopy, "copy"), (hiddenLogical, "logical")]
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

/-- Replace each parameter by its argument. A binder is not a parameter:
only the parameters around a trait value type are replaced. -/
partial def Ty.subst (args : Array Ty) : Ty → Ty
  | .param i => args[i]?.getD .error
  | .tuple ts => .tuple (ts.map (Ty.subst args))
  | .array t n => .array (t.subst args) n
  | .slice t => .slice (t.subst args)
  | .adt k as => .adt k (as.map (Ty.subst args))
  | .assoc k m as => .assoc k m (as.map (Ty.subst args))
  | .ptr t => .ptr (t.subst args)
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
  | t => t

/-- Where binder `i`, `depth` trait value types out, occurs in `t`: outside
any projection, inside one, and whether `t` has a part this stage does not
know, which may hold it. -/
partial def Ty.occurrences (depth i : Nat) (inside : Bool := false) : Ty → Bool × Bool × Bool
  | .bound d j => if d == depth && j == i then (if inside then (false, true, false) else (true, false, false)) else (false, false, false)
  | .tuple ts | .adt _ ts | .trait _ ts | .hidden ts _ | .opaqueTy _ _ ts => all ts depth inside
  | .assoc _ _ ts => all ts depth true
  | .array t _ | .slice t | .hiddenValue t | .ptr t | .snap t | .lent t _ => t.occurrences depth i inside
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
  deriving Inhabited

inductive GKind | type | const | logical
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
  /-- declared `struct Name(T, ..);`, with fields `0`, `1`, ..
  (`types.struct.tuple`) -/
  tuple : Bool := false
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
  logic : Bool
  /-- the type of the `impl` block it is in -/
  owner : Option Ty
  traitOwner : Option String := none
  implementedTrait : Option String := none
  traitContext : Option TraitApplication := none
  bounds : Array TraitApplication := #[]
  /-- what the bounds' bindings fix, `T: Tr<N = U>` -/
  equalities : Array Equality := #[]
  /-- a `macro fn` (`macro.fn`): its template is checked as this function's
  body, `e: Expr<T>` a parameter of type `T` -/
  isMacro : Bool := false
  /-- a function, not a macro, whose signature mentions a code type: it runs
  only while the program is compiled (`macro.fn`) -/
  compileTime : Bool := false
  /-- a macro's parameter types and result type as written, which its own
  body is checked against: there `e: Expr<T>` is a value of type `Expr<T>`
  (`macro.value.code`) -/
  written : Option (Array Ty × Ty) := none
  /-- The trait a derive macro's result `Impl<S: X>` implements for its
  subject's type (`macro.value.impl`). -/
  declares : Option TraitApplication := none
  /-- the binders of the `Some` types in the result, each an opaque type
  (`gen.some.result`) -/
  opaques : Array OpaqueSig := #[]
  /-- how many of `generics`, at their end, the binders of the parameters'
  `Some` types make (`gen.some.param`) -/
  someParams : Nat := 0
  /-- the `Some` types written in the result, in order: their binders are
  `opaques`, numbered through them -/
  somes : Array Ty := #[]
  /-- a method a derive generated (`macro.fn.tier`): the use's file and
  node, where its signature is reported; its body is its template's,
  checked with the macro -/
  generatedAt : Option (Nat × Nat) := none
  deriving Inhabited

/-- How many of a function's generic parameters are written, those of an
enclosing implementation included: the binders of its parameters' `Some`
types come after them (`gen.some.param`). -/
def FnSig.writtenGenerics (s : FnSig) : Nat := s.generics.size - s.someParams

structure World where
  files : Array TFile
  pointerBits : Nat := 64
  /-- Which parameters each struct, enum or union holds inline
  (`types.decl.finite`), by position. -/
  inline : Std.HashMap String (Array Bool) := {}
  /-- Which parameters each holds at a call boundary (`gen.any.fn-type`). -/
  atCall : Std.HashMap String (Array Bool) := {}
  byPath : Std.HashMap String Nat
  adts : Std.HashMap String Adt
  fns : Array FnSig
  traitMembers : Std.HashMap String (Array Nat) := {}
  instances : Array TraitInstance := #[]
  /-- some implementation's bound fixes an associated type,
  `impl<I: Tr<N = U>> ..`, which each use of it must meet -/
  implEqualities : Bool := false
  associatedBounds : Std.HashMap (String × String) (Array TraitApplication) := {}
  /-- Components already rejected by static termination; suppress dependent
  type-mismatch cascades without treating an unsupported query as accepted. -/
  invalidAssociated : List String := []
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
  intMethods : Std.HashMap String (Array Nat) := {}
  /-- the language items `std` marks with `#[attr(Lang { item: ".." })]`
  (`mod.std.lang`), by item name -/
  lang : Std.HashMap String String := {}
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

/-- Ordinary source visibility is attached to the declaration, not an
implementation or an inherited member. File indices are identities in this
world; module/package identity comes from their source metadata. -/
def visibleFrom (w : World) (vis declFile useFile : Nat) : Bool :=
  let source := w.files[declFile]!
  let here := w.files[useFile]!
  vis == 3 || declFile == useFile ||
    (source.pkg == here.pkg && (vis == 2 || (vis == 1 && source.src.dirs == here.src.dirs)))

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

/-- Whether a name is the library's `Model`, the derive that generates a
type (`gen.derive.args`). -/
def isModelTrait (w : World) (d : RDef) : Bool := Id.run do
  let .item key := d | return false
  let some (fi, n) := w.locate key | return false
  let tf := w.files[fi]!
  if !tf.standard || tf.path != "logical/mod.prvb" || tf.src.kind n != "TraitItem" then return false
  let some token := tf.src.child n "Ident" | return false
  return tf.src.text token == "Model"

/-- Logical value indices are not runtime type parameters. The reference's
current `Ty` representation cannot compare their identities. -/
partial def hasLogicalIndices (w : World) : Ty → Bool
  -- the lifetime capability's one argument is its key (`perm Alive(k)`)
  | .adt "Alive" [_] => true
  | .adt key args =>
    ((w.adts[key]?).map (fun a =>
      let f := w.files[a.file]!.src
      a.generics.any (·.kind == .logical) ||
        (f.child a.node "Params").any fun params => (f.nodes params).any (fun p => f.kind p == "Param"))).getD false ||
      args.any (hasLogicalIndices w)
  | .tuple parts | .hidden parts _ | .trait _ parts => parts.any (hasLogicalIndices w)
  | .any parts body => parts.any (hasLogicalIndices w) || hasLogicalIndices w body
  | .array t _ | .slice t | .ptr t | .snap t | .hiddenValue t | .lent t _ => hasLogicalIndices w t
  | .equal a b => hasLogicalIndices w a || hasLogicalIndices w b
  | .fnPtr ps r _ => ps.any (hasLogicalIndices w) || hasLogicalIndices w r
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
  /-- in a template of a declaration, the type each splice in type
  position places, by its node (`macro.template.splice`) -/
  spliced : Std.HashMap Nat Ty := {}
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

def isType (k : String) : Bool :=
  ["PathType", "NeverType", "RefType", "ProofType", "ArrayType", "SliceType", "TupleType", "FnType",
   "ClosureType", "ArrowType", "QualifiedType"].contains k

/-- Class markers and logical bounds follow resolved declaration identity. -/
def hasClass (w : World) (fi n : Nat) (name : String) : Bool :=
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
own snapshots, a deed's is the unit value (`types.logical.snapshot.perm`).
`none`: an opaque snapshot type, or one not known yet. -/
def snapReduce (w : World) (fi : Nat) (gens : Array Generic) (t : Ty) : Option Ty :=
  match t with
  | .nat | .logicInt | .prop | .proof | .arrow .. | .snap _ | .bool | .unknown | .error => some t
  | .adt "Deed" [_] => some (.tuple [])
  | .adt k _ => match w.adts[k]? with
    | some a => if hasClass w a.file a.node "Logical" then some t else none
    | none => none
  | .param i => if (gens[i]?).any (genericLogical w fi) then some t else none
  | _ => none

/-- `Snap<t>`, reduced where it is not a type of its own. -/
def snapOf (w : World) (fi : Nat) (gens : Array Generic) (t : Ty) : Ty :=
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
    -- bounded `Closed`: each argument names nothing of its context
    -- (`gen.any.closed`)
    let closed := parameter.any fun p => ((f.child p "Bounds").map fun bs =>
      (f.nodes bs).any fun b => (f.nodes b).any fun p =>
        ((segments f p).1.back?.bind (fun t => tf.names[t]?)) == some (.builtin "marker" "Closed")).getD false
    { generic with kind := if generic.kind == .const then .const else if logical then .logical else .type,
                   closed }

/-- Candidate identity comes from the source scope, never from the desired output. -/
private def shortAssociatedCandidates (w : World) (sc : TyScope) (n : Nat)
    (read : Nat → Ty) : Option (List Ty) := Id.run do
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
          let arguments := (argNodes f args).map (read)
          applications := applications ++ [{key,receiver := .param i,arguments}]
    -- Concrete lookup uses already collected implementation identities. It
    -- does not inspect associated outputs or the expected result. Collecting
    -- all heads before signatures makes this independent of declaration order.
    let concrete : Option Ty := match tf.names[segs[0]!]? with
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
    if let some receiver := concrete then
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

def standardItem (w : World) (d : RDef) (module kind name : String) : Bool :=
  match d with
  | .item key => (w.locate key).any fun (fi, node) =>
    let tf := w.files[fi]!
    tf.standard && tf.src.dirs == [module] && tf.src.kind node == kind &&
      (tf.src.children node).any (fun child => tf.src.kind child == "Ident" && tf.src.text child == name)
  | _ => false

/-- Read an Alive permission type, preserving the logical binder
identity. This represents types only; ownership transfers are checked in Core. -/
private def aliveTy (w : World) (sc : TyScope) (path args : Nat) : Option Ty := do
  let tf := w.files[sc.file]!
  let f := tf.src
  let name ← (segments f path).1.back?
  let declaration ← tf.names[name]?
  if !standardItem w declaration "lifetime" "PermItem" "Alive" then none else do
    let [arg] := (f.nodes args).toList | some .unknown
    let found := do
      let token ← (segments f arg).1.back?
      let .loc binder "generic" ← tf.names[token]? | none
      sc.generics.findIdx? fun generic => generic.decl == binder && generic.kind == .logical &&
        generic.boundNodes.any (fun bound => ((f.child bound "PathType").bind fun ty =>
          (segments f ty).1.back?).any fun name =>
            standardItem w (tf.names[name]?.getD .unresolved) "lifetime" "StructItem" "Lifetime")
    return match found with
      | some binder => .adt "Alive" [.param binder]
      | none => .unknown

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

/-- Read a written type with exact declaration-reading cycle keys. -/
partial def readTy (w : World) (sc : TyScope) (n : Nat) (busy : List String := []) : Ty :=
  let tf := w.files[sc.file]!
  let f := tf.src
  match f.kind n with
  | "NeverType" => .never
  -- a type the macro's code gives, which the checker of the template found
  | "Splice" => sc.spliced[n]?.getD .unknown
  | "PathType" =>
    let (names, generics) := segments f n
    let declaration := (names.back?.bind (fun tok => tf.names[tok]?)).getD .unresolved
    if declaration == .builtin "any" "Any" then anyTy w { sc with someAt := .no } n busy
    else if declaration == .builtin "any" "Some" then someTy w sc n busy
    else if standardItem w declaration "perm" "PermItem" "Deed" then
      match (argNodes f generics).toList, f.child n "ValueArgs" with
      | [carrier], some indices =>
        -- The source signature table represents the carrier. The charter
        -- ledger checks the two dependent indices when checking the body.
        if (f.nodes indices).size == 2 then .adt "Deed" [readTy w sc carrier busy] else .error
      | _, _ => .error
    else match f.child n "ValueArgs" with
      | some args => match logicalStructIndices w declaration with
        | some count => if (f.nodes args).size == count then pathTy w sc n busy else .error
        | none => (aliveTy w sc n args).getD .unknown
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
    if (f.child n "GenericArgs").isSome || (f.child n "ValueArgs").isSome then return .unknown
    if (source.child own "Generics").isSome || (source.child own "Params").isSome then return .unknown
    let parameters := genericsIn source decl
    if parameters.any (fun p => p.kind != .type) then return .unknown
    let arguments := (argNodes f (segments f traitPath).2).toList
    if arguments.length != parameters.size then return .unknown
    return .assoc key member (readTy w sc receiver busy :: arguments.map (readTy w sc · busy))
  | "TupleType" => .tuple ((f.nodes n).toList.map (readTy w sc · busy))
  | "ArrayType" =>
    let parts := f.nodes n
    let elem := readTy w sc parts[0]! busy
    let len := parts[1]? >>= fun e =>
      if f.kind e == "Lit" then (f.children e)[0]? >>= fun t => intValue (f.text t) else none
    .array elem len
  | "SliceType" => .slice (readTy w sc (f.nodes n)[0]! busy)
  -- `fn(P1, .., Pn) -> R` (`fn.pointer`): a parameter keeps its mode, and
  -- the result is `()` when it is not written; a C function takes its
  -- parameters by value (`trust.abi.definition`)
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
      else if afterArrow then result := readTy w sc c busy
      else if k == "RefType" && !ext then
        let inner := ((f.nodes c)[0]?).map (readTy w sc · busy) |>.getD .unknown
        params := params ++ [.lent inner (f.has c "Mut")]
      else params := params ++ [readTy w sc c busy]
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
        let selfParam : Generic := {decl := w.files[fi]!.src.elems.size, name := "Self", kind := .type}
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
        | _, _ => .unknown
      out := out.push t
    return out.toList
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
        -- `S: X`, which only a derive macro's result `Impl<S: X>` writes
        -- (`macro.value.impl`)
        else if f.kind a == "WherePred" then .error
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
      | .builtin "logical" "Nat" => .nat
      | .builtin "logical" "Int" => .logicInt
      | .builtin "logical" "Prop" => .prop
      | .builtin "logical" "Snap" => snapOf w sc.file sc.generics ((fit 1).head!)
      -- the root permissions (`perm.root`), by their bare names
      | .builtin "perm" name => .adt name []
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
          match shortAssociatedCandidates w sc n (readTy w sc · (query :: busy)) with
          | some [t] => t
          | some _ => .error
          | none => .unknown
      | .selfType => sc.selfTy.getD .error
      | .loc d "generic" | .loc d "hidden" =>
        match sc.generics.findIdx? (·.decl == d) with
        | some i => if sc.generics[i]!.kind == .const then .unknown else .param i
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
        | some a => .adt key (withDefaults w a.file a.generics args busy)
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
  guard (tf.names[last]? == some (.builtin "any" "Any"))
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
  let rec walk (scope : Option TyScope) (n : Nat) : Array (String × Nat) := Id.run do
    let mut acc := #[]
    if f.kind n == "PathType" then
      let (segs, gargs) := segments f n
      if let some last := segs.back? then
        if let some sc := scope then
          let associated := match tf.names[last]? with
            | some (.loc _ "associated") | some .member => true
            | _ => false
          if associated then
            if let some candidates := shortAssociatedCandidates w sc n (readTy w sc ·) then
              if candidates == [.error] then
                let pathSegs := (f.nodes n).filter (f.kind · == "PathSeg")
                acc := acc.push ("P0201", ((pathSegs[1]?).bind (f.child · "GenericArgs")).getD last)
              else if candidates.length != 1 then
                acc := acc.push (if candidates.isEmpty then "P0203" else "P0219",last)
        if let some (.item key) := tf.names[last]? then
          if let some a := w.adts[key]? then
            let given := match gargs with
              | some g => (f.nodes g).size
              | none => 0
            let required := (a.generics.filter (·.default.isNone)).size
            if given > a.generics.size || given < required then acc := acc.push ("P0201", n)
          if let (some arguments, some count) := (f.child n "ValueArgs", logicalStructIndices w (.item key)) then
            if (f.nodes arguments).size != count then acc := acc.push ("P0201", n)
          if standardItem w (.item key) "perm" "PermItem" "Deed" &&
              ((argNodes f gargs).size != 1 ||
                ((f.child n "ValueArgs" |>.map f.nodes).getD #[]).size != 2) then
            acc := acc.push ("P0201", n)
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

/-- Explicit coverage boundary for short forms whose relevant candidates this
reference cannot yet represent. `unknown` must not masquerade as success. -/
def unsupportedShortAssociated (w : World) (sc : TyScope) (root : Nat) : Bool :=
  let tf := w.files[sc.file]!
  let f := tf.src
  (List.range (f.elems[root]!.next - root)).any fun offset =>
    let n := root + offset
    f.kind n == "PathType" && match (segments f n).1.back?.bind (fun tok => tf.names[tok]?) with
      | some (.loc _ "associated") | some .member =>
        (shortAssociatedCandidates w sc n (readTy w sc ·)).isNone
      | _ => false

partial def hasInvalidAssociated (w : World) : Ty → Bool
  | .assoc key _ args => w.invalidAssociated.contains key || args.any (hasInvalidAssociated w)
  | .adt _ args | .tuple args => args.any (hasInvalidAssociated w)
  | .ptr t | .snap t | .slice t | .array t _ => hasInvalidAssociated w t
  | .arrow a b => hasInvalidAssociated w a || hasInvalidAssociated w b
  | _ => false

def readTraitArgument (w : World) (sc : TyScope) (parameter : Option Generic) (node : Nat) : Ty :=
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
  let selfParam : Generic := {decl := w.files[fi]!.src.elems.size, name := "Self", kind := .type}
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
      | .builtin "marker" _ => true
      | .item key => w.kinds[key]? == some "PermItem" || w.kinds[key]? == some "PropItem" ||
        (w.locate key).any (fun (file,decl) =>
          ["StructItem", "EnumItem"].contains (w.files[file]!.src.kind decl) &&
          hasClass w file decl "Logical")
      | d => logicalStdDef d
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
           fields, variants, copy := declaresCopy w fi n,
           tuple := (f.child n "TupleFieldList").isSome }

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
    | .snap e => .snap (go e)
    | .arrow a b => .arrow (go a) (go b)
    | t => t

/-- Whether a type mentions a code type, one of `code`. -/
partial def mentionsCode (code : List String) : Ty → Bool
  | .adt k args => code.contains k || args.any (mentionsCode code)
  | .tuple l | .assoc _ _ l | .trait _ l | .hidden l _ => l.any (mentionsCode code)
  | .array t _ | .slice t | .ptr t | .snap t | .hiddenValue t | .lent t _ => mentionsCode code t
  | .arrow a b | .equal a b => mentionsCode code a || mentionsCode code b
  | .any l t | .fnPtr l t _ => l.any (mentionsCode code) || mentionsCode code t
  | _ => false

/-- The code types (`macro.fn`): the declarations of `std::macros` that
stand for code, by their language items. -/
def codeTypes (w : World) : List String :=
  w.lang.toList.filterMap fun (name, key) => if name.startsWith "macros." then some key else none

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

def collectFn (w : World) (fi : Nat) (n : Nat) (outer : Array Generic) (owner : Option Ty) (traitContext : Option TraitApplication := none)
    (spliced : Std.HashMap Nat Ty := {}) : FnSig :=
  Id.run do
  let f := w.files[fi]!.src
  let tf := w.files[fi]!
  let mut gens := outer ++ genericsOf w fi n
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
  let sc : TyScope := { file := fi, generics := gens, selfTy := owner, traitContext, spliced }
  -- in a generated declaration, a type may be placed by a splice
  let isType k := isType k || (k == "Splice" && !spliced.isEmpty)
  let psc := { sc with someAt }
  let rsc := { sc with someAt := if someAt == .param then .value else someAt }
  let mut receiver := none
  let mut writtenReceiver := none
  let mut params := #[]
  if let some ps := f.child n "Params" then
    for p in f.nodes ps do
      if f.kind p == "SelfParam" then
        let tok := (f.child p "SelfLower").getD p
        let m := if f.has p "Amp" then (if f.has p "Mut" then Mode.mut else .shr) else .val
        receiver := some (m, tok)
        writtenReceiver := ((f.nodes p).find? (fun c => isType (f.kind c))).map (readTy w sc ·)
      else
        let some tok := f.child p "Ident" | continue
        let some t := (f.nodes p).find? (fun c => isType (f.kind c)) | continue
        let (m, ty) := modeTy w psc t
        params := params.push { name := f.text tok, decl := tok, mode := m, ty, mutable := f.has p "Mut" }
  let (retMode, ret) := match f.child n "Ret" with
    | none => (Mode.val, unit)
    | some r => match f.child r "NamedRet" with
      | some nr =>
        let parts := (f.nodes nr).filterMap fun p =>
          (f.nodes p).find? (fun c => isType (f.kind c))
        let values := parts.toList.map fun t =>
          let (mode, ty) := modeTy w rsc t
          (mode, ty)
        match values with
        | [value] => value
        | _ => (.val, .tuple (values.map Prod.snd))
      | none => match (f.nodes r)[0]? with
        | some t => modeTy w rsc t
        | none => (.val, unit)
  let name := (f.child n "Ident").map f.text |>.getD ""
  let code := codeTypes w
  let compileTime := f.kind n != "MacroItem" && !f.has n "Logic" && !code.isEmpty &&
    (params.any (fun p => mentionsCode code p.ty) || mentionsCode code ret ||
     (receiver.isSome && ((writtenReceiver <|> owner).map (mentionsCode code)).getD false))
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
      maybeLinear := flags &&& hiddenLinear != 0, logical := flags &&& hiddenLogical != 0 : OpaqueSig }
  return { vis := visibility f n, visFile := fi, name, file := fi, node := n, generics := gens, receiver, writtenReceiver, params, ret, retMode,
           logic := f.has n "Logic", owner, traitContext, bounds := boundsOf w sc, compileTime,
           equalities := declarationEqualities w sc n, opaques, someParams := made.size, somes }

def itemKinds : List String :=
  ["FnItem", "MacroItem", "StructItem", "EnumItem", "UnionItem", "TraitItem", "TypeItem",
   "ConstItem", "StaticItem", "PropItem", "PermItem", "ImplItem"]

/-- Named functions inside lexical blocks, independently collected before bodies. -/
partial def nestedFunctions (f : SFile) (n : Nat) (inside : Bool := false)
    (template : Bool := false) : Array Nat := Id.run do
  let mut out := #[]
  for child in f.nodes n do
    -- a declaration in a template is checked with its macro, and is no
    -- function of the program; the code of a splice is the macro's own
    -- (`macro.template.opaque`)
    if inside && !template && f.kind child == "FnItem" then out := out.push child
    let template := match f.kind child with
      | "TemplateExpr" => true
      | "Splice" => false
      | _ => template
    out := out ++ nestedFunctions f child (inside || f.kind child == "Block") template
  return out

/-- The item a declaration's `#[attr(Lang { item: ".." })]` names. -/
def langAttr (f : SFile) (n : Nat) : Option String := Id.run do
  for a in f.nodes n do
    if f.kind a != "Attr" then continue
    let t := String.ofList ((f.text a).toList.filter (fun c => !c.isWhitespace))
    let pre := "#[attr(Lang{item:\""
    let post := "\"})]"
    if t.startsWith pre && t.endsWith post then
      return some ((t.drop pre.length).dropEnd post.length).toString
  return none

/-- The `S: X` a derive macro's result `Impl<S: X>` writes, with the type
parameter it names: the one argument of the result's path, when that path
names the language's `Impl`, `S` is one of the macro's type parameters and
`X` is one bound with neither `?` nor `!` (`macro.value.impl`). -/
def declaredArg (w : World) (fi n : Nat) (generics : Array Generic) : Option (Nat × Nat) := do
  let tf := w.files[fi]!
  let f := tf.src
  if f.kind n != "MacroItem" then none
  let r ← f.child n "Ret"
  let path ← (f.nodes r).find? (fun c => isType (f.kind c))
  if f.kind path != "PathType" then none
  let (names, args) := segments f path
  let .item key ← names.back?.bind (tf.names[·]?) | none
  if w.lang["macros.impl"]? != some key then none
  let [arg] := (argNodes f args).toList | none
  if f.kind arg != "WherePred" then none
  let tp ← f.child arg "PathType"
  let (pnames, pargs) := segments f tp
  if pnames.size != 1 || pargs.isSome then none
  let name := f.text pnames[0]!
  let i ← generics.findIdx? (fun g => g.name == name && g.kind == .type)
  let bounds ← f.child arg "Bounds"
  let [b] := ((f.nodes bounds).filter (f.kind · == "Bound")).toList | none
  if f.has b "Question" || f.has b "Bang" then none
  return (arg, i)

/-- The trait of `Impl<S: X>` (`declaredArg`), with `S` its receiver. -/
def declaredTrait (w : World) (fi n : Nat) (generics : Array Generic) : Option TraitApplication := do
  let tf := w.files[fi]!
  let f := tf.src
  let (arg, i) ← declaredArg w fi n generics
  let bounds ← f.child arg "Bounds"
  let b ← (f.nodes bounds).find? (f.kind · == "Bound")
  let tp ← f.child b "PathType"
  let (names, args) := segments f tp
  let .item key ← names.back?.bind (tf.names[·]?) | none
  if w.kinds[key]? != some "TraitItem" then none
  let sc : TyScope := { file := fi, generics, selfTy := none }
  return { key, receiver := .param i,
           arguments := readTraitArguments w sc key (argNodes f args) (.param i) }

def build (files : Array TFile) (pointerBits : Nat := 64) : World := Id.run do
  let mut w : World := { files, pointerBits, byPath := {}, adts := {}, fns := #[], methods := {}, ifaceMethods := {}, localFns := {}, fnOf := {},
                         ifaces := {}, values := {}, kinds := {} }
  for fi in [0:files.size] do
    w := { w with byPath := w.byPath.insert s!"{files[fi]!.pkg}/{files[fi]!.path}" fi }
  -- the language items std marks
  for tf in files do
    if !tf.standard then continue
    for n in tf.src.nodes 0 do
      if let some item := langAttr tf.src n then
        w := { w with lang := w.lang.insert item (keyOf tf n) }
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
  -- All implementation heads precede type/signature reading. In particular,
  -- `S::Out` is not affected by whether its implementation occurs later.
  for fi in [:files.size] do
    let tf := files[fi]!
    let f := tf.src
    for n in f.nodes 0 do
      if f.kind n != "ImplItem" || !(f.has n "For") then continue
      let ts := (f.nodes n).filter (fun c => isType (f.kind c))
      let some traitPath := ts[0]? | continue
      let some selfNode := ts[1]? | continue
      let some tok := (segments f traitPath).1.back? | continue
      let some (.item key) := tf.names[tok]? | continue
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
      | "MacroItem" =>
        -- at a use, `Expr<T>` in a macro's signature is code of type `T`
        -- (`macro.template.opaque`) and a parameter of a literal type takes
        -- a constant argument (`macro.use.const`); anything else is not
        -- built yet
        -- a declaring macro's subject and what it declares stay as written
        -- (`macro.value.decl`, `macro.template`)
        let lang (n : String) (key : _) : Bool := w.lang[n]? == some key
        let code (result : Bool) (t : Ty) : Ty := match t with
          | .adt key [x] =>
            if lang "macros.expr" key then x
            else if !result && lang "macros.struct" key then t
            else if result && (lang "macros.impl" key || lang "macros.struct" key) then t
            else .unknown
          | .adt key [] =>
            if result && (lang "macros.items" key || lang "macros.fields" key) then t
            else .unknown
          | .int _ | .bool | .char => if result then .unknown else t
          | _ => .unknown
        let s := collectFn w fi n #[] none
        -- `Impl<S: X>`: the subject's type parameter, with the trait kept
        -- (`macro.value.impl`)
        let declared := declaredArg w fi n s.generics
        let s := match declared, s.ret with
          | some (_, i), .adt k [_] =>
            let declares := declaredTrait w fi n s.generics
            { s with ret := .adt k [.param i], declares }
          | _, _ => s
        let s := { s with isMacro := true, ret := code true s.ret,
                          written := some (s.params.map (·.ty), s.ret),
                          params := s.params.map fun p => { p with ty := code false p.ty } }
        w := { w with fnOf := w.fnOf.insert (keyOf tf n) w.fns.size, fns := w.fns.push s }
      | "TraitItem" =>
        let key := keyOf tf n
        let selfParam : Generic :=
          {decl := f.elems.size, name := "Self", kind := .type, logical := traitLogical w key}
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
        let traitContext := implementedTrait.map fun key =>
          let (_, args) := segments f tys[0]!
          {key,receiver := selfTy,arguments := (argNodes f args).map (readTy w sc) : TraitApplication}
        if iface then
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
        for m in f.nodes l do
          if f.kind m != "FnItem" then continue
          let id := w.fns.size
          let mut sig := { (collectFn w fi m gens (some selfTy) traitContext) with implementedTrait }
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

/-- What a run placed for one splice of a template: the type of the
subject's field `k`, or the field itself. -/
inductive Placed where
  | fieldType (k : Nat)
  | field (k : Nat)
  deriving Inhabited

/-- A recorded run of a use of a declaring macro (`macro.fn.tier`): the
subject's and the macro's keys, the template the run yields by its place
among the macro's templates, and the use, by its file's `package/path`
and its node. -/
structure Run where
  subject : String
  macroKey : String
  template : Nat
  useFile : String
  useNode : Nat
  /-- one for each of the template's own splices, in the order written -/
  parts : Array Placed := #[]
  /-- the requirements the run stated (`macro.require`): the `j`th
  `require` call, in the order written, of the function whose key is
  given, given field `k` -/
  requires : Array (String × Nat × Nat) := #[]
  deriving Inhabited

/-- The splices of a template that are its own, in the order written: a
splice's own code is not looked into. -/
partial def ownSplices (f : SFile) (n : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for c in f.nodes n do
    if f.kind c == "Splice" then out := out.push c
    else out := out ++ ownSplices f c
  return out

/-- The templates in `n`, in the order written; one inside a splice of
another follows it. -/
partial def templatesIn (f : SFile) (n : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for c in f.nodes n do
    if f.kind c == "TemplateExpr" then out := out.push c
    out := out ++ templatesIn f c
  return out

/-- Enter what each recorded run generates (`macro.fn.tier`): an
implementation of the subject with the template's methods, read from the
template with the macro's type parameter that its subject is (`s:
Struct<S>`) standing for the subject. Their bodies are checked with the
macro, not here. Only an inherent `impl` of a subject that is not generic
is generated; the compiler reports the rest at the use. -/
def inject (w : World) (runs : Array Run) : World := Id.run do
  let mut w := w
  for r in runs do
    let some mi := w.fnOf[r.macroKey]? | continue
    let some useFile := w.byPath[r.useFile]? | continue
    let some adt := w.adts[r.subject]? | continue
    if !adt.generics.isEmpty then continue
    let m := w.fns[mi]!
    let subject := Ty.adt r.subject []
    let taken : Option Nat := match m.written with
      | some (ps, _) => match (ps[0]? : Option Ty) with
        | some (.adt _ [.param i]) => some i
        | _ => none
      | none => none
    let args := (Array.range m.generics.size).map fun i =>
      if some i == taken then subject else Ty.unknown
    let f := w.files[m.file]!.src
    let some block := f.child m.node "Block" | continue
    let some template := (templatesIn f block)[r.template]? | continue
    -- the type each type splice places: the subject field's
    let splices := ownSplices f template
    let mut spliced : Std.HashMap Nat Ty := {}
    for (n, part) in splices.zip r.parts do
      if let .fieldType k := part then
        let some field := adt.fields[k]? | continue
        spliced := spliced.insert n field.ty
    -- the trait of `Impl<S: X>`, with the subject in place
    -- (`macro.value.impl`)
    let declares : Option TraitApplication := m.declares.map fun (d : TraitApplication) =>
      { d with receiver := subject, arguments := d.arguments.map (fun (t : Ty) => t.subst args) }
    for item in f.nodes template do
      if f.kind item != "ImplItem" || f.has item "Generics" then continue
      if f.has item "For" != declares.isSome then continue
      if let some d := declares then
        let candidate : TraitInstance :=
          { generics := #[], application := d, file := m.file, node := item }
        w := { w with instances := w.instances.push candidate }
        let members : Option (Array String) := do
          let (tfi, tn) ← w.locate d.key
          let traitFile := w.files[tfi]!.src
          let body ← traitFile.child tn "ItemList"
          return ((traitFile.nodes body).filter (fun m => traitFile.kind m == "FnItem")).filterMap
            (fun m => (traitFile.child m "Ident").map traitFile.text)
        let receivers := (w.ifaceReceivers[r.subject]?.getD #[]).push (subject, members)
        w := { w with ifaceReceivers := w.ifaceReceivers.insert r.subject receivers }
        if let some (tfi, tn) := w.locate d.key then
          let tfile := w.files[tfi]!.src
          if let some tok := tfile.child tn "Ident" then
            let names := (w.ifaces[r.subject]?.getD #[]).push (tfile.text tok)
            w := { w with ifaces := w.ifaces.insert r.subject names }
        if let some name := comparisonTraitName w (.item d.key) then
          let entries := (w.comparisonIfaces[r.subject]?.getD #[]).push (name, candidate)
          w := { w with comparisonIfaces := w.comparisonIfaces.insert r.subject entries }
      let some list := f.child item "ItemList" | continue
      for fnNode in f.nodes list do
        if f.kind fnNode != "FnItem" then continue
        let s := collectFn w m.file fnNode m.generics (some subject) declares (spliced := spliced)
        let s := { s with
          params := s.params.map fun p => { p with ty := p.ty.subst args }
          ret := s.ret.subst args
          writtenReceiver := s.writtenReceiver.map (·.subst args)
          generics := #[]
          bounds := #[]
          equalities := #[]
          visFile := useFile
          implementedTrait := match declares with
            | some d => some d.key
            | none => none
          generatedAt := some (useFile, r.useNode) }
        if declares.isSome then
          let own := (w.ifaceMethods[r.subject]?.getD #[]).push w.fns.size
          w := { w with ifaceMethods := w.ifaceMethods.insert r.subject own }
        else
          -- one whose name the subject has already is not its method: the
          -- use is rejected (`macro.collision`)
          let methods := w.methods[r.subject]?.getD #[]
          if !methods.any (fun i => w.fns[i]!.name == s.name) then
            w := { w with methods := w.methods.insert r.subject (methods.push w.fns.size) }
        w := { w with fns := w.fns.push s }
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
