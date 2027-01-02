/-!
# Chapter 13 core, as specified: syntax

This is the core of `spec/13-core.md` as the chapter writes it, not the
representation the compiler uses today. It is the reference that the
compiler's core and the executable Lean checker are brought back to
(`issues/core-conformance.md`, step 1).

The core does not define logical terms or their types
(`core.syntax.terms`): it is parametric in them. `Tm` is the type of terms
and `LT` the type of logical types; `CoreSpec.Logic` gives what the rules
take from the kernel.

Two forms of the chapter's grammar are not here, because the chapter gives
no rule that fixes what they mean (`lean/LOG.md`, "The chapter 13
relations"):

- the closure value `|x: M T, ..; y: A, ..| s`: `core.check.closure` does
  not give a closure a type or say how the places it mentions are checked
  at the call it is passed to (`issues/undesigned-areas.md`);
- the tuple of places `(p, ..)`: a component of a tuple that an accessor
  yields is written as the field `x.0` of the hold's name.
-/
namespace Proverb.CoreSpec

/-- `M ::= val | & | &mut` (`core.syntax.types`). -/
inductive Mode where
  | val
  | shr
  | mut
  deriving Repr, DecidableEq, Inhabited

/-- A const argument (`core.syntax.const`), which is also what the length of
an array type is: a number, or a const parameter by its name. Every const
parameter is a `usize`. -/
inductive Len where
  | lit (n : Nat)
  | param (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- What a type binder of a trait value type is marked: `?Discard`
(`types.param.discard`) and `?Send` (`types.class.send`). -/
structure BinderMarks where
  maybeLinear : Bool := false
  maybeLocal : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

instance : Coe Bool BinderMarks := ⟨fun maybeLinear => { maybeLinear }⟩

mutual
/-- Runtime types (`core.syntax.types`). A struct, enum or union is applied
to types and const arguments, in the order of its parameters, and to
logical indices, which are terms. `logical` is a type of the logic, `ty`, in a
field or parameter position or among the arguments of a type, with its form
as the source has it. -/
inductive CTy (Tm LT : Type) where
  /-- `size` marks `usize`/`isize`: the target's width, a type of its own
  (source identities are retained, `core.syntax.types`). -/
  | int (width : Nat) (signed : Bool) (size : Bool)
  | bool
  | char
  | float (width : Nat)
  | ptr (target : CTy Tm LT)
  /-- `static T`: the address of a value of type `T` that is in the compiled
  program, which may be `str` or a slice. Its snapshot is the value's. -/
  | static (target : CTy Tm LT)
  | array (elem : CTy Tm LT) (len : Len)
  | slice (elem : CTy Tm LT)
  | str
  /-- A tuple. A dependent one (RFC 0081) names earlier elements in a
  later one's type as bound variables: inside element `i`, `bound k` is
  element `i - 1 - k`. `proofs` are the positions of the elements whose
  types are propositions, ascending, as a struct's `proofs`
  (`types.tuple.dependent`). -/
  | tuple (elems : List (CTy Tm LT)) (proofs : List Nat := [])
  /-- A struct, enum or union applied to types and indices, with the
  evidence of the declaration's bounds at those types, bound by bound
  (`core.check.evidence`, RFC 0089). -/
  | named (name : String) (args : List (CTy Tm LT)) (indices : List Tm) (evidence : List (Ev Tm LT))
  /-- `fn(M T, ..) -> T`, and the same after `extern`; the modes and the types
  are lists of one length. -/
  | fnPtr (modes : List Mode) (params : List (CTy Tm LT)) (ret : CTy Tm LT)
  | externFn (modes : List Mode) (params : List (CTy Tm LT)) (ret : CTy Tm LT)
  /-- `I::N<T, U..; u..; t..>`, with the receiver first (`core.ty.assoc`),
  and at a receiver that is not a type parameter or an associated type of
  one, the receiver's evidence for the trait, `<X as I>::N[e]`, by which
  it normalizes (`core.check.evidence`, RFC 0089). -/
  | assoc (trait name : String) (args : List (CTy Tm LT)) (indices : List Tm) (evidence : List (Ev Tm LT))
  | never
  | param (name : String)
  /-- A const argument among the arguments of a declaration
  (`core.syntax.const`). It is the type of nothing: it stands only where the
  declaration has a const parameter. -/
  | const (arg : Len)
  | logical (ty : LT) (form : Form Tm LT)
  /-- `Any<|I.., ..; A1, ..| T>`, a trait value type (`core.any.type`). One
  type binder per entry of `binders`: its bound set, each bound a trait and
  its arguments after the receiver, in trait declaration order, and what it
  is marked. One logical binder per entry of `logicals`. Binders have
  no names: `body` writes type binder `i` of the trait value type `d` levels
  out as `.param (anyBinder d i)`, and logical binder `j` as the logical
  variable `anyLogical d j` (`d = 0` for the innermost). -/
  | any (binders : List (List (String × List (CTy Tm LT) × List (String × (CTy Tm LT))) × BinderMarks)) (logicals : List LT)
      (body : CTy Tm LT)

/-- Which type of the logic an argument of a type is (`core.type.logical`),
as far as `ty`, what it is to proofs, doesn't say: the models of two runtime
types can be one type to proofs. Proofs see nothing of it. `plain` says that
`ty` tells all; `snap T` and `model T` are `Snap<T>` and `ModelOf<T>`;
`parts` are the forms of its arguments that are types, in order, as
`List<ModelOf<T>>` is `parts [model T]`; `self T` is a type `T` that stands
there itself, as `List<T>` is `parts [self T]`. -/
inductive Form (Tm LT : Type) where
  | plain
  | snap (ty : CTy Tm LT)
  | model (ty : CTy Tm LT)
  | self (ty : CTy Tm LT)
  | parts (forms : List (Form Tm LT))

/-- Evidence that a requirement `X: I<B..; t..>` holds
(`core.check.evidence`): an implementation by name, at its type parameters'
types and its logical indices, with the evidence of its requirements (each
bound of each of its type parameters, in declaration order); or a bound in
scope, `k`-th of those its receiver has (a type parameter, or an associated
type of one), followed along `via`, each step the position of a supertrait
in the trait's list. Elaboration writes it; Core checks it and selects
nothing. -/
inductive Ev (Tm LT : Type) where
  | impl (name : String) (types : List (CTy Tm LT)) (indices : List Tm) (reqs : List (Ev Tm LT))
  | bound (recv : CTy Tm LT) (k : Nat) (via : List Nat)
end

instance {Tm LT : Type} : Inhabited (CTy Tm LT) := ⟨.never⟩
instance {Tm LT : Type} : Inhabited (Form Tm LT) := ⟨.plain⟩
instance {Tm LT : Type} : Inhabited (Ev Tm LT) := ⟨.bound .never 0 []⟩


/-- The name by which a trait value type's body writes its type binder `i`,
`d` trait value types out (`core.any.type`). No source name has this form. -/
def anyBinder (d i : Nat) : String := s!"%any{d}.{i}"

/-- The name of a trait value type's logical binder `j`, `d` trait value
types out. -/
def anyLogical (d j : Nat) : String := s!"%anyl{d}.{j}"

/-- How many trait value types out the type binder a name writes is bound;
none for any other name. -/
def anyBinderDepth? (x : String) : Option Nat :=
  if x.startsWith "%anyl" || !x.startsWith "%any" then none
  else match ((x.drop 4).toString.splitOn ".") with
    | [d, i] => if i.toNat?.isSome then d.toNat? else none
    | _ => none

/-- The name of type binder `i` of the trait value type `d` levels out, as
seen from one level further in: `anyBinder (d + 1) i`; any other name
unchanged. -/
def anyBinderIn (x : String) : String :=
  if x.startsWith "%anyl" || !x.startsWith "%any" then x
  else match ((x.drop 4).toString.splitOn ".") with
    | [d, i] => match d.toNat?, i.toNat? with
      | some d, some i => anyBinder (d + 1) i
      | _, _ => x
    | _ => x

/-- The name of type binder `i` of the trait value type `d` levels out, as
seen from one level further out: `anyBinder d i` for `anyBinder (d + 1) i`,
none for a binder of the innermost level (`d = 0`), and any other name
unchanged. -/
def anyBinderOut (x : String) : Option String :=
  if x.startsWith "%anyl" || !x.startsWith "%any" then some x
  else match ((x.drop 4).toString.splitOn ".") with
    | [d, i] => match d.toNat?, i.toNat? with
      | some (d + 1), some i => some (anyBinder d i)
      | some 0, some _ => none
      | _, _ => some x
    | _ => some x

/-- A constant operand (`core.syntax.places`, `core.check.literal`). An
integer constant carries its mathematical value and its resolved type. -/
inductive Const where
  | int (value : Int) (width : Nat) (signed : Bool) (size : Bool)
  | bool (value : Bool)
  | char (scalar : Nat)
  /-- `()`, the value of the empty tuple: what a function with no runtime
  result returns. -/
  | unit
  /-- A string literal, as UTF-8 text: of the unsized type `str`, so only
  the initializer of a static, never an operand (`core.check.static`). -/
  | str (value : String)
  deriving Repr, DecidableEq, Inhabited

/-- What a static starts with: a constant expression, evaluated
(`const.expr`). It holds data only, and its type gives the types of its
parts. -/
inductive Datum where
  | const (c : Const)
  /-- A tuple's components or a struct's fields, in the type's order. In a
  shared static, also the one content of a cell. -/
  | fields (xs : List Datum)
  /-- A variant of an enum or a union, with its payload. -/
  | variant (v : String) (xs : List Datum)
  | array (xs : List Datum)
  /-- An array of one value at every index. -/
  | repeated (x : Datum)
  /-- The address of the static `x`, declared before the static this is in. At
  the type `static [T]`, of an array as a slice of all its elements. -/
  | address (x : String)
  /-- Data written in the module `m`, as a constant of that module is: it
  builds the sealed structs of `m` (`core.check.sealed`). -/
  | within (m : String) (x : Datum)
  deriving Repr, Inhabited

/-- The statics whose addresses the data holds. -/
partial def Datum.addresses : Datum → List String
  | .const _ => []
  | .fields xs | .variant _ xs | .array xs => xs.flatMap addresses
  | .repeated x | .within _ x => x.addresses
  | .address x => [x]

/-- A place a join point or loop lists, `x -> v`: the variable `v` names
the place's content in the join's body. The place is the local `place`, or
with `fields` the field below it they lead to, `x.f -> v`: the rest of the
local keeps what it holds at the statement. Where every arrival leaves the
place one value, `x -> v := t` defines the variable as that value, and each
arrival's content must convert to it (`core.check.join`). -/
structure Listed (Tm : Type) where
  place : String
  fields : List String := []
  var : String
  value : Option Tm := none
  deriving Repr, DecidableEq, Inhabited

instance {Tm : Type} : Coe (String × String) (Listed Tm) := ⟨fun (x, v) => { place := x, var := v }⟩

mutual
/-- `p` of `core.syntax.places`. A tuple component is the field named by its
position. -/
inductive Place (Tm LT : Type) where
  /-- A local, or a name bound by `hold`. -/
  | loc (x : String)
  | stat (x : String)
  | field (p : Place Tm LT) (f : String)
  /-- `p[o; t]`; `t` proves `o` is in bounds. -/
  | elem (p : Place Tm LT) (index : Operand Tm LT) (proof : Tm)
  /-- `p[o..o; t]`; `t` proves the range is in bounds. -/
  | range (p : Place Tm LT) (lo hi : Operand Tm LT) (proof : Tm)
  /-- The same elements as an array. The proof is at the current length. -/
  | fixed (p : Place Tm LT) (width : Len) (proof : Tm)
  /-- `p[t; h]`: an index that is a term, so the place exists in proofs and as
  an operand in memory only (`core.place.ptr`). -/
  | elemAt (p : Place Tm LT) (index : Tm) (proof : Tm)
  /-- `p@V`, the payload of variant `V`. -/
  | payload (p : Place Tm LT) (variant : String)
  /-- `p@any`, the payload of an open trait value place (`core.any.open`). -/
  | anyPayload (p : Place Tm LT)
/-- `o ::= copy p | move p | c | n | fn g<T..; t..>`. -/
inductive Operand (Tm LT : Type) where
  | copy (p : Place Tm LT)
  | move (p : Place Tm LT)
  | const (c : Const)
  /-- The value of a const parameter, a `usize` (`core.syntax.const`). -/
  | param (n : String)
  /-- A field offset computed from the layout arguments (`layout.offset`). -/
  | offsetOf (record : CTy Tm LT) (field : String)
  | fnAddr (g : String) (types : List (CTy Tm LT)) (indices : List Tm) (evidence : List (Ev Tm LT) := [])
  /-- `&static p`, the address of a place in a static that is not
  `static mut` (`core.check.static-addr`). -/
  | staticAddr (p : Place Tm LT)
end

/-- The place that is listed. -/
def Listed.at {Tm LT : Type} (xv : Listed Tm) : Place Tm LT :=
  xv.fields.foldl .field (.loc xv.place)

/-- The fields of the local `x` that are listed, each as the path to it: the
empty path where all of `x` is. -/
def Listed.fieldsOf {Tm : Type} (x : String) (listed : List (Listed Tm)) : List (List String) :=
  (listed.filter (·.place == x)).map (·.fields)

/-- The place as printed, `x.f`. -/
def Listed.shown {Tm : Type} (xv : Listed Tm) : String :=
  ".".intercalate (xv.place :: xv.fields)

/-- The parts of a shared tuple of places: a place, or a tuple of parts with
a term for each proof component of its type, in order
(`core.check.place-tuple.proofs`). -/
inductive Grouped (Tm α : Type) where
  | leaf (a : α)
  | node (parts : List (Grouped Tm α)) (proofs : List Tm)

/-- Shape of a shared tuple of places, in postfix order. Zero takes the
next place. A positive arity joins that many preceding children, in order,
and takes the next of `proofs`, which leaves out the empty lists at its end.
Every leaf must be consumed and there must be exactly one result. -/
def groupPlaces {Tm α : Type} (shape : List Nat) (proofs : List (List Tm)) (leaves : List α) :
    Option (Grouped Tm α) := do
  let mut pending := leaves
  let mut terms := proofs
  let mut stack : List (Grouped Tm α) := []
  for n in shape do
    if n == 0 then
      let a :: rest := pending | return ← none
      pending := rest
      stack := .leaf a :: stack
    else
      if n > stack.length then return ← none
      stack := .node (stack.take n).reverse (terms.headD []) :: stack.drop n
      terms := terms.drop 1
  let [a] := stack | none
  guard (pending.isEmpty && terms.isEmpty && shape.getLast? != some 0)
  return a

/-- `b + i * c + n` (`core.asm.mem.at`): `base` and the index are what
registers hold, `u64`s. -/
structure AddrSum (Tm LT : Type) where
  base : Operand Tm LT
  index : Option (Operand Tm LT × Nat) := none
  disp : Int := 0

/-- `t # h` (`core.asm.mem.at`): `proof` shows that the sum modulo `2^64` is
the address of the place. -/
structure MemAddr (Tm LT : Type) extends AddrSum Tm LT where
  proof : Tm

/-- A step of the shape of an argument lent by `&mut`, in postfix order:
the next place, or a tuple or a `Merged` of the arguments before it
(`core.check.place-tuple`, `core.check.merged`). -/
inductive Join where
  | place
  | tuple (n : Nat)
  | merged
  deriving DecidableEq, Repr, Inhabited

/-- The names of the sides of a `Merged` (`core.check.merged`). No other
struct has them. -/
def leftSide : String := "%left"
def rightSide : String := "%right"

/-- The side that shares its state with the side `f` of a `Merged`. -/
def otherSide (f : String) : Option String :=
  if f = leftSide then some rightSide else if f = rightSide then some leftSide else none

/-- The position of a component of a tuple, or of a side of a `Merged`. -/
def componentOf (f : String) : Option Nat :=
  if f = leftSide then some 0 else if f = rightSide then some 1 else f.toNat?

/-- How many arguments the step joins, as `groupPlaces` reads it. -/
def Join.arity : Join → Nat
  | .place => 0
  | .tuple n => n
  | .merged => 2

/-- The steps of a shape of tuples alone, 0 being a place. -/
def joins (shape : List Nat) : List Join :=
  shape.map fun n => if n = 0 then .place else .tuple n

/-- The names of the parts of what the step joins. -/
def Join.names : Join → List String
  | .place => []
  | .tuple n => (List.range n).map toString
  | .merged => [leftSide, rightSide]

/-- Joins `leaves` as `shape` says, in the order `groupPlaces` reads it. -/
def groupFold {α : Type} (join : Join → List α → Option α) (shape : List Join) (leaves : List α) :
    Option α := do
  let mut pending := leaves
  let mut stack : List α := []
  for j in shape do
    if j = .place then
      let a :: rest := pending | return ← none
      pending := rest
      stack := a :: stack
    else
      let n := j.arity
      if n > stack.length then return ← none
      stack := (← join j (stack.take n).reverse) :: stack.drop n
  let [a] := stack | none
  guard (pending.isEmpty && shape.getLast? != some .place)
  return a

/-- The shape of a `&mut` tuple of `n` places: `shape`, or the tuple of all
of them where none is given. -/
def mutShape (n : Nat) (shape : List Join) : List Join :=
  if shape.isEmpty then List.replicate n .place ++ [.tuple n] else shape

/-- The tree of an argument lent by `&mut`, with `leaves` as its places. -/
def mutGroup {Tm α : Type} (shape : List Join) (leaves : List α) : Option (Grouped Tm α) :=
  groupFold (fun _ gs => some (.node gs [])) (mutShape leaves.length shape) (leaves.map .leaf)

/-- For each leaf of `shape`, in order, the components and sides that lead
to it. -/
def groupPaths (n : Nat) (shape : List Join) : Option (List (List String)) :=
  groupFold (fun j ps => some ((j.names.zip ps).flatMap fun e => e.2.map (e.1 :: ·))) shape
    (List.replicate n [[]])

/-- `arg ::= o | &p | &mut p`. -/
inductive Arg (Tm LT : Type) where
  | val (o : Operand Tm LT)
  | shr (p : Place Tm LT)
  | mut (p : Place Tm LT)
  /-- `&(p, ..)`: a tuple of places lent by `&` (`core.check.place-tuple`,
  RFC 0024). -/
  | shrs (ps : List (Place Tm LT))
  /-- `&((p, ..; t..), ..; t..)`: nested tuples of places, and tuples of
  places that carry proofs (`groupPlaces`). -/
  | group (ps : List (Place Tm LT)) (shape : List Nat) (proofs : List (List Tm) := [])
  /-- `&mut (p, ..)`, or nested tuples and `Merged`s of places of the shape
  `shape` (`mutShape`, `core.check.merged`). -/
  | muts (ps : List (Place Tm LT)) (shape : List Join := [])
  /-- `mem p`, `mem &p` and `mem &mut p`: the place in memory, for an
  instruction (`core.asm.mem`). -/
  | mem (m : Mode) (p : Place Tm LT)
  /-- `mem p at t # h` and with `&` and `&mut`: the place `p` at an address
  that registers hold (`core.asm.mem.at`). -/
  | memAt (m : Mode) (p : Place Tm LT) (at_ : MemAddr Tm LT)
  /-- `part U p` and `part U p # h`: the lowest bits of what a register
  holds, as a `U`, for an instruction (`core.asm.part`). -/
  | part (ty : CTy Tm LT) (p : Place Tm LT) (proof : Option Tm := none)
  /-- `addr t`: an address as a number, for an instruction
  (`core.asm.addr`). -/
  | addr (sum : AddrSum Tm LT)

/-- `a ::= t` (`core.syntax.places`): a logical argument is a term. A
permission is an ordinary struct value passed as an argument (RFC 0080). -/
inductive LArg (Tm LT : Type) where
  | term (t : Tm)

/-- What a call names before its own generic arguments: a declared
function, a primitive operation (which has a signature in `D` like a
function, `core.check.prim`), or a member of a trait for a full trait
application, receiver first, with the trait's logical indices
(`core.check.trait`). -/
inductive Callee (Tm LT : Type) where
  | fn (g : String)
  | member (trait : String) (args : List (CTy Tm LT)) (m : String) (indices : List Tm := [])

/-- `f ::= g<T..; t..> | I::m<T..; t..>`. -/
structure Target (Tm LT : Type) where
  callee : Callee Tm LT
  types : List (CTy Tm LT) := []
  indices : List Tm := []
  /-- The evidence for each bound of the callee's type parameters at
  `types`, in declaration order, after, for a trait member, the receiver's
  `Self: I` (`core.check.call`, `core.check.evidence`). -/
  evidence : List (Ev Tm LT) := []

/-- `r` of `core.syntax.statements`, without the closure. -/
inductive RVal (Tm LT : Type) where
  /-- A pure logical field in an open destination (`core.check.construct`). -/
  | term (value : Tm)
  | use (o : Operand Tm LT)
  /-- `f(arg..; a..) -> (x..) apart (t..)`; a primitive operation
  `op(o..; t..)` is a call of its signature. -/
  | call (f : Target Tm LT) (args : List (Arg Tm LT)) (largs : List (LArg Tm LT))
      (binds : List String) (apart : List Tm)
  /-- `call o(arg..)` -/
  | callPtr (o : Operand Tm LT) (args : List (Arg Tm LT))
  /-- `S { f = o, .. ; f = t, .. }` -/
  | struct (ty : CTy Tm LT) (fields : List (String × Operand Tm LT)) (logical : List (String × Tm))
  /-- `S::V(o..; t..)` -/
  | variant (ty : CTy Tm LT) (v : String) (fields : List (Operand Tm LT)) (logical : List Tm)
  /-- `(o, ..)`, or a dependent tuple (RFC 0081) with its type and its
  logical components: not checked yet (`core.syntax.terms`). -/
  | tuple (elems : List (Operand Tm LT)) (ty : Option (CTy Tm LT) := none) (logical : List Tm := [])
  /-- `[o, ..]`, with the element type, which an empty array does not show. -/
  | array (elem : CTy Tm LT) (elems : List (Operand Tm LT))
  /-- `[o; n]` -/
  | repeated (o : Operand Tm LT) (n : Len)
  /-- `len(&p)` (`core.check.len`). -/
  | len (p : Place Tm LT)
  /-- `addr q`, the virtual address of the place that `q` is named for
  (`core.rval.addr`). -/
  | addr (q : String)
  /-- `addr copy p`, the address of the pointer that `p` holds, 0 where it
  holds none (`core.rval.addr`). -/
  | addrOf (p : Place Tm LT)
  /-- `ptr T p as q # h`: the pointer `q`, of the pointer type `T`, whose
  address the register `p` holds, which `h` shows (`core.rval.ptr`). -/
  | ptr (ty : CTy Tm LT) (p : Place Tm LT) (q : Tm) (h : Tm)
  /-- `replace(&mut p, o)`: the value at `p`, which `o` then replaces
  (`core.check.replace`). -/
  | replace (p : Place Tm LT) (o : Operand Tm LT)
  /-- `Any<|..| T>[C..; t..; e..](o)`: a trait value of type `ty` with its
  type witnesses `C..`, logical witnesses `t..` and the evidence `e..` that
  each type witness meets each bound of its binder, binder by binder
  (`core.any.construct`, `core.check.evidence`). -/
  | anyMk (ty : CTy Tm LT) (witnesses : List (CTy Tm LT)) (logical : List Tm) (evidence : List (Ev Tm LT))
      (o : Operand Tm LT)
  /-- `o by (t..)` at `ty` (`logic.transport`): `o`, moved, at a type that is
  `o`'s but for its logical indices; each index that differs is equal by
  one of the proofs, in order. -/
  | transport (o : Operand Tm LT) (ty : CTy Tm LT) (proofs : List Tm)

/-- The place is found at run time: no index in it is a logical term. -/
def Place.located {Tm LT : Type} : Place Tm LT → Bool
  | .loc _ | .stat _ => true
  | .elemAt .. => false
  | .field p _ | .payload p _ | .anyPayload p | .elem p _ _ | .fixed p _ _ | .range p _ _ _ => p.located

/-- What a label of asm code says of itself (`asm.label`). `order` is its place
among the labels of the block in the text, from 1. The locals `gone` hold
nothing after it, `listed` hold a new value, and every other place is as at
the branch point. -/
structure LabelHead (Tm LT : Type) where
  name : String
  order : Nat
  gone : List String := []
  listed : List (Listed Tm) := []
  params : List (String × LT) := []
  deriving Repr, DecidableEq, Inhabited

/-- `s` of `core.syntax.statements`. -/
inductive Stmt (Tm LT : Type) where
  /-- `var x: T; s` -/
  | var (x : String) (ty : CTy Tm LT) (rest : Stmt Tm LT)
  /-- `p := r; s` -/
  | assign (p : Place Tm LT) (r : RVal Tm LT) (rest : Stmt Tm LT)
  /-- `let x := t; s`, with the type the kernel checks `t` against. -/
  | letE (x : String) (ty : LT) (value : Tm) (rest : Stmt Tm LT)
  /-- `bind x := p; s`: `x` names the logical value at the place `p`
  (`core.check.bind`). -/
  | bind (x : String) (p : Place Tm LT) (rest : Stmt Tm LT)
  /-- `unpack p; s` -/
  | unpack (p : Place Tm LT) (rest : Stmt Tm LT)
  /-- `destruct p; s` -/
  | destruct (p : Place Tm LT) (rest : Stmt Tm LT)
  /-- `pack p using (t..); s`; with no proofs it also closes an open trait
  value place (`core.any.close`). -/
  | pack (p : Place Tm LT) (proofs : List Tm) (rest : Stmt Tm LT)
  /-- `open p as <S.., a..> { s }` (`core.any.open`): `types` names the type
  binders and `logicals` the logical binders, in order. Like an arm of
  `case`, the body has no continuation. `ty` is the type of `p`, written
  out as `var` writes a local's: the checker compares it with the place's
  type, and a function's declarations are built with the bounds of every
  name its opens bind before its body is checked (`Decls`). -/
  | openAny (p : Place Tm LT) (ty : CTy Tm LT) (types logicals : List String) (body : Stmt Tm LT)
  /-- `case o of { V(x..) => s | V => s | .. }`, by value on an enum tag or
  a bool. The fact that the scrutinee is `V` is bound to `h` in each arm. An
  arm with a binder list (`some xs`, even `V()`) moves `o`; `V =>` (`none`)
  leaves it (RFC 0034). -/
  | case (o : Operand Tm LT) (h : String) (arms : List (String × Option (List String) × Stmt Tm LT))
  /-- `case M p of { V => s | .. }`, on the tag of a place, `M` being `&` or
  `&mut`; the payload is `p@V` in each arm. -/
  | casePlace (exclusive : Bool) (p : Place Tm LT) (h : String) (arms : List (String × Stmt Tm LT))
  /-- `select p as V using t as h; s`: `t` fixes that the union at `p` is
  `V`, its payload is `p@V`, and `h : @(p === V(y..))` names the payload as in
  a `case` arm. -/
  | select (p : Place Tm LT) (v : String) (proof : Tm) (h : String) (rest : Stmt Tm LT)
  /-- `let q, h = address p; s`: `q` is the pointer of the place `p`, and `h`
  what is known of its address (`core.place.ptr`). -/
  | address (q h : String) (p : Place Tm LT) (rest : Stmt Tm LT)
  /-- `select o as V(x..) using t as h; s`, by value: `t` fixes that the union
  `o` is `V`, `o` is moved whole, its runtime payload is the new locals
  `x..`, and `h : @(o === V(y..))` names the payload as in a `case` arm. -/
  | selectVal (o : Operand Tm LT) (v : String) (proof : Tm) (h : String) (binds : List String)
      (rest : Stmt Tm LT)
  /-- `join J[x -> v, ..](y: A, ..) = body in rest` -/
  | join (j : String) (listed : List (Listed Tm)) (params : List (String × LT))
      (body : Stmt Tm LT) (rest : Stmt Tm LT)
  /-- `jump J(t..)`; a permission parameter is passed as a variable. -/
  | jump (j : String) (args : List (LArg Tm LT))
  /-- `loop L[x -> v, ..](y: A := t, ..) exit [x -> w, ..](z: A, ..) { body }; rest` -/
  | loop (l : String) (listed : List (Listed Tm)) (params : List (String × LT))
      (inits : List (LArg Tm LT)) (exitListed : List (Listed Tm))
      (exitParams : List (String × LT)) (body : Stmt Tm LT) (rest : Stmt Tm LT)
  | continue (l : String) (args : List (LArg Tm LT))
  | break (l : String) (args : List (LArg Tm LT))
  /-- `return (o; t..)` -/
  | ret (o : Operand Tm LT) (gives : List (LArg Tm LT))
  /-- `return places (p..; t..)` -/
  | retPlaces (ps : List (Place Tm LT)) (gives : List (LArg Tm LT))
  /-- `absurd t`: `t` proves `False`, so no run reaches this point
  (`core.check.absurd`, `logic.unreachable`). -/
  | absurd (t : Tm)
  /-- `end x; s` -/
  | endE (x : String) (rest : Stmt Tm LT)
  /-- `clear p; s` (RFC 0032): the plain value in `p` ends; `p` is moved-out. -/
  | clear (p : Place Tm LT) (rest : Stmt Tm LT)
  /-- `hold x = M p apart (t..); s` -/
  | hold (x : String) (exclusive : Bool) (p : Place Tm LT) (apart : List Tm) (rest : Stmt Tm LT)
  /-- `hold x = f(arg..; a..) -> (y..) apart (t..); s` -/
  | holdCall (x : String) (f : Target Tm LT) (args : List (Arg Tm LT)) (largs : List (LArg Tm LT))
      (binds : List String) (apart : List Tm) (rest : Stmt Tm LT)
  /-- `release x -> (z..); s` -/
  | release (x : String) (binds : List String) (rest : Stmt Tm LT)
  /-- `enter v := f(&x, arg..) -> (y..); s`: enters the scope the hold `x`
  holds (`core.check.enter`). `y..` name the logical results of `f`, its key
  if it gives one, and then its facts. -/
  | enter (v : String) (f : Target Tm LT) (x : String) (args : List (Arg Tm LT)) (binds : List String)
      (rest : Stmt Tm LT)
  /-- `asm A [x, ..] new [y, ..]; s` (`asm.code`): asm code for the
  architecture `A` starts, where each local `x` or `y` is a register. An `x`
  is an input, which has a value (`asm.input`). Nothing is known of what a
  `y` holds, which has none (`asm.reg`). -/
  | asm (arch : String) (inputs new : List String) (rest : Stmt Tm LT)
  /-- `end asm [x, ..]; s`: the block's registers `x` are gone. The others
  keep what they hold for the code after the block (`asm.block`). -/
  | endAsm (gone : List String) (rest : Stmt Tm LT)
  /-- `labels { L1[x -> v, ..](y: A, ..) = body; L2[..](..) = body } in rest`
  (`asm.label`): a `join` with several points, where `rest` and every body
  may arrive at each. It stands at the labels' branch point
  (`asm.label.facts`), and only in asm code. -/
  | labels (points : List (LabelHead Tm LT × Stmt Tm LT)) (rest : Stmt Tm LT)
  /-- `branch r as h { taken }; rest` (`asm.jump`): `r` calls an instruction
  that may jump, and its result says whether it did. `h` is what the result
  is, `true` in `taken`, the way into the label, and `false` in `rest`. -/
  | branch (r : RVal Tm LT) (h : String) (taken : Stmt Tm LT) (rest : Stmt Tm LT)
  /-- `goto r { taken }`: `r` calls an instruction that always jumps. -/
  | goto (r : RVal Tm LT) (taken : Stmt Tm LT)

/-- A parameter of a `needs` block: a pure logical parameter
(`core.syntax.functions`). Permissions are ordinary parameters (RFC 0080). -/
structure NeedsParam (LT : Type) where
  name : String
  ty : LT
  /-- `ptr x.w`: the entry is the pointer of the field `w` of what the
  parameter `x` lends, or of all of it (`core.place.ptr.param`). -/
  place : Option (String × List String) := none
  /-- `form x`: the entry is the form of what a call passes for the parameter
  `x` (`core.asm.form`). -/
  form : Option String := none

/-- What an instruction's operand is (`core.asm.form`): a register by its
number, a place in memory by its address, or a constant by its bits. -/
inductive OperandForm (Tm : Type) where
  | register (n : Nat)
  | memory (a : Tm)
  | constant (n : Nat)

/-- The number whose bits are those of the constant's bytes, in the order of
memory from the lowest (`core.asm.form`). -/
def Const.bits : Const → Option Nat
  | .int v w _ _ => some (v % (2 ^ w : Nat)).toNat
  | .bool b => some b.toNat
  | .char n => some n
  | .unit | .str _ => none

/-- A bound `I<U..; t..>`: a trait, its arguments after the receiver and
its logical indices, which may name the bounded parameter and the others in
scope (`core.check.trait`), and the associated types it fixes,
`I<U.., N = V>` (`core.ty.assoc`). -/
structure Bound (Tm LT : Type) where
  trait : String
  args : List (CTy Tm LT) := []
  indices : List Tm := []
  bindings : List (String × CTy Tm LT) := []
  deriving Inhabited

instance {Tm LT : Type} : Coe String (Bound Tm LT) := ⟨fun trait => { trait }⟩

/-- A type parameter with the traits that bound it, or a const parameter
(`core.syntax.const`). -/
structure TyParam (Tm LT : Type) where
  anyLevel : Bool := false
  name : String
  /-- `const name: usize`, whose argument is a number. It has no bounds and
  none of the marks below. -/
  const : Bool := false
  bounds : List (Bound Tm LT) := []
  /-- Marked `?Discard` (`types.param.discard`): no `drop` exists for it. -/
  maybeLinear : Bool := false
  /-- Marked `?Send` (`types.class.send`): it also stands for types whose
  values have to stay on one thread. -/
  maybeLocal : Bool := false
  /-- Bounded `Copy` (`types.param.copy`): its values may be copied
  (`core.check.generic`). -/
  copy : Bool := false
  /-- Bounded `Phantom` (`types.class.phantom`): its values have no runtime
  representation (`types.class.phantom`, `erase.phantom`). -/
  phantom : Bool := false
  /-- A view accepts the contents of a slice or text as well as a sized
  value. The byte extent and its admissibility are parameters of its
  contract, independent of the representation of a borrow. -/
  byteExtent : Bool := false
  /-- May stand for a foreign object (`foreign.object.foreign`), so a value of
  it is only ever behind a borrow or a pointer. -/
  maybeForeign : Bool := false

/-- A binder's marks as those of a type parameter. -/
def BinderMarks.param {Tm LT : Type} (m : BinderMarks) : TyParam Tm LT :=
  { name := "", maybeLinear := m.maybeLinear, maybeLocal := m.maybeLocal }

/-- The parameter as an argument: what its declaration is applied to at its
own parameters. -/
def TyParam.arg {Tm LT : Type} (q : TyParam Tm LT) : CTy Tm LT :=
  if q.const then .const (.param q.name) else .param q.name

/-- The argument is a const one. -/
def CTy.isConst {Tm LT : Type} : CTy Tm LT → Bool
  | .const _ => true
  | _ => false

/-- Each argument is of its parameter's kind: a const one for a const
parameter, a type for any other (`core.check.const`). -/
def kindsMatch {Tm LT : Type} (ps : List (TyParam Tm LT)) (args : List (CTy Tm LT)) : Bool :=
  (ps.zip args).all fun e => e.1.const == e.2.isConst

/-- `R ::= val T | & T | &mut T | (B T, ..)` (`core.syntax.functions`): an
owned result, or the places an accessor yields, each with its mode. `& T` is
one place. -/
inductive Result (Tm LT : Type) where
  | owned (ty : CTy Tm LT)
  | places (components : List (Bool × CTy Tm LT))

/-- A binary arithmetic or bitwise operation. -/
inductive ArithOp where
  | add | sub | mul | div | rem | shl | shr | and | or | xor
  deriving Repr, DecidableEq, Inhabited

inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq, Inhabited

/-- How a primitive operation meets a result it cannot represent
(`core.check.prim`): a proved one takes a proof that it does not happen, a
wrapping one gives the result modulo `2^width`, and an overflowing one gives
that result and whether it differs from the exact one. No primitive tests
at run time and none aborts (`ops.no-test`, RFC 0003). -/
inductive OpMode where
  | proved | wrapping | overflowing
  deriving Repr, DecidableEq, Inhabited

/-- The operations on an integer's `W`-bit representation
(`ops.int.bit-methods`, `ops.int.rotate`): counts return `u32`; a rotation
takes a `u32` count; all are total. -/
inductive BitsOp where
  | countOnes | countZeros | leadingZeros | trailingZeros | rotateLeft | rotateRight | swapBytes
  deriving Repr, DecidableEq, Inhabited, BEq

/-- An integer of width `W` to or from `[u8; W/8]`, least or most
significant byte first (`ops.int.bytes`). -/
inductive BytesOp where
  | toLe | toBe | fromLe | fromBe
  deriving Repr, DecidableEq, Inhabited, BEq

/-- A memory operation of the machine model (RFC 0082, `mach.model`), at
the type argument `T`. Counts are of `T`s.

- `load<T>(p: Ptr<T>) -> T` copies the value at `p`;
- `take<T>(p: Ptr<T>) -> T` moves it out;
- `store<T>(p: Ptr<T>, v: T)` moves `v` in;
- `copy<T>(src: Ptr<T>, dst: Ptr<T>, n: usize)`, ranges apart;
- `move<T>(src: Ptr<T>, dst: Ptr<T>, n: usize)`, ranges may overlap;
- `write_bytes<T>(dst: Ptr<T>, b: u8, n: usize)` sets every byte of `n`
  `T`s to `b`;
- `via<T>(p: Ptr<T>, c: &C) -> &T` and `via_mut<T>(p: Ptr<T>, c: &mut C)
  -> &mut T` yield the place at `p` (`ptr.borrow`), for a claim `C` with no
  run-time part.

The core checks the runtime shape only; the contract is `foundation`'s
declaration's, which the Lean machine model justifies. -/
inductive MemOp where
  | load | take | store | copy | move | writeBytes | via | viaMut | offset | ptrCast
  /-- A fresh block of no bytes, and a fresh block from the system and
  back. The block's claim is a sealed token; giving it to a Corp and
  taking it back have no run-time part, so they are not operations. -/
  | freshEmpty | reserveSystem | returnSystem
  /-- The bytes of a mem block, and back (`mem.block`). Both take
  the block by `&mut`: entering gives the address of that place, whose bytes
  are uninitialized from then on, and leaving has no run-time part. -/
  | enterInline | leaveInline
  /-- The bytes of a mem block that a claim gives the right to, and back
  (`mem.block.raw`): the block's pointer for its first byte's, and the other
  way round. Neither has a run-time effect. -/
  | inlineBytes | inlineBlock
  /-- The storage of a `static mut` (`static.mut.handle`), whose place each
  takes by `&`. `staticMark<T>` marks the storage as held and tells whether
  it was free; `staticStorage<T>` gives its address; `staticUnmark<T>` marks
  it free again. A static's value does not say what its storage holds, so a
  write to it through its address contradicts no borrow. -/
  | staticMark | staticStorage | staticUnmark
  /-- `size_of<T>()` and `align_of<T>()` (RFC 0082 `mach.value`): constants
  of the target, opaque to proofs (D167). -/
  | sizeOf | alignOf
  /-- Element stride of a slice, one for every other kind of source. -/
  | viewStride
  /-- The structural type keys are equal (types.same). -/
  | sameType
  /-- Copy the source representation into fresh storage of the target
  type. The source can be a byte slice and need not be aligned for the
  target. Validity and equal byte lengths are foundation's premises. -/
  | transmute | common
  /-- Rename parts without decoding bytes. Slice lengths count elements,
  including when each part occupies no storage. -/
  | coerce | coerceRef | coerceMut
  /-- Change just the full permissions and the records they describe.
  The pointer cast is a separate, ordinary operation. -/
  | coerceCells | recast | grantsAligned
  /-- Borrow the same extent at a different type. The mode of the loan
  is preserved. Its proof obligations belong to the library signature. -/
  | view | viewMut
  /-- Initialize a value with the zero representation. -/
  | zeroed
  /-- The byte count of an actual borrowed slice fits a machine word.
  The call has no result at run time. -/
  | sliceBound
  /-- Observe the numeric address without permitting the inverse. -/
  | ptrAddress
  | tagSet | tagClear | tagBits
  /-- `static_get<T>(h: static T) -> &T` (`types.static.read`): the place
  that `h` is the address of. No permission is needed to read it. -/
  | staticGet
  /-- `X() -> &T`, with what it needs (`static.shared`): the place of the
  shared static `x`. Its contract says nothing, so two calls are not known to
  give places with one value. -/
  | sharedStatic (x : String)
  /-- A cell's content (`cell.primitive`): a value put into one, taken out
  again, and the address of the one that a place lent with `&` holds. The
  first two change no byte. What may be done at the address is for a right
  to say (`cell.right`), not for the borrow. The last two lend the content as
  a place, for as long as the cell and the right are both lent. -/
  | cellNew | cellInto | cellAt | cellGet | cellGetMut
  deriving Repr, DecidableEq, Inhabited, BEq

/-- The operation hands out the bytes of a mem block, so that a program is
not built if it does so to a block that has none (`mem.block.uninit`). -/
def MemOp.lendsBytes : MemOp → Bool
  | .enterInline | .inlineBytes => true
  | _ => false

/-- The orders of an atomic step (`mach.atomic`), those of C++20. -/
inductive Order where
  | relaxed | acquire | release | acqRel | seqCst
  deriving Repr, DecidableEq, Inhabited

/-- An atomic step (`mach.atomic`). All but `fence` are at the pointer that is
their first argument, on an integer, a `bool` or a pointer:
- `load(p) -> T`, `store(p, v)`, and `swap(p, v) -> T`, which gives the old
  value;
- `compareExchange(p, expected, v) -> (bool, T)` writes `v` if the place holds
  `expected`, and tells whether it did and what the place held;
- the others leave the old value combined with `v` and give the old value.
  `add` and `sub` wrap.

Each takes its order after these, as a value of a type parameter: a struct
declared to be that order (`StructDecl.order`). `compareExchange` takes a
second one, for when it only loads. -/
inductive AtomicOp where
  | load | store | swap | compareExchange
  | add | sub | and | or | xor | min | max
  | fence
  deriving Repr, DecidableEq, Inhabited

/-- How many values of the place's type the step takes. -/
def AtomicOp.values : AtomicOp → Nat
  | .load | .fence => 0
  | .compareExchange => 2
  | _ => 1

/-- How many orders the step takes. -/
def AtomicOp.orders : AtomicOp → Nat
  | .compareExchange => 2
  | _ => 1

/-- How many of the step's parameters have a run-time part or are orders. -/
def AtomicOp.own (op : AtomicOp) : Nat :=
  (if op == .fence then 0 else 1) + op.values + op.orders

/-- The primitive operation a bodyless function is (`core.check.prim`).
Elaboration sets it from the standard library item's language attribute,
and erasure maps it to the machine operation; nothing reads a function's
name to find it. -/
inductive Intrinsic where
  | arith (op : ArithOp) (mode : OpMode)
  | cmp (op : CmpOp)
  | not
  | neg (mode : OpMode)
  | convert (mode : OpMode)
  /-- `drop<T>(move p)` (`core.ctx.drop`): ends a whole value of a type that
  is `Discard` and not plain. -/
  | drop
  /-- A total operation on an integer's bits (`ops.int.bit-methods`,
  `ops.int.rotate`). -/
  | bits (op : BitsOp)
  /-- An integer to or from its bytes (`ops.int.bytes`). -/
  | bytes (op : BytesOp)
  /-- A float and the unsigned integer of its bits, in either direction
  (`ops.float.bits`). -/
  | floatBits
  | charFrom | charCode
  /-- `std`'s trusted `abort(_: &Abort) -> !` (RFC 0080 D24): a bodyless
  function of one shared parameter, returning `!`, with no `needs` or
  `gives`; a call stops the run (`ops.abort.authority`). Core does not check
  the parameter's type: only `std` can build an `Abort` (`perm.struct`). -/
  | abort
  | mem (op : MemOp)
  | atomic (op : AtomicOp)
  deriving Repr, DecidableEq, Inhabited

/-- The operation takes a proof that its result is exact. -/
def Intrinsic.proved : Intrinsic → Bool
  | .charFrom | .arith _ .proved | .neg .proved | .convert .proved => true
  | _ => false

/-- A machine instruction (`asm.instr`): its architecture and its text for
the assembler, in which `{x}` stands for the operand `x`. A jump
(`asm.jump`) names its label in the text as `{jump}`. The label is no
parameter of the signature, since nothing is computed from it. -/
structure Instruction where
  arch : String
  text : String
  jump : Option String := none
  deriving Repr, DecidableEq, Inhabited

/-- A register of an architecture (`asm.reg`), by the assembler's name. -/
structure Register where
  arch : String
  name : String
  /-- A flag, which goes neither into a block nor out of it (`asm.input`,
  `asm.block`). -/
  flag : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The number that instructions encode the register by (`core.asm.form`): the
one in its name, but for eight of x86-64, and but for riscv64, whose registers
have the names of the calling convention. A flag has none. -/
def Register.number (r : Register) : Option Nat :=
  if r.flag then none else
  if r.arch == "riscv64" then
    match r.name.toList.head?, (r.name.drop 1).toNat? with
    | some 'r', _ => some 1
    | some 't', some n => some (if n < 3 then 5 + n else 25 + n)
    | some 's', some n => some (if n < 2 then 8 + n else 16 + n)
    | some 'a', some n => some (10 + n)
    | _, _ => none
  else
  match ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"].findIdx? (· == r.name) with
  | some n => if r.arch == "x86_64" then some n else none
  | none => (String.ofList (r.name.toList.dropWhile fun c => !c.isDigit)).toNat?

/-- `fn f<a: I + .., y: A..>(x: M T, ..; z: A, ..) -> (R; w: A, ..)`
(`core.syntax.functions`). A function with the C ABI says so
(`core.check.fn-address`, `core.check.foreign`); whether it implements
`Scope::enter` or `Scope::exit` comes from the implementations
(`core.check.enter`). -/
structure FnSig (Tm LT : Type) where
  typeParams : List (TyParam Tm LT) := []
  generic : List (String × LT) := []
  params : List (String × Mode × CTy Tm LT) := []
  needs : List (NeedsParam LT) := []
  ret : Result Tm LT := .owned (.tuple [])
  /-- The name of the result in `gives`. -/
  result : String := "result"
  gives : List (String × LT) := []
  /-- How many of `gives`, from the first, are logical results: a call binds
  them before the result, whose type may name them
  (`core.check.call`). Only a function with no body has any. -/
  results : Nat := 0
  cAbi : Bool := false
  /-- The `drop` of a `Drop` implementation (`core.check.drop-def`). -/
  dropDef : Bool := false
  /-- The path of the module that declares the function, its segments
  joined by `::` (`perm.struct`). `none` is a function outside every
  module, which opens no sealed struct. -/
  module : Option String := none
  /-- Marked `#[attr(Erase)]` (`fn.erase`, RFC 0023): checked by
  `core.check.erase`, and its calls are removed at run time. -/
  erased : Bool := false
  /-- The primitive operation the function is, which has no body
  (`core.check.prim`). -/
  intrinsic : Option Intrinsic := none
  /-- The machine instruction the function is, which has no body
  (`asm.instr`). -/
  instruction : Option Instruction := none
  /-- The type, const and logical parameters bounded `Closed`, and the
  logical results declared `Closed` (`core.any.witness`). -/
  closed : List String := []

/-- The signature as a call sees it: a `drop` is written with `&mut self`, and
takes the whole value away (`core.check.drop-def`). -/
def FnSig.called {Tm LT : Type} (fs : FnSig Tm LT) : FnSig Tm LT :=
  if fs.dropDef then
    { fs with params := match fs.params with
        | (x, _, T) :: rest => (x, .val, T) :: rest
        | [] => [] }
  else fs

/-- The parameter is the `self` of a `drop`, whose own rule says how it ends
(`core.check.drop-def`). -/
def FnSig.dropsSelf {Tm LT : Type} (s : FnSig Tm LT) (x : String) : Bool :=
  s.dropDef && s.params.head?.any (·.1 == x)

/-- The name `final x` has in a `gives` block (`core.syntax.functions`). -/
def finalName (x : String) : String := "final " ++ x

/-- What the type of a struct's field calls an earlier field `f`, or a
component of a tuple an earlier one, outside the struct
(`core.syntax.decls`): no program binds a name spelled so
(`core.syntax.functions`), and an argument put in for a parameter of the
struct is never taken for a field. -/
def fieldName (f : String) : String := "field " ++ f

/-- A name kept for what `finalName` and `fieldName` name. -/
def reservedName (x : String) : Bool :=
  x.startsWith (finalName "") || x.startsWith (fieldName "")

/-- A call of an erased function, whose runtime result is `()`: the call
assigns a local of type `()`, which then ends (RFC 0023; the core's one
call form, `core.check.call`). -/
def Stmt.erasedCall {Tm LT : Type} (binds : List String) (g : Target Tm LT) (largs : List (LArg Tm LT))
    (rest : Stmt Tm LT) : Stmt Tm LT :=
  .var "unit" (.tuple []) (.assign (.loc "unit") (.call g [] largs binds []) (.endE "unit" rest))

end Proverb.CoreSpec
