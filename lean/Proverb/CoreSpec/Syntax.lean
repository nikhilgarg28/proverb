/-!
# Chapter 13 core, as specified: syntax

This is the core of `spec/13-core.md` as the chapter writes it, not the
representation the compiler uses today. It is the reference that the
compiler's core and the executable Lean checker are brought back to
(`issues/core-conformance.md`, step 1).

The core does not define logical terms or their types
(`core.syntax.terms`): it is parametric in them. `Tm` is the type of terms
and `LT` the type of logical types; `CoreSpec.Logic` gives the one kernel
judgement the rules use.

This first cut covers the forms that carry the design and that the
conformance task names first: moves and copies, calls, resource steps,
`take`/`put`, `case`, join points, loops, holds, `enter` and `return`.
Places are locals. Fields, elements, ranges, `unpack`/`pack`/`destruct`,
`select`, accessors, closures, function pointers and statics are added in a
later step, each with the rule that names it.
-/
namespace Proverb.CoreSpec

/-- `M ::= val | & | &mut` (`core.syntax.types`). -/
inductive Mode where
  | val
  | shr
  | mut
  deriving Repr, DecidableEq, Inhabited

/-- Runtime types (`core.syntax.types`), parametric in the logic's types `LT`
for a logical type in a field or parameter position. -/
inductive CTy (LT : Type) where
  | int (width : Nat) (signed : Bool)
  | bool
  | named (name : String) (args : List (CTy LT))
  | tuple (elems : List (CTy LT))
  | param (name : String)
  | logical (ty : LT)
  deriving Inhabited

/-- `p ::= x` (`core.syntax.places`); a local, or a name bound by `hold`. -/
abbrev Place := String

/-- `o ::= copy p | move p | c` (`core.syntax.places`). A constant carries
the term describing its value and its type. -/
inductive Operand (Tm LT : Type) where
  | copy (p : Place)
  | move (p : Place)
  | const (value : Tm) (ty : CTy LT)

/-- `arg ::= o | &p | &mut p`. -/
inductive Arg (Tm LT : Type) where
  | val (o : Operand Tm LT)
  | shr (p : Place)
  | mut (p : Place)

/-- `a ::= t | k | &k | &mut k` (`core.syntax.places`): a logical argument
is a term, or a permission variable by value or borrowed. -/
inductive LArg (Tm : Type) where
  | term (t : Tm)
  | perm (k : String) (mode : Mode)

/-- The right-hand side of `p := r` (`core.syntax.statements`). A primitive
operation has a signature in `D` like a function (`core.check.prim`), so it
is a call here. -/
inductive RVal (Tm LT : Type) where
  | op (o : Operand Tm LT)
  | call (f : String) (args : List (Arg Tm LT)) (largs : List (LArg Tm))
      (binds : List String)

/-- `s` of `core.syntax.statements`, for the forms of this cut. -/
inductive Stmt (Tm LT : Type) where
  /-- `var x: T; s` -/
  | var (x : String) (ty : CTy LT) (rest : Stmt Tm LT)
  /-- `p := r; s` -/
  | assign (p : Place) (r : RVal Tm LT) (rest : Stmt Tm LT)
  /-- `let x := t; s`, with the type the kernel checks `t` against. -/
  | letE (x : String) (ty : LT) (value : Tm) (rest : Stmt Tm LT)
  /-- `step x.. := g(a..); s` -/
  | step (binds : List String) (g : String) (largs : List (LArg Tm)) (rest : Stmt Tm LT)
  /-- `take k := p; s` -/
  | take (k : String) (p : Place) (rest : Stmt Tm LT)
  /-- `put p := k; s` -/
  | put (p : Place) (k : String) (rest : Stmt Tm LT)
  /-- `case o of { V(..) => s | .. }`, by value on an enum tag or a bool. The
  fact that the scrutinee is `V` is bound to `h` in each arm. -/
  | case (o : Operand Tm LT) (h : String) (arms : List (String × Stmt Tm LT))
  /-- `join J[x -> v, ..](y: A, ..) = body in rest` -/
  | join (j : String) (listed : List (Place × String)) (params : List (String × LT))
      (body : Stmt Tm LT) (rest : Stmt Tm LT)
  /-- `jump J(t..)`; a permission parameter is passed as a variable. -/
  | jump (j : String) (args : List (LArg Tm))
  /-- `loop L[x -> v, ..](y: A := t, ..) exit [x -> w, ..](z: A, ..) { body }; rest` -/
  | loop (l : String) (listed : List (Place × String)) (params : List (String × LT))
      (inits : List (LArg Tm)) (exitListed : List (Place × String))
      (exitParams : List (String × LT)) (body : Stmt Tm LT) (rest : Stmt Tm LT)
  | continue (l : String) (args : List (LArg Tm))
  | break (l : String) (args : List (LArg Tm))
  /-- `return (o; t..)` -/
  | ret (o : Operand Tm LT) (gives : List (LArg Tm))
  | abort
  /-- `end x; s` -/
  | endE (x : String) (rest : Stmt Tm LT)
  /-- `hold x = M p; s` -/
  | hold (x : String) (mode : Mode) (p : Place) (rest : Stmt Tm LT)
  /-- `release x; s` -/
  | release (x : String) (rest : Stmt Tm LT)
  /-- `enter v := f(&x) -> (key, token); s` -/
  | enter (v : String) (f : String) (x : String) (key token : String) (rest : Stmt Tm LT)

/-- A parameter of a `needs` block: a pure logical parameter, or a permission
with its mode (`core.syntax.functions`). -/
structure NeedsParam (LT : Type) where
  name : String
  mode : Mode
  ty : LT
  perm : Bool

/-- `fn f<y: A..>(x: M T, ..; z: A, ..) -> (val T; w: A, ..)`
(`core.syntax.functions`). Type parameters are left to a later step; the
generic logical group is `generic`. A function that implements
`Scope::enter` or `Scope::exit` says so; [core.check.enter] needs it. -/
structure FnSig (LT : Type) where
  generic : List (String × LT) := []
  params : List (String × Mode × CTy LT)
  needs : List (NeedsParam LT)
  ret : CTy LT
  /-- The name of the result in `gives`. -/
  result : String := "result"
  gives : List (String × LT)
  scopeEnter : Bool := false
  scopeExit : Bool := false

/-- A resource step `g` (`core.syntax.steps`): its arguments, each with a mode
and type, and what it gives. -/
structure StepSig (LT : Type) where
  args : List (NeedsParam LT)
  gives : List (String × LT)

end Proverb.CoreSpec
