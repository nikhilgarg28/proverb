import Lean
import Proverb.LinearCertificate

/-!
The comparison boundary for the independent Rust proof kernel. These are
explicit dependent terms, not calls to a proof-search boolean. Every proposed
logical definition is checked by Lean's actual kernel before its name enters
the environment. A failed definition rejects the whole request.

This first kernel vocabulary is deliberately separate from the legacy untyped
Term/search scaffold. Wiring it into generic logical declarations and runtime
contract certificates is subsequent work; importing this module does not make
that scaffold proof-producing.
-/
namespace Proverb.ProofKernel
open Lean

/-- Sort numbers are unchanged on the wire. A parameter denotes the sort
of Type u, hence the successor of Lean's universe variable u. -/
inductive Univ where
  | num (n : Nat)
  | param (index : Nat)
  | succ (u : Univ)
  | max (a b : Univ)
  deriving Repr, BEq, DecidableEq, Inhabited, ToJson, FromJson

instance : Coe Nat Univ := ⟨.num⟩
instance (n : Nat) : OfNat Univ n := ⟨.num n⟩
instance (priority := high) : ToJson Univ where
  toJson
    | .num n => toJson n
    | u => instToJsonUniv.toJson u
instance (priority := high) : FromJson Univ where
  fromJson? j := match j.getNat? with
    | .ok n => pure (.num n)
    | _ => instFromJsonUniv.fromJson? j
/-- As the compiler writes a level. -/
def Univ.text : Univ → String
  | .num n => toString n
  | .param i => s!"u{i}"
  | .succ u => s!"succ({u.text})"
  | .max a b => s!"max({a.text}, {b.text})"
instance : ToString Univ := ⟨Univ.text⟩

/-- The larger of two levels, a number where both are. -/
def Univ.join : Univ → Univ → Univ
  | .num a, .num b => .num (Nat.max a b)
  | a, b => .max a b

/-- Whether the level is `Prop`'s, a level parameter standing for a level
above it (`core.kernel.level`). -/
def Univ.isProp : Univ → Bool
  | .num n => n == 0
  | .param _ | .succ _ => false
  | .max a b => a.isProp && b.isProp

inductive Term where
  | sort (level : Univ)
  | bound (index : Nat)
  | constant (name : String) (levels : List Univ)
  | app (fn arg : Term)
  | lam (domain body : Term)
  | pi (domain body : Term)
  | letE (type value body : Term)
  | nat (value : String)
  deriving Repr, BEq, Inhabited, ToJson, FromJson

structure Definition where
  levelParams? : Option Nat := none
  name : String
  type : Term
  value : Term
  opaqueBody : Bool := false
  deriving Repr, Inhabited, ToJson, FromJson

/-- A constructor of an inductive type: its name, `T.c`, and its closed
type, a Pi type over the type's parameters then its fields, ending in the
type applied to the parameters (RFC 0031). -/
structure Ctor where
  name : String
  type : Term
  deriving Repr, Inhabited, ToJson, FromJson

/-- An inductive declaration: a logical type or a declared proposition.

A logical type is in `Type u`, with no
indices: its type is a Pi type over its `params` parameters ending in that
universe (RFC 0031). Its recursor `T.rec` has one extra universe parameter, the
motive's.

A declared proposition is in `Prop`: its type is a Pi type over its `params`
parameters, then its indices, ending in `Prop` (RFC 0070). Its recursor
proves only propositions and has no extra universe parameter. It is not nested in
another declaration's arguments. -/
structure Inductive where
  levelParams? : Option Nat := none
  name : String
  params : Nat
  type : Term
  ctors : List Ctor
  /-- The definition it is admitted right after, so that its constructors
  may use that definition; `none`: before every definition. -/
  after : Option String := none
  /-- The names of the types it is declared together with, itself among them,
  in the order in which the declarations list them (RFC 0127); empty for a
  type declared alone. Those types are listed next to each other, and each has
  the same parameters, the same `after` and this same list. -/
  group : List String := []
  deriving Repr, Inhabited, ToJson, FromJson

/-- `declared` cut into what is admitted at once: a type alone, or a group.
`same` says whether two of a group agree on their parameters and place. -/
partial def groups {α : Type} (name : α → String) (group : α → List String)
    (same : α → α → Bool) : List α → Except String (List (List α))
  | [] => return []
  | first :: rest => do
    let more := rest.take ((group first).length - 1)
    let types := first :: more
    unless (group first).isEmpty || group first == types.map name do
      throw s!"the types declared with {name first} are not listed together"
    unless more.all fun i => group i == group first && same first i do
      throw s!"the types declared with {name first} are not listed together"
    return types :: (← groups name group same (rest.drop more.length))

def Inductive.groups : List Inductive → Except String (List (List Inductive)) :=
  ProofKernel.groups (·.name) (·.group) fun a b =>
    a.levelParams? == b.levelParams? && a.params == b.params && a.after == b.after

structure Request where
  levelParams? : Option Nat := none
  /-- Admitted in order, each before the definitions or after the one it
  names. -/
  inductives : List Inductive := []
  definitions : List Definition := []
  /-- Inductive types only the prelude builds or takes apart: their
  constructors and recursor are admitted but may not be named. -/
  reserved : List String := []
  term : Term
  type : Term
  deriving Repr, Inhabited, ToJson, FromJson

/-- Only the fixed logical prelude and checked request definitions may be named.
A source spelling cannot grant access to an arbitrary constant in Lean's import. -/
def primitives : List String := [
  "Nat", "Nat.zero", "Nat.succ", "Nat.pred", "Nat.rec", "Nat.add", "Nat.mul", "Nat.sub", "Nat.beq", "Nat.ble",
  "Int", "Int.ofNat", "Int.negSucc", "Int.rec",
  "Bool", "Bool.false", "Bool.true", "Bool.rec",
  "PUnit", "PUnit.unit", "PUnit.rec",
  "True", "True.intro", "False", "False.elim",
  "And", "And.intro", "And.left", "And.right",
  "Or", "Or.inl", "Or.inr", "Or.elim", "Eq", "Eq.refl", "Eq.rec",
  "Nat.le", "Nat.le.refl", "Nat.le.step", "Nat.le.rec",
  "PSigma", "PSigma.mk", "PSigma.fst", "PSigma.snd",
  "Prop.classical", "Prop.classical.law",
  "Lin.ok", "Lin.Holds", "Lin.holds"]

/-- Lean's library with the certificates of linear arithmetic
(`Proverb.LinearCertificate`), whose compiled module is where lake puts it: a
program that calls this runs in `lean/`, as the tests and `cargo xtask` do. -/
def initial : IO Environment := do
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  importModules #[{ module := `Init }, { module := `Proverb.LinearCertificate }] {}

/-- A checked name in Lean: each dot of `n` is a component, so the recursor
`T.rec` Lean generates for `T` is the name written `T.rec`. -/
def declName (n : String) : Name := (n.splitOn ".").foldl Name.str `ProverbChecked
def level (n : Nat) : Level := (List.range n).foldl (fun l _ => .succ l) .zero

private def paramName (i : Nat) : Name := .num `u i
private def parameters (n : Nat) := (List.range n).map paramName

/-- The level where every parameter is that of an ordinary type. -/
def Univ.atOrdinary : Univ → Nat
  | .num n => n
  | .param _ => 1
  | .succ u => u.atOrdinary + 1
  | .max a b => Nat.max a.atOrdinary b.atOrdinary

def Univ.toLevel (arity : Nat) : Univ → Except String Level
  | .num n => pure (level n)
  | .param i => do
    unless i < arity do throw "undeclared level parameter"
    return .succ (.param (paramName i))
  | .succ u => return .succ (← u.toLevel arity)
  | .max a b => return mkLevelMax (← a.toLevel arity) (← b.toLevel arity)

/-- What a request may name so far. -/
structure Names where
  /-- The names that may be used. -/
  known : List String := []
  arities : Std.HashMap String Nat := {}
  recursors : List String := []
  scope : Nat := 0
  /-- The recursors of declared propositions among them, with the number of
  universe parameters Lean's has. Lean lets a few propositions eliminate
  into any type; here none does, so each parameter is always 0. -/
  propRecs : List (String × Nat) := []
  /-- Every name taken, usable or not (a reserved type's constructors). -/
  taken : List String := primitives

/-- The constant `n` at universes `us`, if `names` lets it be named. -/
def Names.constant (names : Names) (n : String) (us : List Univ) : Except String Expr := do
  let levels ← us.mapM (Univ.toLevel names.scope)
  if primitives.contains n then return .const (String.toName n) levels
  unless names.known.contains n do throw s!"unknown logical constant {n}"
  if n == "funext" then return .const (declName n) levels
  let arity := (names.arities.get? n).getD 0
  let recursor := names.recursors.contains n
  unless levels.length == arity + (if recursor then 1 else 0) do
    throw s!"wrong universe arity for {n}"
  -- Lean puts the motive first. Only it may be Prop. All other arguments
  -- instantiate Type u, so pass their predecessors to Lean.
  let args ← (levels.take arity).mapM fun u => do
    let some v := u.normalize.dec | throw s!"Prop as a level argument of {n}"
    pure v
  let extra := (names.propRecs.lookup n).getD 0
  return .const (declName n) (List.replicate extra .zero ++ levels.drop arity ++ args)

/-- The numeral written `n`. -/
def natural (n : String) : Except String Expr := do
  let some value := n.toNat? | throw "invalid natural literal"
  unless !n.isEmpty && n.toList.all Char.isDigit do throw "invalid natural literal"
  return .lit (.natVal value)

private partial def expression (names : Names) : Term → Except String Expr
  | .sort u => return .sort (← u.toLevel names.scope)
  | .bound i => return .bvar i
  | .constant n us => names.constant n us
  | .app f a => return .app (← expression names f) (← expression names a)
  | .lam a b => return .lam `x (← expression names a) (← expression names b) .default
  | .pi a b => return .forallE `x (← expression names a) (← expression names b) .default
  | .letE a v b => return .letE `x (← expression names a) (← expression names v) (← expression names b) false
  | .nat n => natural n

/-- What Lean's kernel refusing something is reported as. -/
def rejected : String := "Lean kernel rejected the declaration, term, or type"

/-- What a check that was given a limit (`Admitted.define`) reports past it. -/
def outOfTime : String := "Lean kernel ran out of time"

private def kernelError {α : Type} : Except Kernel.Exception α → Except String α
  | .ok a => .ok a
  | .error .deterministicTimeout => .error outOfTime
  | .error _ => .error rejected

/-- `initial` with `Prop.classical : Prop -> Bool` and its law, that
`Prop.classical p = true` implies `p` and `p` implies it (`logic.classical`,
`assumed.classical`). The compiler's kernel has both without a body. Lean's
library derives them from its `Classical.choice`, so assuming them adds
nothing to Lean's logic, and neither kernel evaluates one: `choice` has no
value. -/
private def withClassical (initial : Environment) : Except String Environment := do
  let p := Expr.bvar 0
  let const (n : Name) := Expr.const n []
  let decidable := Expr.app (const ``Classical.propDecidable) p
  let isTrue (p : Expr) := mkApp3 (.const ``Eq [1]) (const ``Bool)
    (.app (const (String.toName "Prop.classical")) p) (const ``Bool.true)
  let arrow (a b : Expr) := Expr.forallE `h a b .default
  let env ← kernelError (initial.addDeclCore 0 0 (.defnDecl {
    name := String.toName "Prop.classical", levelParams := []
    type := arrow (.sort .zero) (const ``Bool)
    value := .lam `p (.sort .zero) (mkApp2 (const ``Decidable.decide) p decidable) .default
    hints := .regular 0, safety := .safe }) none)
  -- the halves, under `p`; a half's result is under its premise too
  let sound := arrow (isTrue p) (.bvar 1)
  let complete := arrow p (isTrue (.bvar 1))
  kernelError (env.addDeclCore 0 0 (.thmDecl {
    name := String.toName "Prop.classical.law", levelParams := []
    type := .forallE `p (.sort .zero) (mkApp2 (const ``And) sound complete) .default
    value := .lam `p (.sort .zero) (mkApp4 (const ``And.intro) sound complete
      (mkApp2 (const ``of_decide_eq_true) p decidable)
      (mkApp2 (const ``decide_eq_true) p decidable)) .default }) none)

/-- Whether an inductive's type is a declared proposition's: past its
parameters, any indices, then `Prop`. A logical type's is `Type u`
right after its parameters; anything else is not admitted. -/
private def isProposition (name : String) (params : Nat) (type : Expr) : Except String Bool := do
  let rec past : Nat → Expr → Except String Expr
    | 0, t => pure t
    | n + 1, .forallE _ _ b _ => past n b
    | _ + 1, _ => throw s!"{name} has fewer parameters than it declares"
  let rec result : Expr → Expr
    | .forallE _ _ b _ => result b
    | t => t
  let rest ← past params type
  if let .sort u := rest then
    if u.normalize.dec.isSome then return false
  if result rest == .sort (level 0) then return true
  throw s!"{name} is neither a type without indices nor a proposition"

/-- The declarations admitted so far. -/
structure Admitted where
  env : Environment
  names : Names := {}

/-- What the constructors of the types `names`, declared together over `arity`
level parameters, may name. -/
def Admitted.inside (A : Admitted) (names : List String) (arity : Nat := 0) : Names :=
  { A.names with known := A.names.known ++ names, scope := arity
                 arities := names.foldl (fun m n => m.insert n arity) A.names.arities }

/-! ### Function extensionality (`logic.funext`)

Use Lean's theorem for ordinary maps and for maps from a small index to
semantic records. Neither instance adds a new axiom. -/

def mapExtType (u : Nat) : Term :=
  let eq := fun ty a b => Term.app (.app (.app (.constant "Eq" [u]) ty) a) b
  .pi (.sort 1) (.pi (.sort u) (.pi (.pi (.bound 1) (.bound 1)) (.pi (.pi (.bound 2) (.bound 2))
    (.pi (.pi (.bound 3) (eq (.bound 3) (.app (.bound 2) (.bound 0)) (.app (.bound 1) (.bound 0))))
      (eq (.pi (.bound 4) (.bound 4)) (.bound 2) (.bound 1))))))

private def Admitted.addMapExt (A : Admitted) : Except String Admitted := do
  let name := "funext"
  let w := Level.param `w
  let v := Level.param `v
  let pi := fun a b => Expr.forallE .anonymous a b .default
  let eq := fun u a x y => mkApp3 (.const ``Eq [u]) a x y
  let fn := fun k => pi (.bvar k) (.bvar k)
  let point := eq v (.bvar 3) (.app (.bvar 2) (.bvar 0)) (.app (.bvar 1) (.bvar 0))
  let whole := eq (.imax w v) (fn 4) (.bvar 2) (.bvar 1)
  let ty := pi (.sort w) (pi (.sort v) (pi (fn 1) (pi (fn 2) (pi (pi (.bvar 3) point) whole))))
  let body := mkAppN (.const ``funext [w, v])
    #[.bvar 4, .lam `x (.bvar 4) (.bvar 4) .default, .bvar 2, .bvar 1, .bvar 0]
  -- the binders' types, read off the admitted type
  let rec lams : Expr → Nat → Expr → Expr
    | .forallE n d b bi, k + 1, v => .lam n d (lams b k v) bi
    | _, _, v => v
  let value := lams ty 5 body
  let decl := Declaration.thmDecl { name := declName name, levelParams := [`w, `v], type := ty, value }
  match A.env.addDeclCore 0 0 decl none with
  | .ok env => return { env, names := { A.names with
      known := A.names.known ++ [name], taken := A.names.taken ++ [name] } }
  | .error _ => throw "the kernel's `funext` is not admitted"

/-- Nothing admitted yet but the fixed prelude. -/
def Admitted.start (initial : Environment) : Except String Admitted := do
  let A : Admitted := { env := ← withClassical initial }
  A.addMapExt

/-- A type to declare: its name, its type and its constructors. -/
structure Declared where
  name : String
  type : Expr
  ctors : List (String × Expr)

/-- How many auxiliary types a block may have. -/
def maxAuxiliary : Nat := 4096

/-- The names of the recursors of a block's auxiliary types, which Lean's
kernel names `T.rec_1`, `T.rec_2`, .. after the first declared type `T`. -/
private def auxiliaryRecursors (env : Environment) (first : String) : List String :=
  let rec go : Nat → Nat → List String
    | 0, _ => []
    | fuel + 1, k =>
      let n := s!"{first}.rec_{k}"
      if (env.constants.find?' (declName n)).isSome then n :: go fuel (k + 1) else []
  go (maxAuxiliary + 1) 1

/-- Adds an inductive declaration, checked by Lean's kernel: a type, or
several declared together over the same `arity` level parameters, each with its
name, its constructors and `T.rec`, but of a reserved type only its name may be
used. -/
def Admitted.induct (A : Admitted) (reserved : List String) (params : Nat)
    (types : List Declared) (arity : Nat := 0) : Except String Admitted := do
  let some first := types.head? | return A
  let props ← types.mapM fun t => isProposition t.name params t.type
  let prop := props.contains true
  if prop && types.length > 1 then throw "propositions may not be declared together"
  let named (t : Declared) := t.name :: t.ctors.map (·.1)
  let recursor (t : Declared) := t.name ++ ".rec"
  for n in types.flatMap (fun t => named t ++ [recursor t]) do
    if A.names.taken.contains n then throw s!"duplicate logical definition {n}"
  for t in types do
    for (c, _) in t.ctors do
      unless c.startsWith (t.name ++ ".") do
        throw s!"the constructor {c} is not named in {t.name}"
  let declared := types.map fun t => { name := declName t.name, type := t.type
                                       ctors := t.ctors.map fun (c, type) =>
                                         { name := declName c, type : Constructor } : InductiveType }
  let env ← kernelError (A.env.addDeclCore 0 0 (.inductDecl (parameters arity) params declared false) none)
  let auxRecs := auxiliaryRecursors env first.name
  if auxRecs.length > maxAuxiliary then
    throw s!"{first.name} nests more than {maxAuxiliary} types in itself"
  for n in auxRecs do
    if A.names.taken.contains n then throw s!"duplicate logical definition {n}"
  -- Lean admits a few nested propositions, those nested at arguments that
  -- mention only the parameters; here none is
  if prop && !auxRecs.isEmpty then throw rejected
  let all (t : Declared) := named t ++ [recursor t]
  let universes (n : String) := (env.constants.find?' (declName n)).elim 0 (·.levelParams.length)
  let recs := types.map recursor
  let auxFirst := if reserved.contains first.name then [] else auxRecs
  return { env, names := {
    known := A.names.known ++ types.flatMap (fun t =>
      if reserved.contains t.name then [t.name] else all t) ++ auxFirst
    propRecs := A.names.propRecs ++ (if prop then recs.map fun n => (n, universes n - arity) else [])
    arities := (types.flatMap all ++ auxRecs).foldl (fun m n => m.insert n arity) A.names.arities
    recursors := if prop then A.names.recursors else recs ++ auxRecs ++ A.names.recursors
    taken := A.names.taken ++ types.flatMap all ++ auxRecs } }

/-- Adds a definition, checked by Lean's kernel. `hints` says what Lean
unfolds first and never changes an answer; `heartbeats` limits the check, 0
for no limit (`outOfTime`). -/
def Admitted.define (A : Admitted) (name : String) (type value : Expr) (opaqueBody : Bool)
    (hints : ReducibilityHints := .regular 0) (heartbeats : USize := 0) (arity : Nat := 0) :
    Except String Admitted := do
  if A.names.taken.contains name then throw s!"duplicate logical definition {name}"
  let decl := if opaqueBody then Declaration.opaqueDecl {
      name := declName name, levelParams := parameters arity, type, value, isUnsafe := false }
    else Declaration.defnDecl {
      name := declName name, levelParams := parameters arity, type, value, hints, safety := .safe }
  let env ← kernelError (A.env.addDeclCore heartbeats 0 decl none)
  return { env, names := { A.names with
    arities := A.names.arities.insert name arity
    known := A.names.known ++ [name], taken := A.names.taken ++ [name] } }

private def Admitted.addInductive (A : Admitted) (reserved : List String)
    (types : List Inductive) : Except String Admitted := do
  let some first := types.head? | return A
  let arity := first.levelParams?.getD 0
  let inside := A.inside (types.map (·.name)) arity
  let declared ← types.mapM fun i => return {
    name := i.name, type := ← expression { A.names with scope := arity } i.type
    ctors := ← i.ctors.mapM fun c => return (c.name, ← expression inside c.type) : Declared }
  A.induct reserved first.params declared arity

private def Admitted.addDefinition (A : Admitted) (d : Definition) : Except String Admitted := do
  let names := { A.names with scope := d.levelParams?.getD 0 }
  A.define d.name (← expression names d.type) (← expression names d.value) d.opaqueBody
    (arity := names.scope)

/-- Every declaration in order: the inductives that name no definition, then
each definition followed by the inductives admitted after it. An error names
the declaration it is at, `""` for an inductive. -/
def Admitted.extend (before : Admitted) (inductives : List Inductive)
    (definitions : List Definition) (reserved : List String) (preceding : List String := []) :
    Except (String × String) Admitted := do
  let refused {α : Type} (e : Except String α) : Except (String × String) α :=
    e.mapError fun e => ("", s!"the logical types are not admitted: {e}")
  let blocks ← refused (Inductive.groups inductives)
  let add (A : Admitted) (after : Option String) : Except (String × String) Admitted := do
    let mut A := A
    for types in blocks do
      if types.head?.any (·.after == after) then
        A ← refused (A.addInductive reserved types)
    return A
  for i in inductives do
    if let some d := i.after then
      unless preceding.contains d || definitions.any (·.name == d) do
        throw ("", s!"the logical types are not admitted: {i.name} follows no definition {d}")
  let mut A ← add before none
  for d in preceding do
    A ← add A (some d)
  for d in definitions do
    A ← (A.addDefinition d).mapError fun e => (d.name, s!"`{d.name}` is not admitted: {e}")
    A ← add A (some d.name)
  return A

private def admitted (initial : Environment) (inductives : List Inductive)
    (definitions : List Definition) (reserved : List String) : Except (String × String) Admitted := do
  let before ← (Admitted.start initial).mapError fun e => ("", e)
  before.extend inductives definitions reserved

/-- The program's inductive declarations and definitions are admitted, in
order; an error comes with the declaration it is at, as the core reports it
(`core.syntax.decls`): `""` for the inductive ones, else the first definition
not admitted. -/
def admitsAt (initial : Environment) (inductives : List Inductive) (definitions : List Definition)
    (reserved : List String := []) : Except (String × String) Unit := do
  let _ ← admitted initial inductives definitions reserved
  return ()

/-- `admitsAt`, with the error's text only. -/
def admits (initial : Environment) (inductives : List Inductive) (definitions : List Definition)
    (reserved : List String := []) : Except String Unit :=
  (admitsAt initial inductives definitions reserved).mapError (·.2)

private partial def fromLevel : Level → Except String Univ
  | .zero => pure 0
  | .succ (.param (.num `u i)) => pure (.param i)
  | .succ (.max a b) => return .max (← fromLevel (.succ a)) (← fromLevel (.succ b))
  | .succ u => do
    match ← fromLevel u with
    | .num n => return .num (n + 1)
    | v => return .succ v
  | .max a b => return .max (← fromLevel a) (← fromLevel b)
  | u => do
    if u != u.normalize then fromLevel u.normalize
    else throw "unrepresented inferred level"

private partial def represented (names : Names) : Expr → Except String Term
  | .sort u => return .sort (← fromLevel u)
  | .bvar i => return .bound i
  | .const name levels => do
    let name ← if let some n := names.known.find? (fun n => declName n == name) then pure n
      else if let some n := primitives.find? (fun n => String.toName n == name) then pure n
      else throw "inferred type names an unrepresented declaration"
    if primitives.contains name || name == "funext" then return .constant name (← levels.mapM fromLevel)
    let k := (names.arities.get? name).getD 0
    let args ← (levels.drop (levels.length - k)).mapM fun u => fromLevel (.succ u)
    let motive := if names.recursors.contains name then levels.take 1 else []
    return .constant name (args ++ (← motive.mapM fromLevel))
  | .app f a => return .app (← represented names f) (← represented names a)
  | .lam _ a b _ => return .lam (← represented names a) (← represented names b)
  | .forallE _ a b _ => return .pi (← represented names a) (← represented names b)
  | .letE _ a v b _ => return .letE (← represented names a) (← represented names v) (← represented names b)
  | .lit (.natVal n) => return .nat (toString n)
  | .mdata _ e => represented names e
  | _ => throw "inferred type has an unrepresented expression form"

def Admitted.infer (A : Admitted) (term : Term) (scope : Nat := 0) : Except String Term := do
  let value ← expression { A.names with scope } term
  represented A.names (← kernelError (Kernel.check A.env {} value))

/-- Native-kernel type inference for a checked closed term. This constructs a
candidate type, never an unchecked declaration or a new proof assumption. -/
def infer (initial : Environment) (definitions : List Definition) (term : Term)
    (inductives : List Inductive := []) (reserved : List String := []) (scope : Nat := 0) : Except String Term := do
  let A ← (admitted initial inductives definitions reserved).mapError (·.2)
  A.infer term scope

/-- Check in an environment whose declarations have already been checked. -/
def Admitted.check (A : Admitted) (t T : Term) (scope : Nat := 0) : Except String Unit := do
  let term ← expression { A.names with scope } t
  let ty ← expression { A.names with scope } T
  let tyType ← kernelError (Kernel.check A.env {} ty)
  let tyType ← kernelError (Kernel.whnf A.env {} tyType)
  unless tyType.isSort do throw "the claimed type is not a type"
  let inferred ← kernelError (Kernel.check A.env {} term)
  unless (← kernelError (Kernel.isDefEq A.env {} inferred ty)) do
    throw "the inferred and claimed types differ"

/-- No axioms, unchecked declarations, metavariables, or elaborator tactics are
introduced by the comparison adapter. The environment is the same declaration
sequence supplied to the Rust checker, plus the fixed logical prelude, whose
`Prop.classical` rests on Lean's own axioms ([`withClassical`]). -/
def check (initial : Environment) (r : Request) : Except String Unit := do
  let A ← (admitted initial r.inductives r.definitions r.reserved).mapError (·.2)
  A.check r.term r.type (r.levelParams?.getD 0)

end Proverb.ProofKernel
