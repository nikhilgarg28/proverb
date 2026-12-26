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

inductive Term where
  | sort (level : Nat)
  | bound (index : Nat)
  | constant (name : String) (levels : List Nat)
  | app (fn arg : Term)
  | lam (domain body : Term)
  | pi (domain body : Term)
  | letE (type value body : Term)
  | nat (value : String)
  deriving Repr, BEq, Inhabited, ToJson, FromJson

structure Definition where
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

A logical type is in `Type`, or in `Type 1` for a record over types, with no
indices: its type is a Pi type over its `params` parameters ending in that
universe (RFC 0031). Its recursor `T.rec` has one universe parameter, the
motive's.

A declared proposition is in `Prop`: its type is a Pi type over its `params`
parameters, then its indices, ending in `Prop` (RFC 0070). Its recursor
proves only propositions and has no universe parameter. It is not nested in
another declaration's arguments. -/
structure Inductive where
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
  ProofKernel.groups (·.name) (·.group) fun a b => a.params == b.params && a.after == b.after

structure Request where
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

/-- `T.rec`, or `T.rec_k` of a nested occurrence's auxiliary type: the
names that take the motive's universe. -/
private def recursorName (n : String) : Bool :=
  match (n.splitOn ".").getLast? with
  | some "rec" => true
  | some last => match last.dropPrefix? "rec_" with
    | some k => !k.isEmpty && k.toString.all Char.isDigit
    | none => false
  | none => false

/-- What a request may name so far. -/
structure Names where
  /-- The names that may be used. -/
  known : List String := []
  /-- The recursors of declared propositions among them, with the number of
  universe parameters Lean's has. Lean lets a few propositions eliminate
  into any type; here none does, so each parameter is always 0. -/
  propRecs : List (String × Nat) := []
  /-- Every name taken, usable or not (a reserved type's constructors). -/
  taken : List String := primitives

/-- The constant `n` at universes `us`, if `names` lets it be named. -/
def Names.constant (names : Names) (n : String) (us : List Nat) : Except String Expr := do
  let name ← if primitives.contains n then pure (String.toName n)
    else if names.known.contains n then pure (declName n)
    else throw s!"unknown logical constant {n}"
  if let some universes := names.propRecs.lookup n then
    unless us.isEmpty do throw s!"wrong universe arity for {n}"
    return .const name (List.replicate universes .zero)
  if names.known.contains n && !us.isEmpty && !recursorName n then
    throw s!"ordinary definition {n} has no universe parameters"
  return .const name (us.map level)

/-- The numeral written `n`. -/
def natural (n : String) : Except String Expr := do
  let some value := n.toNat? | throw "invalid natural literal"
  unless !n.isEmpty && n.toList.all Char.isDigit do throw "invalid natural literal"
  return .lit (.natVal value)

private partial def expression (names : Names) : Term → Except String Expr
  | .sort u => return .sort (level u)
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
parameters, any indices, then `Prop`. A logical type's is `Type` or `Type 1`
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
  if rest == .sort (level 1) || rest == .sort (level 2) then return false
  if result rest == .sort (level 0) then return true
  throw s!"{name} is neither a type without indices nor a proposition"

/-- The declarations admitted so far. -/
structure Admitted where
  env : Environment
  names : Names := {}

/-- What the constructors of the types `names`, declared together, may name. -/
def Admitted.inside (A : Admitted) (names : List String) : Names :=
  { A.names with known := A.names.known ++ names }

/-! ### Function extensionality (`logic.funext`)

Use Lean's theorem for ordinary maps and for maps from a small index to
semantic records. Neither instance adds a new axiom. -/

private def mapExtType (u : Nat) : Term :=
  let eq := fun ty a b => Term.app (.app (.app (.constant "Eq" [u]) ty) a) b
  .pi (.sort 1) (.pi (.sort u) (.pi (.pi (.bound 1) (.bound 1)) (.pi (.pi (.bound 2) (.bound 2))
    (.pi (.pi (.bound 3) (eq (.bound 3) (.app (.bound 2) (.bound 0)) (.app (.bound 1) (.bound 0))))
      (eq (.pi (.bound 4) (.bound 4)) (.bound 2) (.bound 1))))))

def funextType : Term := mapExtType 1
def semanticFunextType : Term := mapExtType 2

private def Admitted.addMapExt (A : Admitted) (name : String) (u : Nat) : Except String Admitted := do
  let ty ← expression A.names (mapExtType u)
  let body := mkAppN (.const ``funext [level 1, level u])
    #[.bvar 4, .lam `x (.bvar 4) (.bvar 4) .default, .bvar 2, .bvar 1, .bvar 0]
  -- the binders' types, read off the admitted type
  let rec lams : Expr → Nat → Expr → Expr
    | .forallE n d b bi, k + 1, v => .lam n d (lams b k v) bi
    | _, _, v => v
  let value := lams ty 5 body
  let decl := Declaration.thmDecl { name := declName name, levelParams := [], type := ty, value }
  match A.env.addDeclCore 0 0 decl none with
  | .ok env => return { env, names := { A.names with
      known := A.names.known ++ [name], taken := A.names.taken ++ [name] } }
  | .error _ => throw "the kernel's `funext` is not admitted"

/-- Nothing admitted yet but the fixed prelude. -/
def Admitted.start (initial : Environment) : Except String Admitted := do
  let A : Admitted := { env := ← withClassical initial }
  (← A.addMapExt "funext" 1).addMapExt "semanticFunext" 2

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
several declared together, each with its name, its constructors and `T.rec`,
but of a reserved type only its name may be used. -/
def Admitted.induct (A : Admitted) (reserved : List String) (params : Nat)
    (types : List Declared) : Except String Admitted := do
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
  let env ← kernelError (A.env.addDeclCore 0 0 (.inductDecl [] params declared false) none)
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
    propRecs := A.names.propRecs ++ (if prop then recs.map fun n => (n, universes n) else [])
    taken := A.names.taken ++ types.flatMap all ++ auxRecs } }

/-- Adds a definition, checked by Lean's kernel. `hints` says what Lean
unfolds first and never changes an answer; `heartbeats` limits the check, 0
for no limit (`outOfTime`). -/
def Admitted.define (A : Admitted) (name : String) (type value : Expr) (opaqueBody : Bool)
    (hints : ReducibilityHints := .regular 0) (heartbeats : USize := 0) :
    Except String Admitted := do
  if A.names.taken.contains name then throw s!"duplicate logical definition {name}"
  let decl := if opaqueBody then Declaration.opaqueDecl {
      name := declName name, levelParams := [], type, value, isUnsafe := false }
    else Declaration.defnDecl {
      name := declName name, levelParams := [], type, value, hints, safety := .safe }
  let env ← kernelError (A.env.addDeclCore heartbeats 0 decl none)
  return { env, names := { A.names with
    known := A.names.known ++ [name], taken := A.names.taken ++ [name] } }

private def Admitted.addInductive (A : Admitted) (reserved : List String)
    (types : List Inductive) : Except String Admitted := do
  let inside := A.inside (types.map (·.name))
  let declared ← types.mapM fun i => return {
    name := i.name, type := ← expression A.names i.type
    ctors := ← i.ctors.mapM fun c => return (c.name, ← expression inside c.type) : Declared }
  A.induct reserved ((types.head?.map (·.params)).getD 0) declared

private def Admitted.addDefinition (A : Admitted) (d : Definition) : Except String Admitted := do
  A.define d.name (← expression A.names d.type) (← expression A.names d.value) d.opaqueBody

/-- Every declaration in order: the inductives that name no definition, then
each definition followed by the inductives admitted after it. An error names
the declaration it is at, `""` for an inductive. -/
private def admitted (initial : Environment) (inductives : List Inductive)
    (definitions : List Definition) (reserved : List String) :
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
      unless definitions.any (·.name == d) do
        throw ("", s!"the logical types are not admitted: {i.name} follows no definition {d}")
  let mut A ← add (← (Admitted.start initial).mapError fun e => ("", e)) none
  for d in definitions do
    A ← (A.addDefinition d).mapError fun e => (d.name, s!"`{d.name}` is not admitted: {e}")
    A ← add A (some d.name)
  return A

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

private def numeral (u : Level) : Except String Nat := do
  let some n := u.normalize.toNat | throw "inferred universe is not a represented numeral"
  return n

private partial def represented (names : Names) : Expr → Except String Term
  | .sort u => return .sort (← numeral u)
  | .bvar i => return .bound i
  | .const name levels => do
    let name ← if let some n := names.known.find? (fun n => declName n == name) then pure n
      else if let some n := primitives.find? (fun n => String.toName n == name) then pure n
      else throw "inferred type names an unrepresented declaration"
    if (names.propRecs.lookup name).isSome then return .constant name []
    return .constant name (← levels.mapM numeral)
  | .app f a => return .app (← represented names f) (← represented names a)
  | .lam _ a b _ => return .lam (← represented names a) (← represented names b)
  | .forallE _ a b _ => return .pi (← represented names a) (← represented names b)
  | .letE _ a v b _ => return .letE (← represented names a) (← represented names v) (← represented names b)
  | .lit (.natVal n) => return .nat (toString n)
  | .mdata _ e => represented names e
  | _ => throw "inferred type has an unrepresented expression form"

/-- Native-kernel type inference for a checked closed term. This constructs a
candidate type, never an unchecked declaration or a new proof assumption. -/
def infer (initial : Environment) (definitions : List Definition) (term : Term)
    (inductives : List Inductive := []) (reserved : List String := []) : Except String Term := do
  let A ← (admitted initial inductives definitions reserved).mapError (·.2)
  let expression ← expression A.names term
  represented A.names (← kernelError (Kernel.check A.env {} expression))

/-- No axioms, unchecked declarations, metavariables, or elaborator tactics are
introduced by the comparison adapter. The environment is the same declaration
sequence supplied to the Rust checker, plus the fixed logical prelude, whose
`Prop.classical` rests on Lean's own axioms ([`withClassical`]). -/
def check (initial : Environment) (r : Request) : Except String Unit := do
  let { env, names } ← (admitted initial r.inductives r.definitions r.reserved).mapError (·.2)
  let term ← expression names r.term
  let ty ← expression names r.type
  let tyType ← kernelError (Kernel.check env {} ty)
  let tyType ← kernelError (Kernel.whnf env {} tyType)
  unless tyType.isSort do throw "the claimed type is not a type"
  let inferred ← kernelError (Kernel.check env {} term)
  unless (← kernelError (Kernel.isDefEq env {} inferred ty)) do
    throw "the inferred and claimed types differ"

end Proverb.ProofKernel
