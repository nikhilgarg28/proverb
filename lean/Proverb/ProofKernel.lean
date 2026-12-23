import Lean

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

/-- An inductive type in `Type`, with no indices: its type is a Pi type over
its `params` parameters ending in `Type` (RFC 0031). Admission adds the type,
its constructors and its recursor `T.rec`, whose one universe parameter is
the motive's. -/
structure Inductive where
  name : String
  params : Nat
  type : Term
  ctors : List Ctor
  deriving Repr, Inhabited, ToJson, FromJson

structure Request where
  /-- Admitted in order, before the definitions. -/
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
  "Prop.classical", "Prop.classical.law"]

/-- A checked name in Lean: each dot of `n` is a component, so the recursor
`T.rec` Lean generates for `T` is the name written `T.rec`. -/
private def declName (n : String) : Name := (n.splitOn ".").foldl Name.str `ProverbChecked
private def level (n : Nat) : Level := (List.range n).foldl (fun l _ => .succ l) .zero

/-- `T.rec`, or `T.rec_k` of a nested occurrence's auxiliary type: the
names that take the motive's universe. -/
private def recursorName (n : String) : Bool :=
  match (n.splitOn ".").getLast? with
  | some "rec" => true
  | some last => match last.dropPrefix? "rec_" with
    | some k => !k.isEmpty && k.toString.all Char.isDigit
    | none => false
  | none => false

private partial def expression (known : List String) : Term → Except String Expr
  | .sort u => return .sort (level u)
  | .bound i => return .bvar i
  | .constant n us => do
    let name ← if primitives.contains n then pure (String.toName n)
      else if known.contains n then pure (declName n)
      else throw s!"unknown logical constant {n}"
    if known.contains n && !us.isEmpty && !recursorName n then
      throw s!"ordinary definition {n} has no universe parameters"
    return .const name (us.map level)
  | .app f a => return .app (← expression known f) (← expression known a)
  | .lam a b => return .lam `x (← expression known a) (← expression known b) .default
  | .pi a b => return .forallE `x (← expression known a) (← expression known b) .default
  | .letE a v b => return .letE `x (← expression known a) (← expression known v) (← expression known b) false
  | .nat n => do
    let some value := n.toNat? | throw "invalid natural literal"
    unless !n.isEmpty && n.toList.all Char.isDigit do throw "invalid natural literal"
    return .lit (.natVal value)

private def kernelError {α : Type} : Except Kernel.Exception α → Except String α
  | .ok a => .ok a
  | .error _ => .error "Lean kernel rejected the declaration, term, or type"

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

/-- The inductive types, each checked by Lean's kernel as it is added, with
the names admission adds that may be named: the type, its constructors and
`T.rec`, but of a reserved type only the type; and every name it adds. -/
private def admittedInductives (initial : Environment) (inductives : List Inductive)
    (reserved : List String) : Except String (Environment × List String × List String) := do
  let mut env ← withClassical initial
  let mut known := []
  let mut taken := []
  for i in inductives do
    let names := i.name :: (i.ctors.map (·.name))
    for n in names ++ [i.name ++ ".rec"] do
      if taken.contains n || primitives.contains n then
        throw s!"duplicate logical definition {n}"
    for c in i.ctors do
      unless c.name.startsWith (i.name ++ ".") do
        throw s!"the constructor {c.name} is not named in {i.name}"
    let ty ← expression known i.type
    let known' := known ++ [i.name]
    let ctors ← i.ctors.mapM fun c => do
      pure { name := declName c.name, type := ← expression known' c.type : Constructor }
    let decl := Declaration.inductDecl [] i.params [{ name := declName i.name, type := ty, ctors }] false
    env ← kernelError (env.addDeclCore 0 0 decl none)
    -- a nested occurrence is an auxiliary type of the block, whose
    -- recursor Lean's kernel names `T.rec_k`
    let auxRecs := (List.range 64).filterMap fun k =>
      let n := s!"{i.name}.rec_{k + 1}"
      if (env.constants.find?' (declName n)).isSome then some n else none
    for n in auxRecs do
      if taken.contains n || primitives.contains n then
        throw s!"duplicate logical definition {n}"
    let recs := (i.name ++ ".rec") :: auxRecs
    taken := taken ++ names ++ recs
    known := known ++ (if reserved.contains i.name then [i.name] else names ++ recs)
  return (env, known, taken)

private def admitted (initial : Environment) (inductives : List Inductive) (definitions : List Definition)
    (named : Bool := false) (reserved : List String := []) : Except String (Environment × List String) := do
  let (env0, known0, taken) ← admittedInductives initial inductives reserved
  let mut env := env0
  let mut known := known0
  for d in definitions do
    if known.contains d.name || taken.contains d.name || primitives.contains d.name then
      throw s!"duplicate logical definition {d.name}"
    let ty ← expression known d.type
    let value ← expression known d.value
    let decl := if d.opaqueBody then Declaration.opaqueDecl {
        name := declName d.name, levelParams := [], type := ty, value, isUnsafe := false }
      else Declaration.defnDecl {
        name := declName d.name, levelParams := [], type := ty, value,
        hints := .regular 0, safety := .safe }
    env ← match env.addDeclCore 0 0 decl none with
      | .ok e => pure e
      | .error _ =>
        throw (if named then s!"`{d.name}` is not admitted"
          else "Lean kernel rejected the declaration, term, or type")
    known := known ++ [d.name]
  return (env,known)

/-- The program's logical types and definitions are admitted, in order; an
error names the first definition that is not (`core.syntax.decls`). -/
def admits (initial : Environment) (inductives : List Inductive) (definitions : List Definition)
    (reserved : List String := []) : Except String Unit := do
  let _ ← admitted initial inductives definitions (named := true) (reserved := reserved)
  return ()

/-- `admits`, with the declaration an error is at: the inductive types
together (`""`), or the first definition not admitted, by name, as the
core reports it (`core.syntax.decls`). -/
def admitsAt (initial : Environment) (inductives : List Inductive) (definitions : List Definition)
    (reserved : List String := []) : Except (String × String) Unit := do
  let (env0, known0, taken) ← match admittedInductives initial inductives reserved with
    | .ok r => pure r
    | .error e => throw ("", s!"the logical types are not admitted: {e}")
  let mut env := env0
  let mut known := known0
  for d in definitions do
    let named {α : Type} (r : Except String α) : Except (String × String) α :=
      r.mapError fun e => (d.name, s!"`{d.name}` is not admitted: {e}")
    if known.contains d.name || taken.contains d.name || primitives.contains d.name then
      named (.error s!"duplicate logical definition {d.name}" : Except String Unit)
    let ty ← named (expression known d.type)
    let value ← named (expression known d.value)
    let decl := if d.opaqueBody then Declaration.opaqueDecl {
        name := declName d.name, levelParams := [], type := ty, value, isUnsafe := false }
      else Declaration.defnDecl {
        name := declName d.name, levelParams := [], type := ty, value,
        hints := .regular 0, safety := .safe }
    env ← named (kernelError (env.addDeclCore 0 0 decl none))
    known := known ++ [d.name]

private def numeral (u : Level) : Except String Nat := do
  let some n := u.normalize.toNat | throw "inferred universe is not a represented numeral"
  return n

private partial def represented (known : List String) : Expr → Except String Term
  | .sort u => return .sort (← numeral u)
  | .bvar i => return .bound i
  | .const name levels => do
    let name ← if let some n := known.find? (fun n => declName n == name) then pure n
      else if let some n := primitives.find? (fun n => String.toName n == name) then pure n
      else throw "inferred type names an unrepresented declaration"
    return .constant name (← levels.mapM numeral)
  | .app f a => return .app (← represented known f) (← represented known a)
  | .lam _ a b _ => return .lam (← represented known a) (← represented known b)
  | .forallE _ a b _ => return .pi (← represented known a) (← represented known b)
  | .letE _ a v b _ => return .letE (← represented known a) (← represented known v) (← represented known b)
  | .lit (.natVal n) => return .nat (toString n)
  | .mdata _ e => represented known e
  | _ => throw "inferred type has an unrepresented expression form"

/-- Native-kernel type inference for a checked closed term. This constructs a
candidate type, never an unchecked declaration or a new proof assumption. -/
def infer (initial : Environment) (definitions : List Definition) (term : Term)
    (inductives : List Inductive := []) (reserved : List String := []) : Except String Term := do
  let (env,known) ← admitted initial inductives definitions (reserved := reserved)
  let expression ← expression known term
  represented known (← kernelError (Kernel.check env {} expression))

/-- No axioms, unchecked declarations, metavariables, or elaborator tactics are
introduced by the comparison adapter. The environment is the same declaration
sequence supplied to the Rust checker, plus the fixed logical prelude, whose
`Prop.classical` rests on Lean's own axioms ([`withClassical`]). -/
def check (initial : Environment) (r : Request) : Except String Unit := do
  let (env,known) ← admitted initial r.inductives r.definitions (reserved := r.reserved)
  let term ← expression known r.term
  let ty ← expression known r.type
  let tyType ← kernelError (Kernel.check env {} ty)
  let tyType ← kernelError (Kernel.whnf env {} tyType)
  unless tyType.isSort do throw "the claimed type is not a type"
  let inferred ← kernelError (Kernel.check env {} term)
  unless (← kernelError (Kernel.isDefEq env {} inferred ty)) do
    throw "the inferred and claimed types differ"

end Proverb.ProofKernel
