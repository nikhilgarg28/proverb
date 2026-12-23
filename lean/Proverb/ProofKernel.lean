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
  /-- Admitted once the program's first `after` definitions are, so that
  its constructors may name them; absent, before every definition
  (`core.syntax.decls`). Inductives admitted at the same point are
  admitted in list order. -/
  after : Option Nat := none
  deriving Repr, Inhabited, FromJson

/-- As the compiler writes it: no `after` when it is absent. -/
instance : ToJson Inductive where
  toJson i := Json.mkObj <|
    [("name", toJson i.name), ("params", toJson i.params), ("type", toJson i.type),
     ("ctors", toJson i.ctors)] ++ (i.after.map fun a => [("after", toJson a)]).getD []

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
  "PSigma", "PSigma.mk", "PSigma.fst", "PSigma.snd"]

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

private def tType : Term := .sort 1
/-! ### Function extensionality (`logic.funext`)

Use Lean's theorem for ordinary maps and for maps from a small index to
semantic records. Neither instance adds a new axiom. -/

private def mapExtType (u : Nat) : Term :=
  let eq := fun ty a b => Term.app (.app (.app (.constant "Eq" [u]) ty) a) b
  .pi tType (.pi (.sort u) (.pi (.pi (.bound 1) (.bound 1)) (.pi (.pi (.bound 2) (.bound 2))
    (.pi (.pi (.bound 3) (eq (.bound 3) (.app (.bound 2) (.bound 0)) (.app (.bound 1) (.bound 0))))
      (eq (.pi (.bound 4) (.bound 4)) (.bound 2) (.bound 1))))))

def funextType : Term := mapExtType 1
def semanticFunextType : Term := mapExtType 2

private def addMapExt (initial : Environment) (known : List String) (name : String) (u : Nat) :
    Except String (Environment × List String) := do
  let ty ← expression known (mapExtType u)
  let body := mkAppN (.const ``funext [level 1, level u])
    #[.bvar 4, .lam `x (.bvar 4) (.bvar 4) .default, .bvar 2, .bvar 1, .bvar 0]
  -- the binders' types, read off the admitted type
  let rec lams : Expr → Nat → Expr → Expr
    | .forallE n d b bi, k + 1, v => .lam n d (lams b k v) bi
    | _, _, v => v
  let value := lams ty 5 body
  let decl := Declaration.thmDecl { name := declName name, levelParams := [], type := ty, value }
  match initial.addDeclCore 0 0 decl none with
  | .ok e => return (e, known ++ [name])
  | .error _ => throw "the kernel's `funext` is not admitted"

private def withExtensionality (initial : Environment) (known : List String) :
    Except String (Environment × List String) := do
  let (env, names) ← addMapExt initial known "funext" 1
  addMapExt env names "semanticFunext" 2

/-- What admission has added so far: the environment, the names that may
be named, and every name added. -/
private structure Admitting where
  env : Environment
  known : List String
  taken : List String

/-- One inductive type, checked by Lean's kernel as it is added, with the
names admission adds that may be named: the type, its constructors and
`T.rec`, but of a reserved type only the type; and every name it adds. -/
private def admitInductive (s : Admitting) (reserved : List String) (i : Inductive) :
    Except String Admitting := do
  let mut env := s.env
  let mut known := s.known
  let mut taken := s.taken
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
  return { env, known, taken }

/-- The inductive types admitted just before definition `k`, or after the
last when `k` is their number. -/
private def inductivesAt (inductives : List Inductive) (k : Nat) : List Inductive :=
  inductives.filter (·.after.getD 0 == k)

/-- Each inductive type is admitted after no more definitions than there
are; those admitted at the same point come in list order. -/
private def inAdmissionOrder (inductives : List Inductive) (n : Nat) : Bool :=
  inductives.all (·.after.getD 0 ≤ n)

/-- The inductive types admitted before definition `k`, or after the last. -/
private def admitInductivesAt (s : Admitting) (inductives : List Inductive) (reserved : List String)
    (k : Nat) : Except String Admitting :=
  (inductivesAt inductives k).foldlM (fun s i => admitInductive s reserved i) s

/-- One definition, after those before it. -/
private def admitDefinition (s : Admitting) (named : Bool) (d : Definition)
    (detail : Bool := false) : Except String Admitting := do
  if s.known.contains d.name || s.taken.contains d.name || primitives.contains d.name then
    throw s!"duplicate logical definition {d.name}"
  let ty ← expression s.known d.type
  let value ← expression s.known d.value
  let decl := if d.opaqueBody then Declaration.opaqueDecl {
      name := declName d.name, levelParams := [], type := ty, value, isUnsafe := false }
    else Declaration.defnDecl {
      name := declName d.name, levelParams := [], type := ty, value,
      hints := .regular 0, safety := .safe }
  let env ← if detail then kernelError (s.env.addDeclCore 0 0 decl none) else
    match s.env.addDeclCore 0 0 decl none with
    | .ok e => pure e
    | .error _ =>
      throw (if named then s!"`{d.name}` is not admitted"
        else "Lean kernel rejected the declaration, term, or type")
  return { s with env, known := s.known ++ [d.name] }

private def admitted (initial : Environment) (inductives : List Inductive) (definitions : List Definition)
    (named : Bool := false) (reserved : List String := []) : Except String (Environment × List String) := do
  unless inAdmissionOrder inductives definitions.length do
    throw "an inductive is admitted after more definitions than there are"
  let (env, known) ← withExtensionality initial []
  let mut s : Admitting := { env, known, taken := known }
  for (d, k) in definitions.zipIdx do
    s ← admitInductivesAt s inductives reserved k
    s ← admitDefinition s named d
  s ← admitInductivesAt s inductives reserved definitions.length
  return (s.env, s.known)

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
  let types {α : Type} (r : Except String α) : Except (String × String) α :=
    r.mapError fun e => ("", s!"the logical types are not admitted: {e}")
  unless inAdmissionOrder inductives definitions.length do
    types (.error "one is admitted after more definitions than there are" : Except String Unit)
  let (env, known) ← types (withExtensionality initial [])
  let mut s : Admitting := { env, known, taken := known }
  for (d, k) in definitions.zipIdx do
    s ← types (admitInductivesAt s inductives reserved k)
    s ← (admitDefinition s false d (detail := true)).mapError fun e =>
      (d.name, s!"`{d.name}` is not admitted: {e}")
  let _ ← types (admitInductivesAt s inductives reserved definitions.length)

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
sequence supplied to the Rust checker, plus the fixed logical prelude. -/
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
