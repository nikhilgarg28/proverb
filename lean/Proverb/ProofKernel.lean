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

/-! ### The memory prelude (RFC 0085 `logic.val`, `logic.store`)

The only axioms the kernel admits, and only from this fixed list: no
request can declare one. `Val` is one small type, `Plain` and `Store` are
predicates on the first universe, `Val.of` encodes a value of a storable
type and `Val.of_inj` says the encoding is injective at each type. The
closure facts are the only way to prove `Plain` or `Store`. RFC 0085 gives
their model (`lean/Proverb/Machine/ValModel.lean` builds it inside Lean),
and `design/TRUST.md` lists them as `trusted.val-encoding`. -/

private def tType : Term := .sort 1
private def cPlain (t : Term) : Term := .app (.constant "Plain" []) t
private def cStore (t : Term) : Term := .app (.constant "Store" []) t
private def cVal : Term := .constant "Val" []
private def cEq (ty a b : Term) : Term := .app (.app (.app (.constant "Eq" [1]) ty) a) b
private def cOf (t s v : Term) : Term := .app (.app (.app (.constant "Val.of" []) t) s) v

/-- `cls A → (∀ x : A, cls' (B x)) → res (former A B)`, over `A : Type` and
`B : A → Type`. -/
private def former (hA hB res : Term → Term) (build : Term → Term → Term) : Term :=
  .pi tType (.pi (.pi (.bound 0) tType)
    (.pi (hA (.bound 1))
      (.pi (.pi (.bound 2) (hB (.app (.bound 2) (.bound 0))))
        (res (build (.bound 3) (.bound 2))))))

/-- The memory prelude, in admission order. -/
def memoryPrelude : List (String × Term) :=
  let sigma (A B : Term) : Term := .app (.app (.constant "PSigma" [1, 1]) A) B
  -- `(x : A) → B x`, with `A` and `B` the binders `#3` and `#2` of `former`
  -- seen from inside the new binder
  let pi (_A _B : Term) : Term := .pi (.bound 3) (.app (.bound 3) (.bound 0))
  [ ("Val", tType),
    ("Plain", .pi tType (.sort 0)),
    ("Store", .pi tType (.sort 0)),
    ("Val.of", .pi tType (.pi (cStore (.bound 0)) (.pi (.bound 1) cVal))),
    ("Val.of_inj", .pi tType (.pi (cStore (.bound 0)) (.pi (.bound 1) (.pi (.bound 2)
      (.pi (cEq cVal (cOf (.bound 3) (.bound 2) (.bound 1)) (cOf (.bound 3) (.bound 2) (.bound 0)))
        (cEq (.bound 4) (.bound 2) (.bound 1))))))),
    ("Store.val", cStore cVal),
    ("Plain.store", .pi tType (.pi (cPlain (.bound 0)) (cStore (.bound 1)))),
    ("Plain.prop", cPlain (.sort 0)),
    ("Plain.nat", cPlain (.constant "Nat" [])),
    ("Plain.int", cPlain (.constant "Int" [])),
    ("Plain.bool", cPlain (.constant "Bool" [])),
    ("Plain.unit", cPlain (.constant "PUnit" [1])),
    ("Plain.pi", former cPlain cPlain cPlain pi),
    ("Store.pi", former cPlain cStore cStore pi),
    ("Plain.sigma", former cPlain cPlain cPlain sigma),
    ("Store.sigma", former cStore cStore cStore sigma) ]

/-- The memory prelude's names: no request may declare one. -/
def memoryNames : List String := memoryPrelude.map (·.1)

private def withMemoryPrelude (initial : Environment) : Except String (Environment × List String) := do
  let mut env := initial
  let mut known := []
  for (n, t) in memoryPrelude do
    let ty ← expression known t
    let decl := Declaration.axiomDecl { name := declName n, levelParams := [], type := ty, isUnsafe := false }
    env ← match env.addDeclCore 0 0 decl none with
      | .ok e => pure e
      | .error _ => throw s!"the memory prelude's `{n}` is not admitted"
    known := known ++ [n]
  return (env, known)

/-- The inductive types, each checked by Lean's kernel as it is added, with
the names admission adds that may be named: the type, its constructors and
`T.rec`, but of a reserved type only the type; and every name it adds. -/
private def admittedInductives (initial : Environment) (inductives : List Inductive)
    (reserved : List String) : Except String (Environment × List String × List String) := do
  let (env0, known0) ← withMemoryPrelude initial
  let mut env := env0
  let mut known := known0
  let mut taken := known0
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
