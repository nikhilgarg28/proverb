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

structure Request where
  definitions : List Definition := []
  term : Term
  type : Term
  deriving Repr, Inhabited, ToJson, FromJson

/-- Only the fixed logical prelude and checked request definitions may be named.
A source spelling cannot grant access to an arbitrary constant in Lean's import. -/
def primitives : List String := [
  "Nat", "Nat.zero", "Nat.succ", "Nat.pred", "Nat.rec", "Nat.add", "Nat.mul", "Nat.sub", "Nat.div", "Nat.mod",
  "Int", "Int.ofNat", "Int.negSucc", "Int.rec",
  "Bool", "Bool.false", "Bool.true", "Bool.rec",
  "PUnit", "PUnit.unit", "PUnit.rec",
  "True", "True.intro", "False", "False.elim",
  "And", "And.intro", "And.left", "And.right",
  "Or", "Or.inl", "Or.inr", "Or.elim", "Eq", "Eq.refl", "Eq.rec",
  "Nat.le", "Nat.le.refl", "Nat.le.step", "Nat.le.rec",
  "PSigma", "PSigma.mk", "PSigma.fst", "PSigma.snd"]

private def declName (n : String) : Name := Name.str `ProverbChecked n
private def level (n : Nat) : Level := (List.range n).foldl (fun l _ => .succ l) .zero

private partial def expression (known : List String) : Term → Except String Expr
  | .sort u => return .sort (level u)
  | .bound i => return .bvar i
  | .constant n us => do
    let name ← if primitives.contains n then pure (String.toName n)
      else if known.contains n then pure (declName n)
      else throw s!"unknown logical constant {n}"
    if known.contains n && !us.isEmpty then throw s!"ordinary definition {n} has no universe parameters"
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

private def admitted (initial : Environment) (definitions : List Definition) :
    Except String (Environment × List String) := do
  let mut env := initial
  let mut known := []
  for d in definitions do
    if known.contains d.name || primitives.contains d.name then
      throw s!"duplicate logical definition {d.name}"
    let ty ← expression known d.type
    let value ← expression known d.value
    let decl := if d.opaqueBody then Declaration.opaqueDecl {
        name := declName d.name, levelParams := [], type := ty, value, isUnsafe := false }
      else Declaration.defnDecl {
        name := declName d.name, levelParams := [], type := ty, value,
        hints := .regular 0, safety := .safe }
    env ← kernelError (env.addDeclCore 0 0 decl none)
    known := known ++ [d.name]
  return (env,known)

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
def infer (initial : Environment) (definitions : List Definition) (term : Term) : Except String Term := do
  let (env,known) ← admitted initial definitions
  let expression ← expression known term
  represented known (← kernelError (Kernel.check env {} expression))

/-- No axioms, unchecked declarations, metavariables, or elaborator tactics are
introduced by the comparison adapter. The environment is the same declaration
sequence supplied to the Rust checker, plus the fixed logical prelude. -/
def check (initial : Environment) (r : Request) : Except String Unit := do
  let (env,known) ← admitted initial r.definitions
  let term ← expression known r.term
  let ty ← expression known r.type
  let tyType ← kernelError (Kernel.check env {} ty)
  let tyType ← kernelError (Kernel.whnf env {} tyType)
  unless tyType.isSort do throw "the claimed type is not a type"
  let inferred ← kernelError (Kernel.check env {} term)
  unless (← kernelError (Kernel.isDefEq env {} inferred ty)) do
    throw "the inferred and claimed types differ"

end Proverb.ProofKernel
