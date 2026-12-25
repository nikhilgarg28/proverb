import Proverb.TermStore

/-!
A whole library's logical declarations, proofs included, given to Lean's
kernel (`cargo xtask diff-library`).

`Proverb.ProofKernel.check` compares verdicts on one small request at a time,
each in a new environment. This checks what the compiler's kernel ends up
with after admitting a library, so it doesn't depend on how that kernel got
there: which worker checked a definition, or what it remembered from the one
before. The declarations come in the order they were admitted, their terms in
one stored store (`Proverb.TermStore`), and keep their sharing here.
-/
namespace Proverb.ProofLibrary
open Lean Proverb.ProofKernel Proverb.ProofKernel.Store

/-- A term by its id in the store. -/
abbrev Id := Nat

structure Ctor where
  name : String
  type : Id
  deriving FromJson

/-- As `ProofKernel.Inductive`. -/
structure Inductive where
  name : String
  params : Nat
  type : Id
  ctors : List Ctor
  after : Option String
  deriving FromJson

/-- As `ProofKernel.Definition`. -/
structure Definition where
  name : String
  type : Id
  value : Id
  opaqueBody : Bool
  deriving FromJson

structure Library where
  inductives : List Inductive
  definitions : List Definition
  reserved : List String
  /-- Definitions that are wrong: each must be refused after all the others.
  They show that this check can fail. -/
  wrong : List Definition
  deriving FromJson

/-- The expression of each term translated so far. A term that may be named
once may always be, so an entry stays right as declarations are added. -/
abbrev Translate := StateT (Std.HashMap Id Expr) (Except String)

partial def expression (s : Store) (names : Names) (id : Id) : Translate Expr := do
  if let some e := (← get).get? id then return e
  let some n := s.nodes[id]? | throw s!"the store has no term {id}"
  let sub (i : UInt32) := expression s names i.toNat
  let e ←
    if n.tag == tagSort then pure (.sort (level n.a.toNat))
    else if n.tag == tagBound then pure (.bvar n.a.toNat)
    else if n.tag == tagConstant then
      names.constant s.names[n.a.toNat]! (s.lists[n.b.toNat]!.toList.map (·.toNat))
    else if n.tag == tagApp then return .app (← sub n.a) (← sub n.b)
    else if n.tag == tagLam then return .lam `x (← sub n.a) (← sub n.b) .default
    else if n.tag == tagPi then return .forallE `x (← sub n.a) (← sub n.b) .default
    else if n.tag == tagLetE then
      return .letE `x (← sub n.a) (← sub n.b) (← sub n.c) false
    else if n.tag == tagNat then natural s.names[n.a.toNat]!
    else throw s!"the term {id} is not a kernel term"
  modify (·.insert id e)
  return e

/-- `e` with every `let` replaced by its body at its value. -/
partial def inlineLets (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  if let some r := (← get).get? e then return r
  let r ← match e with
    | .app f a => return .app (← inlineLets f) (← inlineLets a)
    | .lam x t b i => return .lam x (← inlineLets t) (← inlineLets b) i
    | .forallE x t b i => return .forallE x (← inlineLets t) (← inlineLets b) i
    | .letE _ _ v b _ => return (← inlineLets b).instantiate1 (← inlineLets v)
    | e => pure e
  modify (·.insert e r)
  return r

/-- One more than the height of anything `value` names: Lean's own order for
unfolding, without which it unfolds the wrong side of a comparison first. -/
def height (env : Environment) (value : Expr) : UInt32 :=
  value.getUsedConstants.foldl (init := 0) (fun h c =>
    match env.constants.find?' c with
    | some (.defnInfo d) => match d.hints with
      | .regular n => max h n
      | _ => h
    | _ => h) + 1

/-- The limit on one check, in Lean's heartbeats: well above what any
definition of std takes. -/
def limit : USize := 1000000

/-- `A.define`, limited. The heartbeats of a thread add up, so each check has
its own thread. -/
def limited (A : Admitted) (d : Definition) (type value : Expr) : Except String Admitted :=
  (Task.spawn (prio := .dedicated) fun _ =>
    A.define d.name type value d.opaqueBody (.regular (height A.env value)) limit).get

/-- Adds a definition. Lean's kernel compares two numerals at once only where
no variable stands for one, and counts down from them otherwise. So a proof
that names `2 ^ 128` by a `let` can run out of time, and is then checked with
its `let`s inlined, which is the same proof. -/
def define (s : Store) (A : Admitted) (d : Definition) : Translate Admitted := do
  let type ← expression s A.names d.type
  let value ← expression s A.names d.value
  match limited A d type value with
  | .error e =>
    if e != outOfTime then throw e
    limited A d type ((inlineLets value).run' {})
  | .ok A => return A

def induct (s : Store) (reserved : List String) (A : Admitted) (i : Inductive) :
    Translate Admitted := do
  let type ← expression s A.names i.type
  let ctors ← i.ctors.mapM fun c => return (c.name, ← expression s (A.inside i.name) c.type)
  A.induct reserved i.name i.params type ctors

/-- Every declaration in order, as `ProofKernel.admitted` orders them, then
that each wrong one is refused. An error names the declaration it is at. -/
def check (initial : Environment) (s : Store) (l : Library) : Except String Unit := do
  let mut after : Std.HashMap String (Array Inductive) := {}
  for i in l.inductives do
    after := after.alter (i.after.getD "") fun is => some ((is.getD #[]).push i)
  let mut A ← Admitted.start initial
  let mut seen : Std.HashMap Id Expr := {}
  let mut placed := 0
  for d in none :: l.definitions.map some do
    if let some d := d then
      (A, seen) ← ((define s A d).run seen).mapError (s!"`{d.name}`: {·}")
    for i in after.getD ((d.map (·.name)).getD "") #[] do
      (A, seen) ← ((induct s l.reserved A i).run seen).mapError (s!"`{i.name}`: {·}")
      placed := placed + 1
  unless placed == l.inductives.length do
    throw "an inductive declaration follows no definition"
  for d in l.wrong do
    match (define s A d).run seen with
    | .ok _ => throw s!"`{d.name}` is wrong and was accepted"
    | .error e => unless e == rejected do throw s!"`{d.name}` is wrong, but not refused for it: {e}"

end Proverb.ProofLibrary
