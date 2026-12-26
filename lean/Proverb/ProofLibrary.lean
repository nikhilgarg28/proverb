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

The judgements that checking function bodies rests on follow, each closed
over its context. They define nothing.
-/
namespace Proverb.ProofLibrary
open Lean Proverb.ProofKernel Proverb.ProofKernel.Store

/-- A term by its id in the store. -/
abbrev Id := UInt32

instance : FromJson Id where
  fromJson? j := do
    let n : Nat ← fromJson? j
    if n < 2 ^ 32 then pure n.toUInt32 else throw s!"{n} is no id"

structure Ctor where
  name : String
  type : Id
  deriving FromJson

/-- As `ProofKernel.Inductive`. -/
structure Inductive where
  levelParams? : Option Nat := none
  name : String
  params : Nat
  type : Id
  ctors : List Ctor
  after : Option String
  deriving FromJson

/-- What the compiler's kernel accepted while it checked `at`: a closed term
at a closed type. An equality is its proof by reflexivity. -/
structure Judgement where
  levelParams? : Option Nat := none
  «at» : String
  term : Id
  type : Id
  deriving FromJson

/-- As `ProofKernel.Definition`. -/
structure Definition where
  levelParams? : Option Nat := none
  name : String
  type : Id
  value : Id
  opaqueBody : Bool
  deriving FromJson

structure Declarations where
  inductives : List Inductive
  definitions : List Definition
  reserved : List String
  deriving FromJson

/-- A program after the library: its own declarations and judgements. -/
structure Program extends Declarations where
  name : String
  judgements : Array Judgement
  deriving FromJson

structure Library extends Declarations where
  /-- Definitions that are wrong: each must be refused after all the others.
  They show that this check can fail. -/
  wrong : List Definition
  judgements : Array Judgement
  /-- The declarations with a judgement that may run out of time, and does. -/
  unfinished : List String
  /-- Each is checked after the library alone. -/
  programs : Array Program
  deriving FromJson

/-- What was translated. Each program goes on from the library's, so these
maps are persistent. -/
structure Seen where
  /-- The expression of each term translated so far. A term that may be named
  once may always be, so an entry stays right as declarations are added. -/
  terms : PersistentHashMap Id Expr := {}
  /-- Each transparent definition by its type and value. -/
  bodies : PersistentHashMap (Expr × Expr) Expr := {}
  /-- What stands for a definition: the first one with its type and value,
  where that is another. Std has `Int.add` under several names. Lean would
  unfold both to compare them, and a sum with `2 ^ 64` may then be counted
  out. -/
  same : PersistentHashMap String Expr := {}

abbrev Translate := StateT Seen (Except String)

partial def expression (s : Store) (names : Names) (id : Id) : Translate Expr := do
  if let some e := (← get).terms.find? id then return e
  unless s.has .term id do throw s!"the store has no term {id}"
  let other {α} : Translate α := throw s!"the term {id} is not a kernel term"
  let constant (c : Option (String × List Univ)) : Translate Expr := do
    let some (name, levels) := c | other
    if levels.isEmpty then
      if let some e := (← get).same.find? name then return e
    names.constant name levels
  let e ←
    if kindOf id == tagSort then do
      let some u := readLevel s (payload id).toNat | other
      pure (.sort (← u.toLevel names.scope))
    else if kindOf id == tagBound then pure (.bvar (payload id).toNat)
    else if kindOf id == tagConstant then constant (nearConstant s id)
    else if kindOf id == tagNat then
      let some digits := digitsOf s id | other
      natural digits
    else do
      let some n := s.byId.get? id | other
      if n.tag == tagFarConstant then
        constant (constantOf s n.operands[0]! n.operands[1]!)
      else if kindOf n.tag > tagLetE then other
      else
        let parts ← n.operands.toList.mapM (expression s names)
        if n.tag == tagLam then
          let [d, b] := parts | other
          pure (.lam `x d b .default)
        else if n.tag == tagPi then
          let [d, b] := parts | other
          pure (.forallE `x d b .default)
        else if n.tag == tagLetE then
          let [t, v, b] := parts | other
          pure (.letE `x t v b false)
        else
          let f :: args := parts | other
          pure (args.foldl .app f)
  modify fun s => { s with terms := s.terms.insert id e }
  return e

structure Inlined where
  /-- What each term so far became. -/
  terms : Std.HashMap Expr Expr := {}
  binders : Nat := 0

/-- `e`, which has no loose variable, with every `let` replaced by its body
at its value. Each binder is a free variable on the way, so a value has no
loose variable either and its copies stay one shared term. Otherwise each
copy under another number of binders is a term of its own, and in a chain of
`let`s they multiply. -/
partial def inlineLetsM (e : Expr) : StateM Inlined Expr := do
  if e.isAtomic then return e
  if let some r := (← get).terms.get? e then return r
  let under (b : Expr) : StateM Inlined Expr := do
    let x := Expr.fvar ⟨.num `x (← get).binders⟩
    modify fun s => { s with binders := s.binders + 1 }
    return (← inlineLetsM (b.instantiate1 x)).abstract #[x]
  let r ← match e with
    | .app f a => pure (.app (← inlineLetsM f) (← inlineLetsM a))
    | .lam x t b i => pure (.lam x (← inlineLetsM t) (← under b) i)
    | .forallE x t b i => pure (.forallE x (← inlineLetsM t) (← under b) i)
    | .letE _ _ v b _ => inlineLetsM (b.instantiate1 (← inlineLetsM v))
    | e => pure e
  modify fun s => { s with terms := (s.terms.insert e r).insert r r }
  return r

def inlineLets (e : Expr) : Expr := (inlineLetsM e).run' {}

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
def limit : USize := 2000000

/-- `A.define`, limited, as a task. The heartbeats of a thread add up, so
each check has its own thread. `inline` checks the terms with their `let`s
inlined. -/
def limited (A : Admitted) (name : String) (opaqueBody inline : Bool) (type value : Expr) (arity : Nat := 0) :
    Task (Except String Admitted) :=
  Task.spawn (prio := .dedicated) fun _ =>
    let (type, value) := if inline then (inlineLets type, inlineLets value) else (type, value)
    A.define name type value opaqueBody (.regular (height A.env value)) limit arity

/-- Adds a definition. Lean's kernel compares two numerals at once only where
no variable stands for one, and counts down from them otherwise. So a proof
that names `2 ^ 128` by a `let` can run out of time, and is then checked with
its `let`s inlined, which is the same proof. -/
def define (s : Store) (A : Admitted) (d : Definition) : Translate Admitted := do
  let arity := d.levelParams?.getD 0
  let names := { A.names with scope := arity }
  let type ← expression s names d.type
  let value ← expression s names d.value
  let B ← match (limited A d.name d.opaqueBody false type value arity).get with
    | .error e =>
      if e != outOfTime then throw e
      (limited A d.name d.opaqueBody true type value arity).get
    | .ok B => pure B
  unless d.opaqueBody || arity != 0 do
    let e ← B.names.constant d.name []
    modify fun s => match s.bodies.find? (type, value) with
      | some first => { s with same := s.same.insert d.name first }
      | none => { s with bodies := s.bodies.insert (type, value) e }
  return B

/-- How many judgements are checked at once. -/
def together : Nat := 32

/-- Every judgement checked, its `let`s inlined as in `define`, adding
nothing. The result is the declarations with one that ran out of time. -/
def judge (s : Store) (A : Admitted) (js : Array Judgement) : Translate (List String) := do
  let mut slow : List String := []
  for start in [0 : js.size : together] do
    let here := js.extract start (start + together)
    let tasks ← here.mapM fun j => do
      let type ← expression s { A.names with scope := j.levelParams?.getD 0 } j.type
      let term ← expression s { A.names with scope := j.levelParams?.getD 0 } j.term
      return (j.at, limited A "judgement" true true type term (j.levelParams?.getD 0))
    for (at_, task) in tasks do
      if let .error e := task.get then
        if e != outOfTime then throw s!"a judgement of `{at_}`: {e}"
        unless slow.contains at_ do slow := slow ++ [at_]
  return slow

def induct (s : Store) (reserved : List String) (A : Admitted) (i : Inductive) :
    Translate Admitted := do
  let arity := i.levelParams?.getD 0
  let type ← expression s { A.names with scope := arity } i.type
  let ctors ← i.ctors.mapM fun c => return (c.name, ← expression s (A.inside i.name arity) c.type)
  A.induct reserved i.name i.params type ctors arity

/-- Every declaration in order, as `ProofKernel.admitted` orders them: an
inductive declaration comes after the definition it names, or before all of
them if that is of the library before. An error names the declaration it is
at. -/
def admit (s : Store) (before : Admitted) (l : Declarations) : Translate Admitted := do
  let own := l.definitions.foldl (init := ({} : Std.HashSet String)) (·.insert ·.name)
  let mut after : Std.HashMap String (Array Inductive) := {}
  for i in l.inductives do
    let at_ := i.after.getD ""
    if !own.contains at_ && !(at_.isEmpty || before.names.known.contains at_) then
      throw s!"`{i.name}` follows no definition `{at_}`"
    after := after.alter (if own.contains at_ then at_ else "") fun is =>
      some ((is.getD #[]).push i)
  let named (name : String) (e : String) := s!"`{name}`: {e}"
  let mut A := before
  for d in none :: l.definitions.map some do
    if let some d := d then
      A ← tryCatch (define s A d) (throw <| named d.name ·)
    for i in after.getD ((d.map (·.name)).getD "") #[] do
      A ← tryCatch (induct s l.reserved A i) (throw <| named i.name ·)
  return A

/-- What of `a` is not in `b`, and what of `b` is not in `a`. -/
def differ (a b : List String) : List String × List String :=
  (a.filter (!b.contains ·), b.filter (!a.contains ·))

/-- The library's declarations, then its judgements, then that each wrong
declaration is refused, then each program after the library's
declarations. -/
def check (initial : Environment) (s : Store) (l : Library) : Except String Unit := do
  let (A, seen) ← (admit s (← Admitted.start initial) l.toDeclarations).run {}
  let (slow, _) ← (judge s A l.judgements).run seen
  let (new, done) := differ slow l.unfinished
  unless new.isEmpty do throw s!"{outOfTime} on a judgement of each of {new}"
  unless done.isEmpty do throw s!"listed as unfinished, but Lean finishes them: {done}"
  for d in l.wrong do
    match (define s A d).run seen with
    | .ok _ => throw s!"`{d.name}` is wrong and was accepted"
    | .error e => unless e == rejected do throw s!"`{d.name}` is wrong, but not refused for it: {e}"
  let mut errors := #[]
  for p in l.programs do
    let result := do
      let slow ← judge s (← admit s A p.toDeclarations) p.judgements
      unless slow.isEmpty do throw s!"{outOfTime} on a judgement of each of {slow}"
    if let .error e := result.run' seen then errors := errors.push s!"{p.name}: {e}"
  unless errors.isEmpty do throw ("\n".intercalate errors.toList)

end Proverb.ProofLibrary
