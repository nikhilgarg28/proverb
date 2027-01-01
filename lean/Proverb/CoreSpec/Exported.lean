import Lean
import Proverb.ProofKernel

/-!
# Lemmas proved by tactics, exported as kernel definitions

The prelude's arithmetic lemmas are proved here with Lean's tactics, then
their kernel terms are exported as `ProofKernel.Definition`s that both
kernels check. Exporting is untrusted: it only proposes terms, and a term
that does not check is refused when the prelude is admitted.

The export of a constant:

* a primitive of the kernel vocabulary (`ProofKernel.primitives`) is itself;
* a theorem or definition of Lean's library is exported first, at the
  universe levels it is used at, named `lean.<name>` (with `@<levels>` when
  it has universe parameters), so that the exported terms are closed over
  the vocabulary;
* an axiom (`propext`, `Quot.sound`, `Classical.choice`), an opaque or
  unsafe constant, a projection and any inductive type, constructor or
  recursor outside the vocabulary are refused.

Instances of Lean's notation classes on `Nat` (`a + b`, `a ≤ b`, `a < b`,
numerals) are written as the vocabulary's operations they unfold to, so a
statement written with notationApp exports to the plain form.
-/
namespace Proverb.CoreSpec.Exported
open Lean Meta
abbrev KT := Proverb.ProofKernel.Term
abbrev KDef := Proverb.ProofKernel.Definition

structure St where
  levelParams : List Name := []
  exported : Std.HashSet String := {}
  /-- The constants exported under a name of ours, so later uses name them so. -/
  named : Std.HashMap Name String := {}
  defs : Array KDef := #[]

abbrev M := StateT St CoreM

private def primitiveNames : Std.HashMap Name String :=
  ProofKernel.primitives.foldl (fun m s => m.insert s.toName s) {}

/-- Lean constants written as the prelude's definitions of the same name:
the mirrors in `NatLemmas` whose bodies are the prelude's, Lean's own
`Nat.div` and `Nat.mod`, which proofs written with `/` and `%` name, and
the connectives of `Bool`, which compute alike at every value. A proof that relies on Lean's definition rather than the prelude's does not
check when the prelude is admitted. -/
private def aliases : Std.HashMap Name String :=
  [(`Proverb.CoreSpec.NatLemmas.modGo, "Nat.modGo"), (`Proverb.CoreSpec.NatLemmas.divGo, "Nat.divGo"),
   (`Proverb.CoreSpec.NatLemmas.natMod, "Nat.mod"), (`Proverb.CoreSpec.NatLemmas.natDiv, "Nat.div"),
   (`Nat.mod, "Nat.mod"), (`Nat.div, "Nat.div"),
   (`Bool.not, "Bool.not"), (`Bool.and, "Bool.and"), (`Bool.or, "Bool.or"), (`Bool.xor, "Bool.xor"),
   (`Proverb.CoreSpec.NatLemmas.toBits, "Int.toBits"),
   (`Proverb.CoreSpec.NatLemmas.ofBits, "Int.ofBits"), (`Proverb.CoreSpec.NatLemmas.pow2', "pow2"),
   (`Proverb.CoreSpec.NatLemmas.bitwiseGo, "Nat.bitwiseGo"), (`Proverb.CoreSpec.NatLemmas.natLand, "Nat.land"),
   (`Proverb.CoreSpec.NatLemmas.natLor, "Nat.lor"), (`Proverb.CoreSpec.NatLemmas.natXor, "Nat.xor"),
   (`Proverb.CoreSpec.NatLemmas.countOnes, "Nat.countOnes"), (`Proverb.CoreSpec.NatLemmas.bitLength, "Nat.bitLength"),
   (`Proverb.CoreSpec.NatLemmas.trailingZeros, "Nat.trailingZeros"),
   (`Proverb.CoreSpec.VariantLemmas.same_number, "Nat.beq.sound")].foldl (fun m (n, s) => m.insert n s) {}

/-- The mirror of the prelude's list (`ListLemmas.PList`), written as the
prelude's type, constructors and recursor, at the levels a use carries,
so that lemmas over lists export like those over `Nat`. -/
private def listAliases : Std.HashMap Name String :=
  [(`Proverb.CoreSpec.ListLemmas.PList, "List"), (`Proverb.CoreSpec.ListLemmas.PList.Nil, "List.Nil"),
   (`Proverb.CoreSpec.ListLemmas.PList.Cons, "List.Cons"), (`Proverb.CoreSpec.ListLemmas.PList.rec, "List.rec"),
   (`Proverb.CoreSpec.ListLemmas.length, "List.length")].foldl (fun m (n, s) => m.insert n s) {}

private def levelNat (l : Level) : M Nat := do
  match l.normalize.toNat with
  | some n => pure n
  | none => throwError "a universe level that is not a numeral: {l}"

/-- A Lean Type u binder supplies its sort u+1 to Core. -/
private def sortLevel (l : Level) : M ProofKernel.Univ := do
  match l.normalize with
  | .succ (.param n) =>
    let ps := (← get).levelParams
    unless ps.contains n do throwError "unbound level {n}"
    pure (.param (ps.idxOf n))
  | _ => pure (.num (← levelNat l))

private def app (f : KT) (args : List KT) : KT := args.foldl .app f
private def c (n : String) : KT := .constant n []

mutual

/-- The kernel term of a closed Lean term. -/
partial def term (e : Expr) : M KT := do
  match e with
  | .bvar i => pure (.bound i)
  | .sort l => pure (.sort (← sortLevel l))
  | .lit (.natVal n) => pure (.nat (toString n))
  | .lit (.strVal _) => throwError "a string literal"
  | .mdata _ e => term e
  | .proj s i _ => throwError "a projection {s}.{i}"
  | .fvar _ | .mvar _ => throwError "a free variable"
  | .const n us => pure (.constant (← constant n us) (← levelsAt n us))
  | .lam _ d b _ => pure (.lam (← term d) (← term b))
  | .forallE _ d b _ => pure (.pi (← term d) (← term b))
  | .letE _ t v b _ => pure (.letE (← term t) (← term v) (← term b))
  | .app .. => notationApp e

/-- An application, with `Nat`'s notation instances written as the
vocabulary's operations. -/
partial def notationApp (e : Expr) : M KT := do
  let f := e.getAppFn
  let args := e.getAppArgs
  -- `Nat` may carry metadata (`@& Nat` parameters of `Nat.mul` mark it borrowed)
  let natTy (t : Expr) := t.consumeMData.isConstOf ``Nat
  let op (n : String) (a b : Expr) : M KT := do pure (app (c n) [← term a, ← term b])
  match f, args with
  | .const ``OfNat.ofNat _, #[t, .lit (.natVal n), _] =>
    if natTy t then pure (.nat (toString n)) else plain e
  | .const ``HAdd.hAdd _, #[t, _, _, _, a, b] => if natTy t then op "Nat.add" a b else plain e
  | .const ``HSub.hSub _, #[t, _, _, _, a, b] => if natTy t then op "Nat.sub" a b else plain e
  | .const ``HMul.hMul _, #[t, _, _, _, a, b] => if natTy t then op "Nat.mul" a b else plain e
  | .const ``HDiv.hDiv _, #[t, _, _, _, a, b] => if natTy t then op "Nat.div" a b else plain e
  | .const ``HMod.hMod _, #[t, _, _, _, a, b] => if natTy t then op "Nat.mod" a b else plain e
  | .const ``LE.le _, #[t, _, a, b] => if natTy t then op "Nat.le" a b else plain e
  | .const ``GE.ge _, #[t, _, a, b] => if natTy t then op "Nat.le" b a else plain e
  | .const ``LT.lt _, #[t, _, a, b] =>
    if natTy t then pure (app (c "Nat.le") [.app (c "Nat.succ") (← term a), ← term b]) else plain e
  | .const ``GT.gt _, #[t, _, a, b] =>
    if natTy t then pure (app (c "Nat.le") [.app (c "Nat.succ") (← term b), ← term a]) else plain e
  | .const ``Nat.lt _, #[a, b] => pure (app (c "Nat.le") [.app (c "Nat.succ") (← term a), ← term b])
  | _, _ => plain e

partial def plain (e : Expr) : M KT := do
  match e with
  | .app f a => pure (.app (← term f) (← term a))
  | _ => term e

/-- The levels a use of `n` carries: a primitive keeps them, an exported
constant is exported at them. -/
partial def levelsAt (n : Name) (us : List Level) : M (List ProofKernel.Univ) := do
  -- Lean puts the recursor motive first. Core puts the element sort first.
  match listAliases[n]?, us with
  | some "List.rec", [m, u] => pure [← sortLevel (.succ u), ← sortLevel m]
  | some _, [u] => pure [← sortLevel (.succ u)]
  | _, _ =>
    if (← get).named.contains n then us.mapM fun u => sortLevel (.succ u)
    else if primitiveNames.contains n then us.mapM sortLevel
    else if us.any (·.hasParam) then pure ((← get).levelParams.zipIdx.map fun (_, i) => .param i)
    else pure []

/-- The kernel name of the constant `n` at the levels `us`, exporting it
first when it is not a primitive. -/
partial def constant (n : Name) (us : List Level) : M String := do
  if let some s := primitiveNames.get? n then return s
  if let some s := aliases.get? n then return s
  if let some s := listAliases.get? n then return s
  if let some s := (← get).named.get? n then return s
  -- Lean factors out local proofs which inherit the enclosing universes.
  let generic := us.any (·.hasParam)
  let arity := (← get).levelParams.length
  let key := if us.isEmpty then s!"lean.{n}" else s!"lean.{n}@{",".intercalate (us.map toString)}"
  if (← get).exported.contains key then return key
  let info ← getConstInfo n
  let (value, opaqueBody) ← match info with
    | .thmInfo t => pure (t.value, true)
    | .defnInfo d =>
      if d.safety != .safe then throwError "the unsafe or partial definition {n}"
      pure (d.value, false)
    | .axiomInfo _ => throwError "the axiom {n}"
    | .opaqueInfo _ => throwError "the opaque constant {n}"
    | .quotInfo _ => throwError "the quotient constant {n}"
    | .inductInfo _ => throwError "the inductive type {n}, outside the vocabulary"
    | .ctorInfo _ => throwError "the constructor {n}, outside the vocabulary"
    | .recInfo _ => throwError "the recursor {n}, outside the vocabulary"
  let inst (x : Expr) := x.instantiateLevelParams info.levelParams us
  let type ← term (inst info.type)
  let value ← term (inst value)
  modify fun s => { s with exported := s.exported.insert key, defs := s.defs.push { name := key, type, value, opaqueBody, levelParams? := if generic then some arity else none } }
  return key

end

/-- The definitions for the theorems and definitions `names`, each named by
the paired string, after the library constants they use. A listed
definition keeps its body transparent, and later entries name it by its
paired string. -/
def exportAll (names : List (String × Name)) : CoreM (Array KDef) := do
  let go : M Unit := do
    for (ours, n) in names do
      let info ← getConstInfo n
      modify fun s => { s with levelParams := info.levelParams }
      let type ← term info.type
      let some v := info.value? (allowOpaque := true) | throwError "the lemma {n} has no value"
      let value ← term v
      -- A definition stays transparent, so that deciders over it compute.
      let opaqueBody := !(info matches .defnInfo _)
      let d : KDef := { name := ours, type, value, opaqueBody, levelParams? := if info.levelParams.isEmpty then none else some info.levelParams.length }
      modify fun s => { s with exported := s.exported.insert ours, named := s.named.insert n ours, defs := s.defs.push d }
  let ((), s) ← go.run {}
  return s.defs

/-- `#export_definitions d [(ours, lean), ..]` defines `d : String`, the
JSON of the exported definitions. -/
syntax (name := exportDefinitions) "#export_definitions " ident " [" sepBy((str ", " ident), "; ") "]" : command

open Elab Command in
@[command_elab exportDefinitions] def elabExportDefinitions : CommandElab := fun stx => do
  let id := stx[1]
  let pairs ← stx[3].getSepArgs.mapM fun p => do
    let some s := p[0].isStrLit? | throwError "expected a string"
    let n ← liftCoreM <| realizeGlobalConstNoOverload p[2]
    pure (s, n)
  let defs ← liftCoreM <| exportAll pairs.toList
  let json := (toJson defs).compress
  elabCommand (← `(def $(⟨id⟩) : String := $(Syntax.mkStrLit json)))

/-- The definitions a `#export_definitions` string holds. -/
def parse (json : String) : List KDef :=
  match Json.parse json >>= fromJson? with
  | .ok (ds : Array KDef) => ds.toList
  | .error _ => []

/-- Two exports in order, each library constant once: both may export the
same `lean.*` constant, which is the same definition. -/
def merge (a b : List KDef) : List KDef :=
  a ++ b.filter (fun d => !a.any (·.name == d.name))

end Proverb.CoreSpec.Exported
