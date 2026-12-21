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

/-! ### The memory prelude (RFC 0085 `logic.val`, `logic.store`)

The only axioms the kernel admits, and only from this fixed list: no
request can declare one. `Val` is one small type, `Plain` and `Store` are
predicates on the first universe, `Val.of` encodes a value of a storable
type, `Val.decode` reads one back (given a default of the type) and
`Val.decode_of` says decoding inverts encoding, so the encoding is
injective (proved, not assumed). The
closure facts are the only way to prove `Plain` or `Store`. RFC 0085 gives
their model (`lean/Proverb/Machine/ValModel.lean` builds it inside Lean),
and `design/TRUST.md` lists them as `trusted.val-encoding`. -/

private def tType : Term := .sort 1
private def cPlain (t : Term) : Term := .app (.constant "Plain" []) t
private def cStore (t : Term) : Term := .app (.constant "Store" []) t
private def cVal : Term := .constant "Val" []
private def cEq (ty a b : Term) : Term := .app (.app (.app (.constant "Eq" [1]) ty) a) b
private def cOf (t s v : Term) : Term := .app (.app (.app (.constant "Val.of" []) t) s) v
private def cDecode (t s d v : Term) : Term :=
  .app (.app (.app (.app (.constant "Val.decode" []) t) s) d) v

/-- `cls A → (∀ x : A, cls' (B x)) → res (former A B)`, over `A : Type` and
`B : A → Type`. -/
private def former (hA hB res : Term → Term) (build : Term → Term → Term) : Term :=
  .pi tType (.pi (.pi (.bound 0) tType)
    (.pi (hA (.bound 1))
      (.pi (.pi (.bound 2) (hB (.app (.bound 2) (.bound 0))))
        (res (build (.bound 3) (.bound 2))))))

/-- `(A : Prop) (B : A → Type), (∀ x : A, cls (B x)) → cls (build A B)`:
a former over a proposition (a proof field, a snapshot's marker). -/
private def propFormer (cls : Term → Term) (build : Term) : Term :=
  .pi (.sort 0) (.pi (.pi (.bound 0) tType)
    (.pi (.pi (.bound 1) (cls (.app (.bound 1) (.bound 0))))
      (cls build)))

/-- `(A : Type) (B : A → Prop), cls A → cls (PSigma A B)`: a value with a
proof about it (an integer, a sequence with its length). -/
private def sigmaProp (cls : Term → Term) : Term :=
  .pi tType (.pi (.pi (.bound 0) (.sort 0))
    (.pi (cls (.bound 1))
      (cls (.app (.app (.constant "PSigma" [1, 0]) (.bound 2)) (.bound 1)))))

/-- The memory prelude, in admission order. -/
def memoryPrelude : List (String × Term) :=
  let sigma (A B : Term) : Term := .app (.app (.constant "PSigma" [1, 1]) A) B
  -- `(x : A) → B x`, with `A` and `B` the binders `#3` and `#2` of `former`
  -- seen from inside the new binder
  let pi (_A _B : Term) : Term := .pi (.bound 3) (.app (.bound 3) (.bound 0))
  let propSigma : Term := .app (.app (.constant "PSigma" [0, 1]) (.bound 2)) (.bound 1)
  let propPi : Term := .pi (.bound 2) (.app (.bound 2) (.bound 0))
  [ ("Val", tType),
    ("Plain", .pi tType (.sort 0)),
    ("Store", .pi tType (.sort 0)),
    ("Val.of", .pi tType (.pi (cStore (.bound 0)) (.pi (.bound 1) cVal))),
    ("Val.decode", .pi tType (.pi (cStore (.bound 0)) (.pi (.bound 1) (.pi cVal (.bound 3))))),
    ("Val.decode_of", .pi tType (.pi (cStore (.bound 0)) (.pi (.bound 1) (.pi (.bound 2)
      (cEq (.bound 3)
        (cDecode (.bound 3) (.bound 2) (.bound 1) (cOf (.bound 3) (.bound 2) (.bound 0)))
        (.bound 0)))))),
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
    ("Store.sigma", former cStore cStore cStore sigma),
    -- over a proposition: `A` and `B` the binders `#2` and `#1` of
    -- `propFormer`, under its hypothesis
    ("Plain.sigma_prop", sigmaProp cPlain),
    ("Store.sigma_prop", sigmaProp cStore),
    ("Plain.prop_sigma", propFormer cPlain propSigma),
    ("Store.prop_sigma", propFormer cStore propSigma),
    ("Plain.prop_pi", propFormer cPlain propPi),
    ("Store.prop_pi", propFormer cStore propPi) ]

/-- The memory prelude's names: no request may declare one. -/
def memoryNames : List String := memoryPrelude.map (·.1)

/-! ### Function extensionality (`logic.funext`)

Functions that agree everywhere are equal. Lean proves it from its
quotients; the kernel admits it once, for functions between two types of
the first universe, as a theorem whose proof is Lean's `funext`, so it adds
nothing to what Lean trusts. A stake that is a map (the Heap's, RFC 0082)
meets its charter's laws by it. -/

/-- `(A B : Type) (f g : A → B), (∀ x, f x = g x) → f = g`. -/
def funextType : Term :=
  .pi tType (.pi tType (.pi (.pi (.bound 1) (.bound 1)) (.pi (.pi (.bound 2) (.bound 2))
    (.pi (.pi (.bound 3) (cEq (.bound 3) (.app (.bound 2) (.bound 0)) (.app (.bound 1) (.bound 0))))
      (cEq (.pi (.bound 4) (.bound 4)) (.bound 2) (.bound 1))))))

private def withExtensionality (initial : Environment) (known : List String) :
    Except String (Environment × List String) := do
  let ty ← expression known funextType
  let one := Level.succ .zero
  let body := mkAppN (.const ``funext [one, one])
    #[.bvar 4, .lam `x (.bvar 4) (.bvar 4) .default, .bvar 2, .bvar 1, .bvar 0]
  -- the binders' types, read off the admitted type
  let rec lams : Expr → Nat → Expr → Expr
    | .forallE n d b bi, k + 1, v => .lam n d (lams b k v) bi
    | _, _, v => v
  let value := lams ty 5 body
  let decl := Declaration.thmDecl { name := declName "funext", levelParams := [], type := ty, value }
  match initial.addDeclCore 0 0 decl none with
  | .ok e => return (e, known ++ ["funext"])
  | .error _ => throw "the kernel's `funext` is not admitted"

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
  withExtensionality env known

/-! ### Per-inductive closure facts (RFC 0085 `logic.store`)

When the kernel admits an inductive type `T` with parameters `p₁ … pₙ`, it
adds up to two more prelude facts, `Plain[T]` and `Store[T]`:

    Plain[T] : ∀ p₁ … pₙ, Plain pᵢ → … → Plain (T p₁ … pₙ)
    Store[T] : ∀ p₁ … pₙ, Store pⱼ → … Plain pₖ → … → Store (T p₁ … pₙ)

one hypothesis for each parameter whose type is `Type`. A fact is added
only when every constructor argument's type is in the class by the
prelude's rules: a proposition (a type in `Prop`) and `Prop` itself are
plain; `Nat`, `Int`, `Bool` and `PUnit` are plain and `Val` storable; a
function type is in a class when its argument is plain and its result is
in the class; `PSigma A B` when `A` and each `B x` are; a parameter by its
hypothesis; `T` itself, inside its own constructors, by the fact being
computed; and another admitted type by its own fact, applied to its
arguments. The storable fact assumes `Plain` of each type parameter that a
constructor field takes a function from and `Store` of every other
(`storeHyps`, read off the declaration, so the core can apply it). The names hold brackets, so no declaration can take
them. -/

private inductive Cls | plain | store
  deriving BEq

/-- `t` names the bound variable `target`. -/
private def Term.names (target : Nat) : Term → Bool
  | .bound i => i == target
  | .app f a => f.names target || a.names target
  | .lam d b | .pi d b => d.names target || b.names (target + 1)
  | .letE a v b => a.names target || v.names target || b.names (target + 1)
  | _ => false

/-- `t` names the bound variable `target` inside some function argument. -/
private def Term.inDomain (target : Nat) : Term → Bool
  | .pi d b => d.names target || b.inDomain (target + 1)
  | .app f a => f.inDomain target || a.inDomain target
  | .lam d b => d.inDomain target || b.inDomain (target + 1)
  | .letE a v b => a.inDomain target || v.inDomain target || b.inDomain (target + 1)
  | _ => false

/-- A constructor's field types, each with the index of the parameter `k`
seen from it. -/
private def Term.fieldsFrom (nparams k : Nat) (ctor : Term) : List (Nat × Term) :=
  let rec params : Nat → Term → Term
    | 0, t => t
    | n + 1, .pi _ b => params n b
    | _, t => t
  let rec go (target : Nat) : Term → List (Nat × Term)
    | .pi a b => (target, a) :: go (target + 1) b
    | _ => []
  go (nparams - 1 - k) (params nparams ctor)

/-- The hypotheses of the storable closure fact of `i` (`Store[T]`), for
each parameter: none for one that is not a type, `Plain` for a type
parameter some constructor field takes a function from, `Store` for any
other. The plain fact assumes `Plain` of every type parameter. The rule is
read off the declaration, so the core builds the same arguments. -/
def storeHyps (i : Inductive) : List (Option Bool) :=
  let rec domains : Nat → Term → List Bool
    | 0, _ => []
    | n + 1, .pi (.sort 1) b => true :: domains n b
    | n + 1, .pi _ b => false :: domains n b
    | _, _ => []
  (domains i.params i.type).zipIdx.map fun (isType, k) =>
    if !isType then none
    else some (i.ctors.any fun c =>
      (c.type.fieldsFrom i.params k).any fun (t, a) => a.inDomain t)

private def Cls.name : Cls → String | .plain => "Plain" | .store => "Store"

/-- A fact's hypothesis for each parameter: a class for a type parameter,
`none` for any other. -/
private abbrev Hyps := List (Option Cls)

private structure Facts where
  plain : Option Hyps := none
  store : Option Hyps := none

private def Facts.get (f : Facts) : Cls → Option Hyps | .plain => f.plain | .store => f.store

private def factName (c : Cls) (t : String) : String := s!"{c.name}[{t}]"

/-- A hypothesis `h` on a parameter proves the class `c` of it. -/
private def Cls.gives : Cls → Cls → Bool
  | .plain, _ => true
  | .store, .store => true
  | .store, .plain => false

private def isPropSort (env : Environment) (lctx : LocalContext) (ty : Expr) : Bool :=
  match Kernel.whnf env lctx ty with
  | .ok (.sort u) => u.normalize == .zero
  | _ => false

/-- The type `t` is in the class `c`, by the rules above. `self` is the
type being admitted, `hyps` the parameters' hypotheses. -/
private partial def holds (env : Environment) (facts : List (Name × Facts)) (self : Name)
    (hyps : List (FVarId × Cls)) (lctx : LocalContext) (depth : Nat) (c : Cls) (t : Expr) : Bool :=
  let isProof := match Kernel.check env lctx t with
    | .ok ty => isPropSort env lctx ty
    | .error _ => false
  if isProof then true else
  match Kernel.whnf env lctx t with
  | .error _ => false
  | .ok t =>
    let fresh (n : Name) (a : Expr) (bi : BinderInfo) : FVarId × LocalContext :=
      let x := FVarId.mk (.num `_closure depth)
      (x, lctx.mkLocalDecl x n a bi)
    match t with
    | .sort u => u.normalize == .zero
    | .fvar x => match hyps.lookup x with
      | some h => h.gives c
      | none => false
    | .forallE n a b bi =>
      let (x, lctx') := fresh n a bi
      holds env facts self hyps lctx depth .plain a &&
        holds env facts self hyps lctx' (depth + 1) c (b.instantiate1 (.fvar x))
    | _ =>
      let args := t.getAppArgs
      match t.getAppFn with
      | .const k _ =>
        if k == self then true
        else if k == declName "Val" then c == .store
        else if [`Nat, `Int, `Bool, `PUnit].contains k then true
        else if k == `PSigma && args.size == 2 then
          let (x, lctx') := fresh `x args[0]! .default
          holds env facts self hyps lctx depth c args[0]! &&
            holds env facts self hyps lctx' (depth + 1) c (mkApp args[1]! (.fvar x))
        else match facts.lookup k >>= (·.get c) with
          | some hs => hs.length == args.size && (hs.zip args.toList).all fun
              | (none, _) => true
              | (some h, a) => holds env facts self hyps lctx depth h a
          | none => false
      | _ => false

/-- The fields' types of a constructor type, under the parameters `ps`, as
the context grows with each field. -/
private def fields (lctx : LocalContext) (ps : Array Expr) (nparams : Nat) (ctorTy : Expr) :
    List (LocalContext × Nat × Expr) := Id.run do
  let mut ty := ctorTy
  for p in ps do
    match ty with
    | .forallE _ _ b _ => ty := b.instantiate1 p
    | _ => pure ()
  let mut lctx := lctx
  let mut out := []
  let mut depth := nparams
  repeat
    match ty with
    | .forallE n a b bi =>
      out := out ++ [(lctx, depth, a)]
      let x := FVarId.mk (.num `_field depth)
      lctx := lctx.mkLocalDecl x n a bi
      ty := b.instantiate1 (.fvar x)
      depth := depth + 1
    | _ => break
  return out

/-- The closure facts of the admitted inductive `name`, as axioms to add,
and its hypotheses. -/
private def closureFacts (env : Environment) (facts : List (Name × Facts)) (decl : Inductive) :
    Facts × List (String × Expr) := Id.run do
  let name := decl.name
  let nparams := decl.params
  let self := declName name
  let some info := env.find? self | return ({}, [])
  let some (.inductInfo ind) := some info | return ({}, [])
  -- the parameters, as free variables
  let mut lctx : LocalContext := {}
  let mut ps : Array Expr := #[]
  let mut ty := info.type
  for k in [0:nparams] do
    match ty with
    | .forallE n a b bi =>
      let x := FVarId.mk (.num `_param k)
      lctx := lctx.mkLocalDecl x n a bi
      ps := ps.push (.fvar x)
      ty := b.instantiate1 (.fvar x)
    | _ => pure ()
  let isType (p : Expr) : Bool := match lctx.find? p.fvarId! with
    | some d => match Kernel.whnf env lctx d.type with
      | .ok (.sort u) => u.normalize == .succ .zero
      | _ => false
    | none => false
  let ctorFields := ind.ctors.flatMap fun c => match env.find? c with
    | some ci => fields lctx ps nparams ci.type
    | none => []
  let attempt (c : Cls) (hyps : Hyps) : Bool :=
    let assumed := (ps.toList.zip hyps).filterMap fun (p, h) => h.map (p.fvarId!, ·)
    ctorFields.all fun (lctx, depth, a) => holds env facts self assumed lctx depth c a
  let plainHyps : Hyps := ps.toList.map fun p => if isType p then some .plain else none
  let storeHyps : Hyps := (storeHyps decl).map (·.map fun plain => if plain then .plain else .store)
  let plain := if attempt .plain plainHyps then some plainHyps else none
  let store := if storeHyps.length == ps.size && attempt .store storeHyps then some storeHyps else none
  let statement (c : Cls) (hyps : Hyps) : Expr := Id.run do
    let mut body : Expr := .app (.const (declName c.name) []) (mkAppN (.const self []) ps)
    -- hypotheses, innermost last
    let mut hs : Array Expr := #[]
    let mut lctx' := lctx
    for (p, h, k) in (ps.toList.zip hyps).zipIdx.map (fun ((p, h), k) => (p, h, k)) do
      if let some h := h then
        let x := FVarId.mk (.num `_hyp k)
        lctx' := lctx'.mkLocalDecl x `h (.app (.const (declName h.name) []) p)
        hs := hs.push (.fvar x)
    body := lctx'.mkForall hs body
    return lctx'.mkForall ps body
  let axioms := [plain.map (fun h => (factName .plain name, statement .plain h)),
    store.map (fun h => (factName .store name, statement .store h))].filterMap id
  return ({ plain, store }, axioms)

/-- What admission has added so far: the environment, the names that may
be named, every name added, and the closure facts of each inductive type. -/
private structure Admitting where
  env : Environment
  known : List String
  taken : List String
  facts : List (Name × Facts) := []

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
  let (fs, axioms) := closureFacts env s.facts i
  for (n, ty) in axioms do
    let decl := Declaration.axiomDecl { name := declName n, levelParams := [], type := ty, isUnsafe := false }
    env ← match env.addDeclCore 0 0 decl none with
      | .ok e => pure e
      | .error _ => throw s!"the closure fact `{n}` is not admitted"
    taken := taken ++ [n]
    known := known ++ [n]
  return { env, known, taken, facts := (declName i.name, fs) :: s.facts }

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
  let (env, known) ← withMemoryPrelude initial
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
  let (env, known) ← types (withMemoryPrelude initial)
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
