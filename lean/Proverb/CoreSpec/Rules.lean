import Proverb.CoreSpec.Syntax

/-!
# Chapter 13 core, as specified: the checking rules as relations

`Checks` is the judgement `D; J; G; L |- s : R` of `spec/13-core.md`
("Checking statements"), written as an inductive relation with one
constructor per rule. Rule ids are cited on each constructor. The relation
is the reference: the executable checker is to be shown to imply it, and
the compiler's core is to agree with it on the litmus corpus
(`issues/core-conformance.md`, step 1).

Two things are left abstract, as the chapter leaves them:

- logical terms and their types, with the kernel judgement `L |- t : A`
  (`core.syntax.terms`); see `Logic`;
- the global declarations `D` (`core.syntax.decls`); see `Decls`.

What the abstract `Logic` does not version is the snapshot of a permission
passed by `&mut`: the rules keep the variable and its type, and a later
step that fixes the term language gives it a fresh snapshot.
-/
namespace Proverb.CoreSpec

variable {Tm LT : Type}

/-- What the core takes from the logic (`core.syntax.terms`). -/
structure Logic (Tm LT : Type) where
  /-- A logical variable as a term. -/
  var : String → Tm
  /-- The kernel judgement `L |- t : A`. -/
  hasType : List (String × LT) → Tm → LT → Prop
  /-- `Snap T`, the type of a runtime value's description. -/
  snap : CTy LT → LT
  /-- A permission type, or a logical type that contains one. -/
  isPerm : LT → Bool
  /-- `A` with logical variables replaced by terms. -/
  subst : List (String × Tm) → LT → LT
  /-- `@(t === V(..))`: the proposition that `t` is the variant `V`. -/
  isVariant : Tm → String → LT

/-- The declarations the rules consult (`core.syntax.decls`). -/
structure Decls (Tm LT : Type) where
  fns : String → Option (FnSig LT)
  steps : String → Option (StepSig LT)
  copy : CTy LT → Prop
  /-- `core.ctx.own.cell`: discarded with no action. -/
  plain : CTy LT → Prop
  /-- The variants of an enum type, or `true`/`false` for `bool`. -/
  variants : CTy LT → Option (List String)
  /-- For a function implementing `Scope::enter`, the function the same
  implementation names for `exit` (`core.check.enter.token`). -/
  exitOf : String → Option String

/-! ## Contexts (`core.ctx`) -/

/-- `core.ctx.content`, for the contents of this cut. -/
inductive Content (Tm : Type) where
  | whole (t : Tm)
  | moved

/-- An entry of `G`: a local's type and content. -/
structure Local (Tm LT : Type) where
  ty : CTy LT
  content : Content Tm

/-- A hold in force (`core.check.hold`), with what `enter` recorded on it
(`core.check.enter`, `core.check.enter.token`). -/
structure Hold where
  name : String
  root : Place
  mode : Mode
  entered : Bool := false
  /-- The token pinned to this hold, until `exit` takes it. -/
  token : Option String := none
  exitFn : Option String := none
  exited : Bool := false

/-- `G` with its holds, and `L`. A permission variable is in `L` until it is
used; a pure logical variable stays. -/
structure State (Tm LT : Type) where
  locals : List (String × Local Tm LT)
  holds : List Hold
  logic : List (String × LT)

/-- A join point's or loop's signature, with the state at its statement
(`core.check.join`, `core.check.loop`). -/
structure JoinSig (Tm LT : Type) where
  listed : List (Place × String)
  params : List (String × LT)
  base : State Tm LT

/-- `J`. A loop contributes its head under its name and its exit under the
name with `.exit` appended. -/
abbrev Joins (Tm LT : Type) := List (String × JoinSig Tm LT)

namespace State

def lookup (S : State Tm LT) (x : String) : Option (Local Tm LT) := S.locals.lookup x

def setContent (S : State Tm LT) (x : String) (c : Content Tm) : State Tm LT :=
  { S with locals := S.locals.map fun e => if e.1 = x then (e.1, { e.2 with content := c }) else e }

def names (S : State Tm LT) : List String :=
  S.locals.map Prod.fst ++ S.holds.map Hold.name ++ S.logic.map Prod.fst

def fresh (S : State Tm LT) (x : String) : Prop := x ∉ S.names

/-- `p` is not used against a hold of mode `&mut`, and a hold of mode `&`
names it only for reading (`core.check.hold`). -/
def readable (S : State Tm LT) (p : Place) : Prop :=
  ∀ h ∈ S.holds, h.root = p → h.mode = .shr

/-- `p` is under no hold, and is not a name bound by a hold of mode `&`. -/
def writable (S : State Tm LT) (p : Place) : Prop :=
  (∀ h ∈ S.holds, h.root ≠ p) ∧ (∀ h ∈ S.holds, h.name = p → h.mode = .mut)

/-- A permission pinned to a hold by `enter` (`core.check.enter.token`). -/
def pinned (S : State Tm LT) (k : String) : Prop := ∃ h ∈ S.holds, h.token = some k

def eraseLogic (S : State Tm LT) (k : String) : State Tm LT :=
  { S with logic := S.logic.filter (·.1 ≠ k) }

def addLogic (S : State Tm LT) (xs : List (String × LT)) : State Tm LT :=
  { S with logic := S.logic ++ xs }

end State

variable (K : Logic Tm LT) (D : Decls Tm LT)

/-- The facts of `L` that survive a merge without being passed: its pure
entries (`core.check.join`). Permissions are passed as parameters. -/
def facts (L : List (String × LT)) : List (String × LT) := L.filter fun e => !K.isPerm e.2

/-- No permission is left in `L`: every linear variable is used
(`core.check.return`). -/
def noPerms (L : List (String × LT)) : Prop := ∀ e ∈ L, K.isPerm e.2 = false

/-! ## Operands and arguments -/

/-- `core.check.move`, `core.check.copy`: `o` has type `T` and value `t`, and
leaves `S'`. A place whose type is a permission type is never moved. -/
inductive OperandOk : State Tm LT → Operand Tm LT → CTy LT → Tm → State Tm LT → Prop
  | copy {S p T t} :
      S.lookup p = some ⟨T, .whole t⟩ → D.copy T → S.readable p →
      OperandOk S (.copy p) T t S
  | move {S p T t} :
      S.lookup p = some ⟨T, .whole t⟩ → ¬ D.copy T → S.writable p →
      (∀ A, T ≠ .logical A) →
      OperandOk S (.move p) T t (S.setContent p .moved)
  | const {S c T} : OperandOk S (.const c T) T c S


/-- The place an operand reads, with the mode the overlap check treats it as. -/
def Operand.used : Operand Tm LT → List (Place × Mode)
  | .copy p => [(p, .shr)]
  | .move p => [(p, .val)]
  | .const _ _ => []

/-- `core.check.apart`, for places that are locals: two uses of one place
are both `&`. -/
def apart (places : List (Place × Mode)) : Prop :=
  places.Pairwise fun a b => a.1 = b.1 → a.2 = .shr ∧ b.2 = .shr

/-- The runtime arguments of a call against its parameters
(`core.check.call`). It gives the substitution of each parameter by its
argument's value, the places passed by `&mut` with their parameters, and
every place used, for the overlap check. -/
inductive ArgsOk : State Tm LT → List (Arg Tm LT) → List (String × Mode × CTy LT) →
    State Tm LT → List (String × Tm) → List (String × Place) → List (Place × Mode) → Prop
  | nil {S} : ArgsOk S [] [] S [] [] []
  | val {S S1 S2 o x T t as ps sb ms used} :
      OperandOk D S o T t S1 →
      ArgsOk S1 as ps S2 sb ms used →
      ArgsOk S (.val o :: as) ((x, .val, T) :: ps) S2 ((x, t) :: sb) ms (o.used ++ used)
  | shr {S S2 p x T t as ps sb ms used} :
      S.lookup p = some ⟨T, .whole t⟩ → S.readable p →
      ArgsOk S as ps S2 sb ms used →
      ArgsOk S (.shr p :: as) ((x, .shr, T) :: ps) S2 ((x, t) :: sb) ms ((p, .shr) :: used)
  | mut {S S2 p x T t as ps sb ms used} :
      S.lookup p = some ⟨T, .whole t⟩ → S.writable p →
      ArgsOk S as ps S2 sb ms used →
      ArgsOk S (.mut p :: as) ((x, .mut, T) :: ps) S2 ((x, t) :: sb) ((x, p) :: ms)
        ((p, .mut) :: used)

/-- The logical arguments of a call against its `needs` block
(`core.check.call`), or of a step against its arguments (`core.check.step`).
A proof is checked by the kernel against the declared type with earlier
parameters replaced. A permission is not checked by the kernel: its type
must equal the declared one. One passed by value leaves `L`; one passed by
`&` or `&mut` stays. `step` is true for a step, which never takes a pinned
token in any mode; a call may borrow one. -/
inductive LArgsOk (step : Bool) : State Tm LT → List (String × Tm) → List (LArg Tm) →
    List (NeedsParam LT) → State Tm LT → List (String × Tm) → Prop
  | nil {S sb} : LArgsOk step S sb [] [] S sb
  | term {S S2 sb sb2 t p as ps} :
      p.perm = false →
      K.hasType S.logic t (K.subst sb p.ty) →
      LArgsOk step S ((p.name, t) :: sb) as ps S2 sb2 →
      LArgsOk step S sb (.term t :: as) (p :: ps) S2 sb2
  | permVal {S S2 sb sb2 k p as ps} :
      p.perm = true → p.mode = .val →
      S.logic.lookup k = some (K.subst sb p.ty) → ¬ S.pinned k →
      LArgsOk step (S.eraseLogic k) ((p.name, K.var k) :: sb) as ps S2 sb2 →
      LArgsOk step S sb (.perm k .val :: as) (p :: ps) S2 sb2
  | permRef {S S2 sb sb2 k m p as ps} :
      p.perm = true → m ≠ .val → p.mode = m →
      S.logic.lookup k = some (K.subst sb p.ty) → (step = true → ¬ S.pinned k) →
      LArgsOk step S ((p.name, K.var k) :: sb) as ps S2 sb2 →
      LArgsOk step S sb (.perm k m :: as) (p :: ps) S2 sb2

/-- `gv` binds the names `xs` to the entries of a `gives` block, with `sb`
applied (`core.check.call`, `core.check.step`). Each name is fresh and
distinct. -/
def GivesBound (S : State Tm LT) (sb : List (String × Tm)) (xs : List String)
    (gives : List (String × LT)) (gv : List (String × LT)) : Prop :=
  xs.length = gives.length ∧ xs.Nodup ∧ (∀ x ∈ xs, S.fresh x) ∧
    gv = xs.zip (gives.map fun g => K.subst sb g.2)

/-- The arguments of a `jump`, `continue` or `break` against a join point's
parameters: terms checked by the kernel, permissions passed by value and
never pinned (`core.check.join`, `core.check.enter.token`). -/
inductive JumpArgsOk : State Tm LT → List (String × Tm) → List (LArg Tm) →
    List (String × LT) → State Tm LT → Prop
  | nil {S sb} : JumpArgsOk S sb [] [] S
  | term {S S2 sb t y A as ps} :
      K.isPerm A = false → K.hasType S.logic t (K.subst sb A) →
      JumpArgsOk S ((y, t) :: sb) as ps S2 →
      JumpArgsOk S sb (.term t :: as) ((y, A) :: ps) S2
  | perm {S S2 sb k y A as ps} :
      K.isPerm A = true → S.logic.lookup k = some (K.subst sb A) → ¬ S.pinned k →
      JumpArgsOk (S.eraseLogic k) ((y, K.var k) :: sb) as ps S2 →
      JumpArgsOk S sb (.perm k .val :: as) ((y, A) :: ps) S2

/-- Each listed place is whole; its content variable is bound to its content. -/
inductive ListedWhole : State Tm LT → List (Place × String) → List (String × Tm) → Prop
  | nil {S} : ListedWhole S [] []
  | cons {S p v T t rest sb} :
      S.lookup p = some ⟨T, .whole t⟩ → ListedWhole S rest sb →
      ListedWhole S ((p, v) :: rest) ((v, t) :: sb)

/-- Leaving to a join point: the listed places are whole, the arguments
check, no permission is left behind, and every other place and every hold
are as at the join statement (`core.check.join`, `core.check.hold.exit`). -/
def Arrives (S : State Tm LT) (sig : JoinSig Tm LT) (args : List (LArg Tm)) : Prop :=
  ∃ sb S2, ListedWhole S sig.listed sb ∧ JumpArgsOk K S sb args sig.params S2 ∧
    noPerms K S2.logic ∧
    S.locals.filter (fun e => e.1 ∉ sig.listed.map Prod.fst) =
      sig.base.locals.filter (fun e => e.1 ∉ sig.listed.map Prod.fst) ∧
    S.holds = sig.base.holds

/-- `entered` is the state at the start of a join point's body or after a
loop: the listed places whole at fresh variables, and `L` the facts known at
the statement with the variables and the parameters. -/
def Enters (base : State Tm LT) (listed : List (Place × String))
    (params : List (String × LT)) (entered : State Tm LT) : Prop :=
  ∃ typed : List (String × LT),
    (listed.map Prod.snd).Nodup ∧ (∀ v ∈ listed.map Prod.snd, base.fresh v) ∧
    listed.length = typed.length ∧
    (∀ pv vA, (pv, vA) ∈ listed.zip typed →
      vA.1 = pv.2 ∧ ∃ l, base.lookup pv.1 = some l ∧ vA.2 = K.snap l.ty) ∧
    entered =
      { locals := base.locals.map (fun e =>
          match listed.lookup e.1 with
          | some v => (e.1, { e.2 with content := .whole (K.var v) })
          | none => e),
        holds := base.holds,
        logic := facts K base.logic ++ typed ++ params }

/-- The right-hand side of `p := r`: its type, its value, and the state it
leaves (`core.check.assign`, `core.check.call`). -/
inductive RValOk : State Tm LT → RVal Tm LT → CTy LT → Tm → State Tm LT → Prop
  | op {S S1 o T t} : OperandOk D S o T t S1 → RValOk S (.op o) T t S1
  /-- `core.check.call`. A function implementing `Scope::enter` is called
  only by `enter`, and one implementing `Scope::exit` only by `exitCall`. -/
  | call {S S1 S2 f sig args largs binds sb sb2 ms used r vs gv} :
      D.fns f = some sig → sig.scopeEnter = false → sig.scopeExit = false →
      ArgsOk D S args sig.params S1 sb ms used → apart used →
      LArgsOk K false S1 sb largs sig.needs S2 sb2 →
      S2.fresh r → vs.length = ms.length → vs.Nodup → (∀ v ∈ vs, S2.fresh v ∧ v ≠ r) →
      GivesBound K S2 ((sig.result, K.var r) ::
          (ms.zip vs).map (fun (m, v) => ("final " ++ m.1, K.var v)) ++ sb2)
        binds sig.gives gv →
      (∀ b ∈ binds, b ∉ vs ∧ b ≠ r) →
      RValOk S (.call f args largs binds) sig.ret (K.var r)
        ((((ms.zip vs).foldl (fun S (m, v) => S.setContent m.2 (.whole (K.var v))) S2)
          |>.addLogic gv))
  /-- `core.check.enter.token`: `exit` takes the pinned token by value, with
  `&x` for the hold it is pinned to, and only the function the same
  implementation names for `exit`. -/
  | exitCall {S f sig x tok h} :
      D.fns f = some sig → sig.scopeExit = true →
      h ∈ S.holds → h.name = x → h.entered = true → h.token = some tok →
      h.exitFn = some f → S.logic.lookup tok ≠ none →
      RValOk S (.call f [.shr x] [.perm tok .val] []) sig.ret (K.var "()")
        { (S.eraseLogic tok) with
          holds := S.holds.map fun h' =>
            if h'.name = x then { h' with token := none, exited := true } else h' }

/-- The judgement `D; J; G; L |- s : R` (chapter 13, "Checking
statements"); `R` is the current function's signature. -/
inductive Checks (sig : FnSig LT) : Joins Tm LT → State Tm LT → Stmt Tm LT → Prop
  /-- `var x: T; s` -/
  | var {J S x T s} :
      S.fresh x →
      Checks sig J { S with locals := S.locals ++ [(x, ⟨T, .moved⟩)] } s →
      Checks sig J S (.var x T s)
  /-- `core.check.assign`: the place is moved-out, and assignment never drops. -/
  | assign {J S S1 p r T t s} :
      S.lookup p = some ⟨T, .moved⟩ → S.writable p →
      (∀ A, T ≠ .logical A) →
      RValOk K D S r T t S1 →
      Checks sig J (S1.setContent p (.whole t)) s →
      Checks sig J S (.assign p r s)
  /-- `let x := t`: a pure term, checked by the kernel; never a permission
  (`core.syntax.terms`). -/
  | letE {J S x A t s} :
      S.fresh x → K.isPerm A = false → K.hasType S.logic t A →
      Checks sig J (S.addLogic [(x, A)]) s →
      Checks sig J S (.letE x A t s)
  /-- `core.check.step`. -/
  | step {J S S1 xs g ss largs sb gv s} :
      D.steps g = some ss →
      LArgsOk K true S [] largs ss.args S1 sb →
      GivesBound K S1 sb xs ss.gives gv →
      Checks sig J (S1.addLogic gv) s →
      Checks sig J S (.step xs g largs s)
  /-- `core.check.take`. -/
  | take {J S k p A t s} :
      S.lookup p = some ⟨.logical A, .whole t⟩ → K.isPerm A = true → S.writable p → S.fresh k →
      Checks sig J ((S.setContent p .moved).addLogic [(k, A)]) s →
      Checks sig J S (.take k p s)
  /-- `core.check.put`: never a pinned token (`core.check.enter.token`). -/
  | put {J S p k A s} :
      S.lookup p = some ⟨.logical A, .moved⟩ → S.logic.lookup k = some A → ¬ S.pinned k →
      S.writable p →
      Checks sig J ((S.setContent p (.whole (K.var k))).eraseLogic k) s →
      Checks sig J S (.put p k s)
  /-- `core.check.case`, by value. -/
  | case {J S S1 o T t h arms vs} :
      OperandOk D S o T t S1 → D.variants T = some vs → arms.map Prod.fst = vs →
      S1.fresh h →
      (∀ a ∈ arms, Checks sig J (S1.addLogic [(h, K.isVariant t a.1)]) a.2) →
      Checks sig J S (.case o h arms)
  /-- `core.check.join`. -/
  | join {J S j listed params body rest Sb} :
      Enters K S listed params Sb →
      Checks sig J Sb body →
      Checks sig ((j, ⟨listed, params, S⟩) :: J) S rest →
      Checks sig J S (.join j listed params body rest)
  | jump {J S j js args} :
      J.lookup j = some js → Arrives K S js args →
      Checks sig J S (.jump j args)
  /-- `core.check.loop`: entering is arriving at the head; the body knows the
  head's parameters; the statement after knows only the exit's. -/
  | loop {J S l listed params inits exitListed exitParams body rest Sb Sa} :
      Arrives K S ⟨listed, params, S⟩ inits →
      Enters K S listed params Sb →
      Enters K S exitListed exitParams Sa →
      Checks sig ((l, ⟨listed, params, S⟩) :: (l ++ ".exit", ⟨exitListed, exitParams, S⟩) :: J)
        Sb body →
      Checks sig J Sa rest →
      Checks sig J S (.loop l listed params inits exitListed exitParams body rest)
  | continue {J S l js args} :
      J.lookup l = some js → Arrives K S js args →
      Checks sig J S (.continue l args)
  | break {J S l js args} :
      J.lookup (l ++ ".exit") = some js → Arrives K S js args →
      Checks sig J S (.break l args)
  /-- `core.check.return`: the result checks; every `&mut` parameter is
  whole; every other local is moved-out or plain; no hold is in force; the
  `gives` arguments check with `final x` the current content of `x`; and no
  permission is left in `L`. -/
  | ret {J S S1 S2 o t gives sbf} :
      OperandOk D S o sig.ret t S1 →
      ListedWhole S1 (sig.params.filterMap fun (x, m, _) =>
        if m = .mut then some (x, "final " ++ x) else none) sbf →
      (∀ e ∈ S1.locals, (sig.params.any fun q => q.1 = e.1 ∧ q.2.1 ≠ .val) ∨
        e.2.content = .moved ∨ D.plain e.2.ty) →
      S1.holds = [] →
      JumpArgsOk K S1 ((sig.result, t) :: sbf) gives sig.gives S2 →
      noPerms K S2.logic →
      Checks sig J S (.ret o gives)
  | abort {J S} : Checks sig J S .abort
  /-- `core.check.end`. -/
  | endE {J S x l s} :
      S.lookup x = some l → (l.content = .moved ∨ D.plain l.ty) →
      (∀ h ∈ S.holds, h.root ≠ x ∧ h.name ≠ x) →
      Checks sig J { S with locals := S.locals.filter (·.1 ≠ x) } s →
      Checks sig J S (.endE x s)
  /-- `core.check.hold`. -/
  | hold {J S x m p T t s} :
      m ≠ .val → S.lookup p = some ⟨T, .whole t⟩ →
      (m = .shr → S.readable p) → (m = .mut → S.writable p) → S.fresh x →
      Checks sig J { S with
        locals := S.locals ++ [(x, ⟨T, .whole t⟩)]
        holds := S.holds ++ [{ name := x, root := p, mode := m }] } s →
      Checks sig J S (.hold x m p s)
  /-- `core.check.release`: nothing derived from `x` is still held, a token
  pinned to `x` has gone to `exit`, and a `&mut` hold gives its content back
  to the place it held. -/
  | release {J S x h l s} :
      h ∈ S.holds → h.name = x → (∀ h' ∈ S.holds, h'.root ≠ x) →
      (h.entered = true → h.exited = true) →
      S.lookup x = some l →
      Checks sig J
        { (match h.mode, l.content with
            | .mut, .whole t => S.setContent h.root (.whole t)
            | _, _ => S) with
          locals := S.locals.filter (·.1 ≠ x) |>.map fun e =>
            if h.mode = .mut ∧ e.1 = h.root then (e.1, { e.2 with content := l.content }) else e
          holds := S.holds.filter (·.name ≠ x) } s →
      Checks sig J S (.release x s)
  /-- `core.check.enter`: `x` is bound by a hold of mode `&` not entered
  before; `v` is the runtime result; the key and the token are bound as for
  a call, and the token is pinned to the hold. -/
  | enter {J S v f fsig x key tok h t kn kT tn tT s} :
      D.fns f = some fsig → fsig.scopeEnter = true →
      h ∈ S.holds → h.name = x → h.mode = .shr → h.entered = false →
      S.lookup x = some ⟨(fsig.params.headD ("", .shr, .bool)).2.2, .whole t⟩ →
      fsig.gives = [(kn, kT), (tn, tT)] →
      [v, key, tok].Nodup → (∀ y ∈ [v, key, tok], S.fresh y) →
      Checks sig J
        { S with
          locals := S.locals ++ [(v, ⟨fsig.ret, .whole (K.var v)⟩)]
          holds := S.holds.map fun h' =>
            if h'.name = x then
              { h' with entered := true, token := some tok, exitFn := D.exitOf f }
            else h'
          logic := S.logic ++
            [(key, K.subst [(fsig.result, K.var v), ((fsig.params.headD ("", .shr, .bool)).1, t)] kT),
             (tok, K.subst [(fsig.result, K.var v), (kn, K.var key),
               ((fsig.params.headD ("", .shr, .bool)).1, t)] tT)] } s →
      Checks sig J S (.enter v f x key tok s)

/-- A function's body checks against its signature, starting from its
parameters whole at their own names and its `needs` block in `L`
(`core.syntax.functions`). -/
def FnChecks (sig : FnSig LT) (body : Stmt Tm LT) : Prop :=
  Checks K D sig []
    { locals := sig.params.map fun (x, _, T) => (x, ⟨T, .whole (K.var x)⟩)
      holds := []
      logic := sig.generic ++ sig.needs.map fun p => (p.name, p.ty) } body

end Proverb.CoreSpec
