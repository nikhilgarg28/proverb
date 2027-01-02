import Proverb.Blanket
import Reference.Foreign
import Reference.Coherence
import Reference.GenericQueries
import Reference.Usefulness

/-!
The bodies of functions: what type each expression has, and whether each
value is used as its type and its mode allow (chapters 2 to 7 and RFC 0005).

Inside a body, types are inferred. What an expression is expected to be is
passed down, and what it is found to be is unified with that. A number
without a suffix is a variable of numbers, and is an `i32` or an `f64` if
nothing in the body fixes it (`types.primitive`).

This is tooling. It is not part of what is proved, and its functions need
not be total.
-/

namespace Reference.Types

open Reference

/-- What a variable of a body may be bound to: `evidence`, what follows
`by`, is a proof or a strategy, which its type tells
(`logic.prove.strategy`). -/
inductive VKind | any | int | float | evidence
  deriving BEq, Inhabited

/-- How a local name came to be, for the unused-name warnings
(`names.unused`): a parameter, a binding in the body, or a name that may
be used without being written (`self`, a `needs` entry, a named result). -/
inductive Origin | param | binding | exempt | permission
  deriving BEq, Inhabited

structure Local where
  ty : Ty
  mode : Mode
  mutable : Bool
  /-- `let x;`: assigned later, with or without `mut` -/
  later : Bool := false
  origin : Origin := .binding
  deriving Inhabited

/-- Whether the local is a borrow: a name bound by `&` or `&mut`. A
permission is none (`refs.value`). -/
def Local.borrow (l : Local) : Bool := l.mode != .val && l.origin != .permission

structure BCx where
  /-- Source evidence for projections when an unrelated implementation
  uses requirements outside the generic query language. -/
  project : Array TraitApplication → String → String → Ty → List Ty → Option Ty :=
    fun _ _ _ _ _ => none
  /-- Only the immediate target of unfold! gets the opening diagnostic. -/
  opening : Option Nat := none
  /-- The call immediately under a written contract and its wrapper. -/
  contractCall : Option (Nat × Nat) := none
  w : World
  fi : Nat
  sig : FnSig
  sc : TyScope
  deriving Inhabited

/-- Runtime dependencies retain their method and call-site identity even
when the guest never constructs this implementation. Instance indices
refer to the world used for this check. -/
structure QuotedMethod where
  file : Nat
  node : Nat
  calls : List (Nat × FnSig)
  selections : Std.HashMap Nat Nat
  actuals : Std.HashMap Nat (Array Ty)
  deriving Inhabited

structure BSt where
  vars : Array (Option Ty) := #[]
  vkinds : Array VKind := #[]
  /-- numerals of logical code that no arithmetic used: they may be values
  of a bounded integer type (`types.logical.snapshot.int`) -/
  numerals : Std.HashSet Nat := {}
  locals : Std.HashMap Nat Local := {}
  exprs : Array (Nat × Ty) := #[]
  /-- Selected call modes in an accessor body, used when it yields a place. -/
  resultModes : Std.HashMap Nat Mode := {}
  /-- Literal and negation checks wait for all uses to fix inferred types. -/
  literals : Array (Nat × Ty × Nat × Bool) := #[]
  /-- Each runtime comparison: its key, the comparison or chain it is a
  link of, the operands' type and whether it is an equality. -/
  comparisons : Array (Nat × Nat × Ty × Bool) := #[]
  /-- Each logical equation, `===` or `!==`, with its left operand's type. -/
  equations : Array (Nat × Ty) := #[]
  negations : Array (Nat × Ty) := #[]
  requirements : Array (Nat × FnSig × Array Ty) := #[]
  /-- The explicit parameters of calls that take their defaults if the
  body leaves them unfixed: the variable, the default, the call
  (`gen.param.default.call`). -/
  callDefaults : Array (Ty × Option Ty × Nat) := #[]
  contractResults : Array (Ty × Nat) := #[]
  errors : Array (String × Nat) := #[]
  /-- the warnings (`unusedLocals`), which reject nothing -/
  warnings : Array (String × Nat) := #[]
  errorNodes : Array Nat := #[]
  /-- the expression of each statement of running code whose value nothing
  uses, with its type (`ops.statement.value`) -/
  ignored : Array (Nat × Ty) := #[]
  /-- the loops around, innermost first: for `loop`, the variable of its
  value -/
  loops : List (Option Nat) := []
  broke : List Bool := []
  /-- the carriers of the try blocks around, innermost first: where a `?`
  goes (`ops.try.control`) -/
  tryTargets : List Ty := []
  /-- First residual that escapes this function rather than a nested try. -/
  escapingTry : Option Nat := none
  /-- the `gives` block of each loop around, innermost first (`ops.loop.gives`) -/
  loopGives : List (Option Nat) := []
  /-- the tails `v # (p)` of loops' `else` blocks about to be checked, with
  the loop's `gives` (`ops.loop.gives`) -/
  exitTails : List (Nat × Option Nat) := []
  /-- the results `v # (p)` that pass the function's own `gives`: its
  body's tail and a `return`'s value (`fn.contract.return`) -/
  returnTails : List Nat := []
  /-- the expression about to be checked is the function's result: an
  accessor's may end in a borrow (`fn.accessor`) -/
  result : Bool := false
  unsupported : Option String := none
  /-- checking logical code: a proposition, a quantifier, a proof -/
  logic : Bool := false
  /-- The last `model!(x)` of a declared model, and the type of `x`. -/
  modelOperand : Option (Nat × Ty) := none
  /-- integer literals of logical code, `Nat`s unless fixed (`Int`s if
  negative) -/
  logicLiterals : Array (Ty × Bool) := #[]
  /-- each `_` that nothing expected to be a proof where it was checked,
  with its type: reported when the function is done unless inference made
  it a proof (`types.tuple.dependent`). A `prove!(_) by e` is one too, and
  may stand for no proposition (`logic.prove.due`) -/
  openHoles : Array (Nat × Ty × Bool) := #[]
  /-- inside a closure that is the strategy after `by`, where `names!` is
  written (`logic.strategy.names`) -/
  namesAllowed : Bool := false
  /-- the string and float literals of patterns, each by its spelling -/
  patternLiterals : Array String := #[]
  /-- the type each `let` link takes apart, by the link's node -/
  linkTypes : Array (Nat × Ty) := #[]
  /-- inside a guard: what it may not change, as a local and a field path:
  the scrutinee place, and the arm's bindings whole (`ops.match.order`) -/
  guarded : Array (Nat × List String) := #[]
  /-- the calls checked and the functions they call, the last first -/
  calls : List (Nat × FnSig) := []
  selections : Std.HashMap Nat Nat := {}
  actuals : Std.HashMap Nat (Array Ty) := {}
  quotedMethods : Array QuotedMethod := #[]
  /-- each call through a function pointer, with the parameters and the
  entries of the pointer's type (`fn.pointer.call`) -/
  pointerCalls : Array (Nat × List Ty) := #[]
  /-- the places about to be changed, whose elements `IndexMut` finds -/
  changedPlaces : Std.HashSet Nat := {}
  /-- each step to the value that a value leads to (`ops.deref`), by the
  expression that writes it or leaves it out: the type that each step there
  goes from, in order, and the one that the last leads to -/
  steps : Std.HashMap Nat (Array Ty × Ty) := {}
  /-- each `unfold!` of the body, by its call and the function it calls,
  for the access rules once the call's types are known
  (`logic.unfold.lookup`) -/
  unfolds : Array (Nat × FnSig × Option Nat) := #[]
  /-- each trait value built, its call, its type and its witnesses, for
  the checks of the witnesses once the body's types are known
  (`gen.any.construct`) -/
  constructions : Array (Nat × Ty × Array Ty) := #[]
  /-- each type that the body writes or makes a value of, with its place:
  its arguments must be what its declaration asks for (`bodyApplications`) -/
  applied : Array (Nat × Ty) := #[]
  /-- the `where` bounds the signature's bounds imply (`impliedWhereBounds`) -/
  implied : Array TraitApplication := #[]
  /-- the hidden types the body took apart, each a new generic parameter
  after the signature's, with what its bound gives it
  (`gen.any.destructure`) -/
  opened : Array Generic := #[]
  /-- Types of splice operands, evaluated in the producer environment. -/
  captures : Std.HashMap Nat Ty := {}
  /-- A field witness opens once per quote and resolved local. -/
  fieldTypes : Std.HashMap (Nat × Nat) Ty := {}
  /-- Resolved calls of the field requirement primitive in guest code. -/
  fieldRequests : Array Nat := #[]
  openedBounds : Array TraitApplication := #[]
  openedEqualities : Array Equality := #[]
  /-- each type taken apart: its parameter, the trait value type it came
  from, its binder there, the block or arm it is in scope in, and whether
  that has ended (`gen.any.scope`) -/
  openedAt : Array (Nat × Ty × Nat × Nat × Bool) := #[]
  /-- the innermost block, and the `match` arm whose pattern is being
  checked -/
  lexicalBlock : Option Nat := none
  armScope : Option Nat := none
  /-- what a returned value is checked against: the result with each
  opaque type of the function's own `Some` result a variable, whose
  solution is its hidden type (`gen.some.hide`) -/
  ret : Option Ty := none
  /-- those variables, by binder -/
  hidingVars : Array Ty := #[]
  /-- each `Some` a `let` states (`gen.some.let`): its node, the type,
  and each binder's parameter with the variable its hidden type is found
  in -/
  letSomes : Array (Nat × Ty × Array (Nat × Ty)) := #[]
  /-- the hidden types of the function's own `Some` result, once found
  (`gen.some.result`) -/
  hidden : Option (Array Ty) := none
  /-- the declared proposition whose arms are being checked -/
  declaring : Option String := none
  /-- what the pattern being checked takes apart, where it is written -/
  matched : Option Nat := none
  /-- the proof type written for each `let` name (`logic.prop`) -/
  stated : Std.HashMap Nat Nat := {}
  /-- the types of the parameters written without one of each proof closure
  being checked (`logic.prop.forall`) -/
  hypotheses : List Ty := []
  /-- the types that closures' `needs` list, each where it is written, and
  the entry's name: they must be `Fungible` (`fn.closure.needs`) -/
  closureNeeds : Array (Nat × Ty × Option Nat) := #[]

abbrev B := ReaderT BCx (StateM BSt)

def file : B SFile := do return (← read).w.files[(← read).fi]!.src

def nameOf (tok : Nat) : B RDef := do
  return ((← read).w.files[(← read).fi]!.names[tok]?).getD .unresolved

/-- The scope written types are read in: the signature's, with the hidden
types taken apart so far after its parameters. -/
def scope : B TyScope := do
  let sc := (← read).sc
  return { sc with generics := sc.generics ++ (← get).opened }

/-- The bounds the body may use: the signature's, those its bounds imply
through `where` clauses, then those of the hidden types taken apart. -/
def bounds : B (Array TraitApplication) := do
  return (← read).sig.bounds ++ (← get).implied ++ (← get).openedBounds

def equalities : B (Array Equality) := do
  return (← read).sig.equalities ++ (← get).openedEqualities

def report (code : String) (n : Nat) : B Unit := do
  let f ← file
  modify fun s => { s with errors := s.errors.push (code, f.line n),errorNodes := s.errorNodes.push n }

/-- Keep the type `t`, which the body writes or makes a value of at `n`, for
`bodyApplications`. Logic takes a type for its model, which every value
has, whatever its class. -/
def applies (n : Nat) (t : Ty) : B Unit := do
  if (← get).logic || (← read).sig.logic then return
  modify fun s => { s with applied := s.applied.push (n, t) }

/-- Check the declaration's visibility region, including its package/module identity. -/
def checkVisibility (vis : Nat) (declFile : Nat) (tok : Nat) : B Unit := do
  let c ← read
  if !visibleFrom c.w vis declFile c.fi then report "P0204" tok

def unsupported (why : String) : B Unit :=
  modify fun s => if s.unsupported.isSome then s else { s with unsupported := some why }

def record (n : Nat) (t : Ty) : B Unit :=
  modify fun s => { s with exprs := s.exprs.push (n, t) }

def fresh (k : VKind := .any) : B Ty := do
  let s ← get
  set { s with vars := s.vars.push none, vkinds := s.vkinds.push k }
  return .var s.vars.size

partial def shallow (t : Ty) : B Ty := do
  match t with
  | .var i =>
    match (← get).vars[i]?.join with
    | some u => shallow u
    | none => return t
  | _ => return t

partial def zonk (t : Ty) : B Ty := do
  match ← shallow t with
  | .tuple ts => return .tuple (← ts.mapM zonk)
  | .array e n => return .array (← zonk e) (← zonk n)
  | .slice e => return .slice (← zonk e)
  | .adt k as => return .adt k (← as.mapM zonk)
  | .assoc k m as => return .assoc k m (← as.mapM zonk)
  | .ptr e => return .ptr (← zonk e)
  | .static e => return .static (← zonk e)
  | .snap e => return .snap (← zonk e)
  | .arrow a b => return .arrow (← zonk a) (← zonk b)
  -- a trait value type met with a witness still to be inferred
  | .any bs b => return .any (← bs.mapM zonk) (← zonk b)
  | .hidden es flags => return .hidden (← es.mapM zonk) flags
  | .trait k as => return .trait k (← as.mapM zonk)
  | .hiddenValue v => return .hiddenValue (← zonk v)
  | .equal a b => return .equal (← zonk a) (← zonk b)
  | .fnPtr ps r ext => return .fnPtr (← ps.mapM zonk) (← zonk r) ext
  | .lent t m => return .lent (← zonk t) m
  | .someType bs b => return .someType (← bs.mapM zonk) (← zonk b)
  | .opaqueTy key k as => return .opaqueTy key k (← as.mapM zonk)
  | .entry t g => return .entry (← zonk t) g
  | u => return u

/-- The signature of binder `k` of function `key`'s `Some` result. -/
def opaqueSigOf (key : String) (k : Nat) : B (Option OpaqueSig) := do
  let w := (← read).w
  let some i := w.fnOf[key]? | return none
  return (w.fns[i]?).bind (·.opaques[k]?)

/-- The bound of an opaque type, at its arguments, and what the bound
fixes (`gen.some.opaque`); nothing for another type. -/
def opaqueBound (t : Ty) : B (Array TraitApplication × Array Equality) := do
  let .opaqueTy key k args := t | return (#[], #[])
  let some o ← opaqueSigOf key k | return (#[], #[])
  let a := args.toArray
  return (o.bounds.map fun b => {b with receiver := b.receiver.subst a, arguments := b.arguments.map (·.subst a)},
          o.equalities.map fun e => {e with projection := e.projection.subst a, value := e.value.subst a})

/-- The opaque types in `t`. -/
partial def opaquesIn : Ty → List Ty
  | t@(.opaqueTy _ _ ts) => t :: ts.flatMap opaquesIn
  | .tuple ts | .adt _ ts | .assoc _ _ ts | .hidden ts _ | .trait _ ts => ts.flatMap opaquesIn
  | .array e _ | .slice e | .ptr e | .snap e | .hiddenValue e | .lent e _ => opaquesIn e
  | .arrow a b | .equal a b => opaquesIn a ++ opaquesIn b
  | .any bs b | .someType bs b | .fnPtr bs b _ => bs.flatMap opaquesIn ++ opaquesIn b
  | _ => []

def bind (i : Nat) (t : Ty) : B Unit :=
  modify fun s => { s with vars := s.vars.set! i (some t) }

/-- Binds the variables in `t` to `unknown`, a type of which nothing is
known. -/
partial def forget (unknown t : Ty) : B Unit := do
  match ← shallow t with
  | .var i => bind i unknown
  | .tuple ts | .adt _ ts | .assoc _ _ ts | .hidden ts _ | .trait _ ts => ts.forM (forget unknown)
  | .slice e | .ptr e | .static e | .snap e | .hiddenValue e | .lent e _ => forget unknown e
  | .array a b | .arrow a b | .equal a b =>
    forget unknown a
    forget unknown b
  | .any ts b | .fnPtr ts b _ =>
    ts.forM (forget unknown)
    forget unknown b
  | _ => return

def isInt : Ty → Bool | .int _ => true | _ => false

/-- The integer type whose range a literal of type `t` must fit: an
integer type, or a bounded integer, the snapshot of one
(`types.logical.snapshot.int`). -/
def literalInt : Ty → Option String
  | .int name | .snap (.int name) => some name
  | _ => none
def isFloat : Ty → Bool | .float _ => true | _ => false

private partial def containsAssociated : Ty → Bool
  | .assoc .. => true
  | .adt _ args | .tuple args => args.any containsAssociated
  | .ptr t | .static t | .snap t | .slice t | .array t _ | .lent t _ | .entry t _ => containsAssociated t
  | .arrow a b => containsAssociated a || containsAssociated b
  | .fnPtr ps r _ => ps.any containsAssociated || containsAssociated r
  | _ => false

/-- Each projection in a type replaced by the value `project` gives it, the
innermost first: `ModelOf<<[T] as Index<usize>>::Output>` is `ModelOf<T>`. -/
partial def selectedProjections (project : String → String → Ty → List Ty → Option Ty) : Ty → Ty
  | .assoc key member (receiver :: arguments) =>
    let receiver := selectedProjections project receiver
    let arguments := arguments.map (selectedProjections project)
    (project key member receiver arguments).getD (.assoc key member (receiver :: arguments))
  | .adt key ts => .adt key (ts.map (selectedProjections project))
  | .tuple ts => .tuple (ts.map (selectedProjections project))
  | .ptr t => .ptr (selectedProjections project t)
  | .static t => .static (selectedProjections project t)
  | .slice t => .slice (selectedProjections project t)
  | .array t n => .array (selectedProjections project t) n
  | t => t

/-- The value an implementation gives its associated member `member`, read
in the implementation's scope. -/
def implAssociatedValue (w : World) (i : TraitInstance) (member : String) : Option Ty := do
  let f := w.files[i.file]!.src
  let items ← f.child i.node "ItemList"
  let m ← (f.nodes items).find? fun m => f.kind m == "TypeItem" &&
    (f.child m "Ident").map f.text == some member
  let v ← (f.nodes m).find? fun c => isType (f.kind c)
  return readTy w {file := i.file, generics := i.generics, selfTy := some i.application.receiver} v

/-- Whether an implementation has its own function `name`, rather than its
trait's default. -/
def supplies (w : World) (inst : TraitInstance) (name : String) : Bool :=
  let src := w.files[inst.file]!.src
  match src.child inst.node "ItemList" with
  | some l => (src.nodes l).any fun m => src.kind m == "FnItem" &&
      ((src.child m "Ident").map src.text) == some name
  | none => false

/-- What a path of `names!` names: a function, with the implementation where
the function is a trait's declaration; a member of a trait whose
implementation is not known; no function; nothing, the error reported; or
what an implementation that is not represented here may supply. -/
inductive NamedFn where
  | fn (i : Nat) (selected : Option Nat)
  | member
  | other
  | reported
  | unknown

/-- What `<T as Tr>::f` names. -/
structure QualifiedMember where
  /-- the trait's own declaration of it -/
  declared : Nat
  /-- the token of its name -/
  tok : Nat
  /-- `T` and the arguments of `Tr` -/
  actual : Array Ty
  /-- the implementation, where no bound says that there is one -/
  selected : Option Nat

/-- The member `name` of `Model`, the trait every type meets
(`types.logical.model`): `T::model(s)` reads `T`'s model. -/
def modelTraitMember (w : World) (name : String) : Option Nat := do
  let key ← w.lang.get? "model"
  ((w.traitMembers[key]?).getD #[]).find? (fun i => w.fns[i]!.name == name)

/-- Whether a type parameter is bounded `?Discard`. -/
def genericMaybeLinear (tf : TFile) (g : Generic) : Bool :=
  let f := tf.src
  g.maybeLinear || g.boundNodes.any fun b =>
    f.has b "Question" &&
      ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).any fun tok =>
        match tf.names[tok]? with
        | some (.builtin _ "Discard") | some (.planned _ "Discard") => true
        | _ => false

/-- `actual` is `pattern` with its parameters replaced, the replacements
recorded. -/
partial def matchTy (p a : Ty) (sub : Array (Option Ty)) : Option (Array (Option Ty)) :=
  let lists (ps as : List Ty) : Option (Array (Option Ty)) :=
    if ps.length != as.length then none
    else (ps.zip as).foldlM (fun sub (p, a) => matchTy p a sub) sub
  match p, a with
  | .param i, _ =>
    match sub[i]? with
    | some none => some (sub.set! i (some a))
    | some (some t) => if t == a then some sub else none
    | none => none
  | .tuple ps, .tuple as => lists ps as
  | .adt x ps, .adt y as => if x == y then lists ps as else none
  | .assoc x m ps, .assoc y n as => if x == y && m == n then lists ps as else none
  | .ptr p, .ptr a | .static p, .static a | .snap p, .snap a | .slice p, .slice a => matchTy p a sub
  | .array p n, .array a m => (matchTy p a sub).bind (matchTy n m ·)
  | .lent p x, .lent a y | .entry p x, .entry a y => if x == y then matchTy p a sub else none
  | .fnPtr ps r x, .fnPtr as q y => if x == y then (lists ps as).bind (matchTy r q ·) else none
  | _, _ => if p == a then some sub else none

mutual
/-- Each projection in a type whose implementation is a single
non-generic one, the one the function is in, or one that this requires by a
supertrait, replaced by the value that implementation gives it: what the
trait solver cannot represent (a logical associated type) still has the
value of an exactly known implementation. -/
partial def directProjection (w : World) (s : FnSig) : Nat → Ty → Ty
  | 0, t => t
  | fuel+1, t =>
    let go := directProjection w s fuel
    match t with
    | .assoc key member args =>
      let args := args.map go
      match args with
      | receiver :: rest =>
        let goal : TraitApplication := {key, receiver, arguments := rest.toArray}
        let own (i : TraitInstance) : Bool := i.file == s.file && i.node < s.node &&
          s.node < w.files[i.file]!.src.elems[i.node]!.next
        -- `impl DerefMut for T` requires `impl Deref for T` at its parameters
        let required (i : TraitInstance) : Bool := rest.isEmpty && w.instances.any fun o =>
          own o && o.application.receiver == receiver &&
          o.generics.map (·.kind) == i.generics.map (·.kind) &&
          (traitRequirements w o.application.key).contains {goal with receiver := .param 0}
        let heads := w.instances.filter fun i =>
          i.application == goal && (i.generics.isEmpty || own i || required i)
        let value := match heads.toList with
          | [i] => implAssociatedValue w i member
          | _ => none
        -- a type's model through the one generic `Model` implementation
        -- whose head it matches (`types.logical.model.replace`), as the
        -- trait solver selects it: `ModelOf<Ref<k, T>>` is `ModelOf<T>`
        let value := value.orElse fun _ =>
          if w.lang.get? "model" != some key || !rest.isEmpty then none else
          let matched := w.instances.toList.filterMap fun i =>
            if i.application.key != key || i.generics.isEmpty then none else
            (matchTy i.application.receiver receiver
              (Array.replicate i.generics.size none)).map (i, ·)
          match matched with
          | [(i, sub)] => (implAssociatedValue w i member).map
              (·.subst (sub.map (·.getD .unknown)))
          | _ => none
        -- a type no `Model` implementation replaces has its structural model
        let value := value.orElse fun _ =>
          if w.lang.get? "model" == some key && !replacedModel w receiver then
            structuralModel w s fuel member receiver
          else none
        match value with
        | some v => go v
        | none => .assoc key member args
      | [] => .assoc key member args
    | .adt n ts => .adt n (ts.map go)
    | .tuple ts => .tuple (ts.map go)
    | .ptr e => .ptr (go e)
    | .static e => .static (go e)
    -- a substitution can put a logical type under `Snap`, which is then
    -- that type (`types.logical.snapshot`)
    | .snap e => snapOf w s.file #[] (go e)
    | .slice e => .slice (go e)
    | .array e n => .array (go e) n
    | .arrow a b => .arrow (go a) (go b)
    | .fnPtr ps r ext => .fnPtr (ps.map go) (go r) ext
    | .lent e m => .lent (go e) m
    | .entry e g => .entry (go e) g
    | t => t

/-- The structural model of a type no `Model` implementation replaces
(`types.logical.model.structural`); `none` where it is not known here: a
parameter, a projection, and a runtime struct or enum. -/
partial def structuralModel (w : World) (s : FnSig) (fuel : Nat) (member : String) (t : Ty) : Option Ty :=
  let parts (ts : List Ty) : Option (List Ty) := ts.mapM (modelOf w s fuel member)
  match t with
  | .int n => some (if signed n then .logicInt else .nat)
  | .char => some .nat
  | .bool => some .bool
  | .tuple ts => (parts ts).map .tuple
  -- Text is modeled by its UTF-8 bytes, as in Kernel.modelOfTy.
  | .str => do
    let list ← w.lang.get? "list"
    some (.adt list [.nat])
  -- array and slice contents: std's `List` of the elements' models
  | .array e _ | .slice e => do
    let list ← w.lang.get? "list"
    let e ← modelOf w s fuel member e
    some (.adt list [e])
  | .adt k ts =>
    -- a runtime struct's or enum's model stays its projection over its
    -- runtime arguments, its parts read at their models (RFC 0044 T6)
    match w.adts[k]? with
    | some a => if hasClass w a.file a.node "Logical" then some t else none
    | none => none
  | .assoc .. => if (structuralSource w t).isSome then some t else none
  | .nat | .logicInt | .prop | .proof | .arrow .. | .snap _ => some t
  -- a raw pointer is read as itself: its address and its location
  | .ptr _ => some t
  -- a handle's model is that of the value it leads to (`types.static`)
  | .static t => modelOf w s fuel member t
  | _ => none

/-- A part's model: its written `Model` implementation's `M`, else its
structural model, else the projection itself. -/
partial def modelOf (w : World) (s : FnSig) (fuel : Nat) (member : String) (t : Ty) : Option Ty :=
  match w.lang.get? "model" with
  | none => none
  | some model =>
    if replacedModel w t then some (directProjection w s fuel (.assoc model member [t]))
    -- a part whose model is not known here, as a parameter's, is its
    -- projection
    else some ((structuralModel w s fuel member t).getD (.assoc model member [t]))
end

/-- How a struct or enum is read in logical code: as its structural model
or as its snapshot. -/
inductive View | model | snap
  deriving BEq

/-- What the compiler declares for the measure of a type's values: `measure`,
`measure_by`, and the equation of a struct (`none`) or of a variant. -/
inductive MeasureMember | measure | by | equation (variant : Option Nat)
  deriving BEq, Inhabited

mutual
/-- Whether a value of the type `key` holds one of its type parameter `i`,
which its measure then counts. A type in `asked` holds nothing only because
it holds itself. -/
partial def holdsParam (w : World) (key : String) (i : Nat) (asked : List (String × Nat)) : Bool :=
  match w.adts[key]? with
  | none => false
  | some a =>
    if (a.generics[i]?).map (·.kind) != some .type || asked.contains (key, i) then false
    else
      let asked := (key, i) :: asked
      a.fields.any (fun f => holdsValue w f.ty i asked) ||
        a.variants.any (fun v => v.2.any (holdsValue w · i asked))

partial def holdsValue (w : World) (t : Ty) (i : Nat) (asked : List (String × Nat)) : Bool :=
  match t with
  | .param j => i == j
  | .tuple ts => ts.any (holdsValue w · i asked)
  | .snap t | .array t _ | .slice t => holdsValue w t i asked
  | .adt key args =>
    args.zipIdx.any fun (a, j) => holdsValue w a i asked && holdsParam w key j asked
  | _ => false
end

/-- The member `name` that the compiler gives the type `key`. `measure` needs
no function, so only a type that counts no type parameter has it. -/
def measureMember (w : World) (key : String) (name : String) : Option MeasureMember := do
  let a ← w.adts[key]?
  let logical := hasClass w a.file a.node "Logical"
  guard (["StructItem", "EnumItem", "UnionItem"].contains a.kind)
  if name == "measure_by" then return .by
  if name == "measure" then
    guard !((List.range a.generics.size).any (holdsParam w key · []))
    return .measure
  if name == "measure_eq" then
    guard (a.kind == "StructItem" && !logical)
    return .equation none
  guard (name.startsWith "measure_eq_")
  let v := name.drop 11
  if a.kind == "StructItem" then
    guard (logical && v == a.name)
    return .equation none
  return .equation (some (← a.variants.findIdx? (·.1 == v)))

mutual
/-- A type with its projections resolved, and a snapshot at its head
reduced where it is not a type of its own (`types.logical.snapshot`). -/
partial def resolvedType (t : Ty) : B Ty := do
  match ← projectionsResolved t with
  | .snap a => snapTy (← resolvedType a)
  | t => return t

/-- `Snap<t>`, reduced where it is not a type of its own; a pointer-sized
integer's snapshot is the bounded integer of the target's width. -/
partial def snapTy (t : Ty) : B Ty := do
  let cx ← read
  let bits := cx.w.pointerBits
  let t := match ← shallow t with
    | .int "usize" => Ty.int s!"u{bits}"
    | .int "isize" => Ty.int s!"i{bits}"
    | t => t
  return snapOf cx.w (← scope).file (← scope).generics t

partial def projectionsResolved (t : Ty) : B Ty := do
  let t ← zonk t
  if !containsAssociated t then return t
  let cx ← read
  if hasInvalidAssociated cx.w t then return .error
  -- what a bound in scope fixes, `T: Tr<N = U>`, first, and what an
  -- opaque type's bound fixes (`gen.some.opaque`)
  let opaqueEqs ← (opaquesIn t).toArray.foldlM (fun acc o => do return acc ++ (← opaqueBound o).2) #[]
  let t := equalitiesApplied ((← equalities) ++ opaqueEqs) t
  if (cx.w.files[cx.sig.file]!.src.child cx.sig.node "WhereClause").isSome then return t
  match Queries.normalize cx.w (← scope) (← bounds) t with
  | .ok r => return equalitiesApplied ((← equalities) ++ opaqueEqs) r
  | .error _ =>
    -- The query reads every implementation of each trait it meets, and one
    -- that it cannot represent stops it. The search with a count reads only
    -- those of the projection's own trait.
    let t := directProjection cx.w cx.sig 65 t
    if (← scope).generics.any (!·.kind matches .type | .const) then return t
    return directProjection cx.w cx.sig 65 (selectedProjections (cx.project (← bounds)) t)
end

/-- Whether two types agree, binding variables so that they do. A type
not known here, or not found, agrees with every type. -/
partial def unify (a b : Ty) : B Bool := do
  let a ← resolvedType a
  let b ← resolvedType b
  match a, b with
  -- a variable met by a type not known, or not found, takes it
  | .var i, .unknown | .unknown, .var i =>
    bind i .unknown
    return true
  | .var i, .error | .error, .var i =>
    bind i .error
    return true
  -- so do those inside one
  | .unknown, t | .error, t =>
    forget a t
    return true
  | t, .unknown | t, .error =>
    forget b t
    return true
  | .var i, .var j =>
    if i == j then return true
    let (ki, kj) := ((← get).vkinds[i]!, (← get).vkinds[j]!)
    let numerals := (← get).numerals
    if ki == .any || (ki == .evidence && kj != .any) then
      bind i b
      return true
    if kj == .any || kj == .evidence || ki == kj then
      -- `j` stands for both: a numeral if each `.int` side is one
      let numeral := numerals.contains i && (kj != .int || numerals.contains j)
      modify fun s => { s with numerals := if numeral then s.numerals.insert j else s.numerals.erase j }
      bind j a
      return true
    return false
  | .var i, t | t, .var i =>
    match (← get).vkinds[i]! with
    | .any | .evidence =>
      bind i t
      return true
    | .int =>
      -- a numeral where a bounded integer is expected is one
      -- (`types.logical.snapshot.int`)
      let numeral := (← get).numerals.contains i
      let bounded := match t with
        | .snap (.int _) => numeral
        | _ => false
      if isInt t || t == .nat || t == .logicInt || bounded then
        bind i t
        return true
      return false
    | .float =>
      if isFloat t then
        bind i t
        return true
      return false
  | .int x, .int y => return x == y
  | .float x, .float y => return x == y
  | .bool, .bool | .char, .char | .str, .str | .never, .never => return true
  | .tuple xs, .tuple ys =>
    if xs.length != ys.length then return false
    let mut ok := true
    for (x, y) in xs.zip ys do ok := (← unify x y) && ok
    return ok
  | .array x n, .array y m => return (← unify x y) && (← unify n m)
  | .number n, .number m => return n == m
  | .slice x, .slice y => unify x y
  | .adt k xs, .adt l ys =>
    if k != l || xs.length != ys.length then return false
    let mut ok := true
    for (x, y) in xs.zip ys do ok := (← unify x y) && ok
    return ok
  | .assoc k m xs, .assoc l n ys =>
    -- Associated outputs are not injective. Equality of outputs cannot infer
    -- the receiver or select a trait application backwards from a result.
    if k != l || m != n then return false
    return (← xs.mapM zonk) == (← ys.mapM zonk)
  | .ptr x, .ptr y | .static x, .static y | .snap x, .snap y => unify x y
  | .nat, .nat | .logicInt, .logicInt | .prop, .prop => return true
  -- a proposition is outside a proof type's identity
  | .proof, .proof => return true
  | .arrow a b, .arrow c d => return (← unify a c) && (← unify b d)
  | .indexConst i, .indexConst j => return i == j
  | .param i, .param j => return i == j
  -- trait value types: binders by position, bounds in their order
  | .any xs a, .any ys b => return (← unifyLists xs ys) && (← unify a b)
  | .hidden xs f, .hidden ys g => if f != g then return false else unifyLists xs ys
  | .trait k xs, .trait l ys => if k != l then return false else unifyLists xs ys
  | .hiddenValue x, .hiddenValue y => unify x y
  -- `fn.pointer.extern`: nothing converts between the two
  | .fnPtr xs a e, .fnPtr ys b f =>
    if e != f then return false else return (← unifyLists xs ys) && (← unify a b)
  | .lent x m, .lent y n | .entry x m, .entry y n => if m != n then return false else unify x y
  | .equal x y, .equal z w => return (← unify x z) && (← unify y w)
  | .bound d i, .bound e j => return d == e && i == j
  -- the same binder of the same function at the same arguments
  -- (`gen.some.identity`)
  | .opaqueTy f k xs, .opaqueTy g j ys => if f != g || k != j then return false else unifyLists xs ys
  | _, _ => return false
where
  unifyLists (xs ys : List Ty) : B Bool := do
    if xs.length != ys.length then return false
    for (x, y) in xs.zip ys do
      if !(← unify x y) then return false
    return true

/-- What a type is as a number of the logic: `Nat` for an unsigned
integer, `Int` for a signed one (its model), the type itself for a logical
number or an integer literal not yet fixed. -/
def number (t : Ty) : B (Option Ty) := do
  match ← shallow t with
  | .int s => return some (if signed s then .logicInt else .nat)
  -- a `char`'s model is a `Nat` (`text.char`)
  | .char => return some .nat
  | .nat => return some .nat
  | .logicInt => return some .logicInt
  | .var i => return if (← get).vkinds[i]! == .int then some (.var i) else none
  | _ => return none

/-- Whether a number of logical code of type `a` stands where one of type
`b` is expected, both known: a `Nat` widens to an `Int`, an `Int` is not a
`Nat` (`types.logical`). -/
def numbersKnown (a b : Ty) : B Bool := do
  match (← number a), (← number b) with
  | some (.var _), _ | _, some (.var _) => return false
  | some .logicInt, some .nat => return false
  | some _, some _ => return true
  | _, _ => return false

/-- An `Int` of logical code where a `Nat` is expected. -/
def intAtNat (a b : Ty) : B Bool := do
  match (← number a), (← number b) with
  | some .logicInt, some .nat => return true
  | _, _ => return false

/-- Two numbers of logical code: the type they meet at, `Int` if either is
one, else `Nat`. A literal not yet fixed takes the other's type. -/
def numbers (a b : Ty) : B (Option Ty) := do
  let some a ← number a | return none
  let some b ← number b | return none
  match a, b with
  | .var _, .var _ => let _ ← unify a b; return some a
  | .var _, _ => let _ ← unify a b; return some b
  | _, .var _ => let _ ← unify b a; return some a
  | _, _ => return some (if a == .logicInt || b == .logicInt then .logicInt else a)

/-- A value where a logical type is expected stands for its model
(`types.logical.model.structural`): an unsigned integer is a `Nat`, any
integer and a `Nat` an `Int`, and a `bool` a proposition; a `char` is a
`Nat` (`text.char`). -/
def byModel : Ty → Ty → Bool
  | .int s, .nat => !signed s
  | .char, .nat | .char, .logicInt => true
  | .int _, .logicInt | .nat, .logicInt | .bool, .prop => true
  | _, _ => false

/-- `<S<A..> as Model>::M` for a runtime struct or enum `S` whose model is
structural (`types.logical.model.structural`, RFC 0044 T6): `S`'s key and
arguments. -/
def modelView (t : Ty) : B (Option (String × List Ty × View)) := do
  let w := (← read).w
  match ← shallow (← resolvedType t) with
  -- likewise `Snap<S<A..>>`, `S`'s parts at their snapshots
  | .snap r =>
    match ← shallow r with
    | .adt k ts =>
      match w.adts[k]? with
      | some a => return if hasClass w a.file a.node "Logical" then none else some (k, ts, .snap)
      | none => return none
    | _ => return none
  | .assoc key _ [r] =>
    if w.lang.get? "model" != some key then return none
    match ← shallow r with
    | .adt k ts =>
      match w.adts[k]? with
      | some a => return if hasClass w a.file a.node "Logical" then none else some (k, ts, .model)
      | none => return none
    | _ => return none
  | _ => return none

/-- In logical code, whether a value of type `found` may stand where a value
of `expected` is: a runtime value stands for its model, part by part in a
tuple. Two logical parameters or structural models with different
declarations already have distinct types. Other unresolved projections
may still require checking during elaboration. -/
partial def standsFor (found expected : Ty) : B Bool := do
  let found ← shallow found
  let expected ← shallow expected
  match found, expected with
  | .tuple xs, .tuple ys =>
    if xs.length != ys.length then return false
    let mut ok := true
    for (x, y) in xs.zip ys do
      if !ok then break
      let (x', y') := (← shallow x, ← shallow y)
      ok := byModel x' y' || (← numbersKnown x y) || (← unify x y) || (← standsFor x y)
    return ok
  | .adt k _, _ =>
    let w := (← read).w
    -- the model of a slice or an array where one is compared,
    -- `model!(slice) === model!(vec)`
    let sequence := match expected with | .array .. | .slice _ => true | _ => false
    if sequence && w.lang.get? "list" == some k then
      let some model := w.lang.get? "model" | return false
      return ← unify found (← resolvedType (.assoc model "M" [expected]))
    return (w.adts[k]?).any fun a => !hasClass w a.file a.node "Logical"
  | .param i, .param j =>
    let sc ← scope
    let logical := genericLogical (← read).w sc.file
    return i == j || !((sc.generics[i]?).any logical && (sc.generics[j]?).any logical)
  | .assoc key _ [.param _], .snap (.param _) =>
    -- An abstract model may omit data in the snapshot. Other
    -- associated outputs may still be resolved by elaboration.
    return (← read).w.lang.get? "model" != some key
  | .assoc .., .assoc .. =>
    match ← modelView found, ← modelView expected with
    | some (i, _, .model), some (j, _, .model) => return i == j
    | _, _ => return true
  | .array .., _ | .slice _, _ | .param _, _ | .assoc .., _ => return true
  | _, _ => return false

/-- A runtime value whose model is not computed here yet: a struct, enum,
array, slice or parameter (as `standsFor` takes them). -/
def modelPending (t : Ty) : B Bool := do
  match t with
  | .adt k _ =>
    let w := (← read).w
    return (w.adts[k]?).any fun a => !hasClass w a.file a.node "Logical"
  | .array .. | .slice _ | .param _ | .assoc .. => return true
  | _ => return false

/-- A value where its own model is expected, `x : T` at `<T as Model>::M`,
stands for it (`types.logical.model`). -/
def ownModel (found e : Ty) : B Bool := do
  match ← shallow e with
  | .assoc key _ [r] => if (← read).w.lang.get? "model" == some key then unify found r else return false
  | _ => return false

/-- Whether `e` is written as a name: a place, or `model!` or `final!` of
one. -/
partial def writtenName (e : Nat) : B Bool := do
  let f ← file
  match f.kind e with
  | "PathExpr" | "ModelExpr" | "FinalExpr" => return true
  | "FieldExpr" | "IndexExpr" | "DerefExpr" | "ParenExpr" | "WithPerms" | "ByExpr" =>
    if (← get).steps.contains e then return true
    match (f.nodes e)[0]? with
    | some i => writtenName i
    | none => return false
  | _ => return false

/-- A handle in logical code is the value that it leads to, whose address is
not seen (`types.static`). -/
def inLogic (t : Ty) : B Ty := do
  if !(← get).logic then return t
  let mut t ← shallow t
  for _ in [0:64] do
    let .static u := t | break
    t ← shallow u
  return t

/-- What an expression is found to be, against what it is expected to be
(`P0200`). An expression that does not return agrees with any. -/
partial def expect (n : Nat) (found : Ty) (exp : Option Ty) : B Unit := do
  let some e := exp | return
  -- a projection known here is its value, as `<u32 as Model>::M` is `Nat`
  -- (`types.logical.model.replace`)
  let e ← inLogic (← resolvedType e)
  let found ← inLogic (← resolvedType found)
  if erasedHandle (← read).w e then
    if let .adt key [_] ← shallow found then
      if (← read).w.lang["macros.expr"]? == some key then return
  -- in logical code a runtime value is its model: where an unknown type is
  -- expected, as a generic parameter's, it is the model's
  -- (`types.logical.model.structural`)
  let unknownVar ← match ← shallow e with
    | .var i => pure ((← get).vkinds[i]! == .any)
    | _ => pure false
  let found ← if (← get).logic && unknownVar then
      match ← shallow found with
      | .int _ | .char => pure ((← number found).getD found)
      | _ => pure found
    else pure found
  if (← shallow found) == .never then return
  if byModel (← shallow found) (← shallow e) then return
  let logic := (← get).logic
  if logic && (← numbersKnown found e) then return
  -- an `Int` where a `Nat` is expected converts through std's `to_nat`,
  -- whose proof is left to search (issues/narrowing-conversions.md)
  if logic && (← intAtNat found e) && (← read).w.lang.contains "int.to_nat" then return
  if (← unify found e) then return
  if (← ownModel found e) then return
  if logic && (← standsFor found e) then
    -- what is written decides what is captured: a plain name is the model,
    -- also where a snapshot is expected (`logic.capture.written`)
    if let .snap _ := ← shallow e then
      let plain := match ← shallow found with
        | .snap _ | .var _ | .error | .unknown => false
        | _ => true
      if plain && (← writtenName n) then report "P0200" n
    return
  report "P0200" n

/-- Check logical code. -/
def logical {α : Type} (k : B α) : B α := do
  let was := (← get).logic
  modify fun s => { s with logic := true }
  let a ← k
  modify fun s => { s with logic := was }
  return a

/-- A runtime value's model where an operand of logical code stands: an
integer's or a `char`'s number; a parameter's or a projection's
`<T as Model>::M` outside a logic function, whose own parameters are
logical types already (`types.logical.model`). -/
def scalarModel (t : Ty) : B Ty := do
  let t ← shallow t
  let w := (← read).w
  let some model := w.lang.get? "model" | return t
  let project := do return (← resolvedType (.assoc model "M" [t]))
  match t with
  | .int _ | .char => return (← number t).getD t
  | .param _ => if (← read).sig.logic then return t else project
  | .assoc key .. => if key == model then return t else project
  | _ => return t

/-- The member of a logical operator trait that its operator calls. -/
def logicOperatorMember : String → Option String
  | "logic.partial_equiv" => some "equiv"
  | "logic.sum" => some "sum"
  | "logic.difference" => some "difference"
  | "logic.product" => some "product"
  | "logic.quotient" => some "quotient"
  | "logic.remainder" => some "remainder"
  | "logic.intersection" => some "intersection"
  | "logic.union" => some "unite"
  | "logic.symmetric_difference" => some "symmetric_difference"
  | "logic.shift_left" => some "shift_left"
  | "logic.shift_right" => some "shift_right"
  | "logic.complement" => some "complement"
  | "logic.negation" => some "negation"
  | _ => none

/-- A call of the member that the operator calls, of the operator trait
that is the language item `item`, on operands of these types, each its
model (`ops.trait.logic`); none when the standard library does not
declare the trait. The member is found by its declared name:
`PartialEquiv` also declares its laws (`gen.std.logical.laws`), which no
operator calls. -/
def logicMember (n : Nat) (item : String) (operands : List Ty) : B (Option Ty) := do
  let w := (← read).w
  let some key := w.lang.get? item | return none
  let some members := w.traitMembers[key]? | return none
  let some member := logicOperatorMember item | return none
  let some fid := members.find? (fun fid => w.fns[fid]!.name == member) | return none
  let f := w.fns[fid]!
  if f.params.size != operands.length then return none
  let vs ← f.generics.mapM fun _ => fresh
  for (i, t, p) in (List.range operands.length).zip (operands.zip f.params.toList) do
    let t ← scalarModel t
    -- `Self`, then the trait's parameters, `Rhs`
    if let some v := vs[i]? then let _ ← unify v t
    let _ ← unify (p.ty.subst vs) t
  modify fun st => { st with calls := (n, f) :: st.calls, requirements := st.requirements.push (n, f, vs) }
  return some (f.ret.subst vs)

/-- Fresh variables for the generic parameters of a declaration. -/
def instantiate (gens : Array Generic) : B (Array Ty) :=
  gens.mapM fun _ => fresh

/-- Whether the logic holds a value of `t` only as a `t`: a logical type, or
a run-time struct or enum with a structural model whose arguments are all
such types, as `Option<Nat>` is. -/
partial def heldAsItself (t : Ty) : B Bool := do
  let t ← shallow t
  if (← snapTy t) == t then return true
  let .adt _ ts := t | return false
  if ts.isEmpty then return false
  for a in ts do
    if !(← heldAsItself a) then return false
  let w := (← read).w
  let some model := w.lang.get? "model" | return false
  let some m := modelMember w model | return false
  return (← modelView (.assoc model m [t])).isSome

/-- The arguments of struct or enum `key` built or matched where `exp` is
expected: those of its structural model if `exp` is one, with the view;
those of `exp` itself if it is that type and they are known; fresh ones
otherwise. An argument with run-time values is fresh too: the logic may hold
its model there. -/
def adtArguments (key : String) (gens : Array Generic) (exp : Option Ty) : B (Array Ty × Option View) := do
  if let some e := exp then
    if let some (k, ts, v) ← modelView e then
      if k == key then return (ts.toArray, some v)
    if let .adt k ts ← shallow e then
      if k == key then
        return (← ts.toArray.mapM fun t => do
          if ← heldAsItself t then return t else fresh, none)
  return (← instantiate gens, none)

/-- A part of a struct or enum as read in its structural model or its
snapshot: the part's model or snapshot; as it is outside either. -/
def partModel (view : Option View) (t : Ty) : B Ty := do
  let w := (← read).w
  match view with
  | none => return t
  | some .snap => snapTy t
  | some .model =>
    match w.lang.get? "model" with
    | some model => match modelMember w model with
      | some m => resolvedType (.assoc model m [t])
      | none => return t
    | none => return t

/-- What a constructor expects in logical code: the structural model or the
struct or enum its value must have there; nothing otherwise. -/
def modelExpected (exp : Option Ty) : B (Option Ty) := do
  let some e := exp | return none
  if !(← get).logic then return none
  if (← modelView e).isSome then return some e
  return match ← shallow e with
    | .adt .. => some e
    | _ => none

/-- The mode and the type of a parameter or an entry of a function pointer
type. -/
def lentMode : Ty → Mode × Ty
  | .lent t true => (.mut, t)
  | .lent t false => (.shr, t)
  | t => (.val, t)

/-- The entries of the `gives`, or of the `needs`, of a function pointer
type with the list `ps`. -/
def entriesOf (ps : List Ty) (gives : Bool) : List Ty :=
  ps.filterMap fun | .entry t g => if g == gives then some t else none | _ => none

/-- Whether a parameter occurs in an ordinary parameter's type, outside any
associated type (`fn.contract.determined`). -/
partial def occurs (i : Nat) : Ty → Bool
  | .param j => i == j
  | .tuple ts | .adt _ ts | .hidden ts _ | .trait _ ts | .opaqueTy _ _ ts => ts.any (occurs i)
  | .slice e | .ptr e | .static e | .snap e | .hiddenValue e | .lent e _ | .entry e _ => occurs i e
  | .array a b | .arrow a b | .equal a b => occurs i a || occurs i b
  | .any bs b | .fnPtr bs b _ => bs.any (occurs i) || occurs i b
  | _ => false

/-- Align written arguments with declaration order for both default
selection and checking. A missing label never supplies evidence. -/
def contractSlots (f df : SFile) (n : Nat) (entries : Array Nat) :
    Option (Array (Option Nat)) := do
  if let some list := f.child n "Args" then
    let given := f.nodes list
    guard (given.size == entries.size)
    return given.map some
  let list ← f.child n "NamedPerms"
  let labels := entries.map fun e => (df.child e "Ident").map df.text
  let mut slots : Array (Option Nat) := entries.map fun _ => none
  for e in (f.nodes list).filter (f.kind · == "PermEntry") do
    let l ← f.child e "Ident"
    let i ← labels.findIdx? (· == some (f.text l))
    guard slots[i]!.isNone
    slots := slots.set! i ((f.nodes e)[0]?)
  return slots

/-- The entries of a clause of a contract. -/
def contractItems (f : SFile) (decl : Nat) (clause : String) : Array Nat :=
  ((f.child decl clause).map fun c => (f.nodes c).filter (f.kind · == "ContractItem")).getD #[]

/-- Whether a function pointer type cannot say the contract of `s`: an entry
has a condition, or mentions a parameter or a `needs` entry, which have no
names there (`fn.pointer.from`). -/
def unsaidContract (w : World) (s : FnSig) : Bool :=
  let f := w.files[s.file]!.src
  let entries := contractItems f s.node "Needs" ++ contractItems f s.node "Gives"
  let named := s.params.map (·.decl) ++ entries.filterMap (f.child · "Ident")
  entries.any fun e =>
    (List.range (f.elems[e]!.next - e)).any fun i =>
      match w.files[s.file]!.names[e + i]? with
      | some (.loc d _) => named.contains d
      | _ => false

/-- A passed permission can determine an otherwise explicit parameter.
The permission found for an omitted entry cannot. -/
def contractInput (n : Nat) (s : FnSig) (sc : TyScope) (i : Nat) : B Bool := do
  let cx ← read
  let some (call, wrapper) := cx.contractCall | return false
  if call != n then return false
  let f ← file
  let df := cx.w.files[s.file]!.src
  let some needs := df.child s.node "Needs" | return false
  let entries := (df.nodes needs).filter (df.kind · == "ContractItem")
  let some slots := contractSlots f df wrapper entries | return false
  for (entry, slot) in entries.toList.zip slots.toList do
    let some g := slot | continue
    if f.kind g == "Hole" || (proofAnnotation df entry).isSome then continue
    let some written := (df.child entry "RefType").orElse (fun _ => df.child entry "PathType") | continue
    if occurs i (modeTy cx.w sc written).2 then return true
  return false

/-- Result context and later uses constrain the same variables as ordinary
arguments. Check for an unfixed contract argument after defaults, without
looking for a permission in the caller's scope (fn.contract.determined). -/
def callDefaults (n : Nat) (s : FnSig) (vs : Array Ty) (start : Nat) (written : Bool) :
    B (Array Ty) := do
  let cx ← read
  let sc : TyScope := {file := s.file, generics := s.generics, selfTy := s.owner, traitContext := s.traitContext}
  for i in [start:s.writtenGenerics] do
    let g := s.generics[i]!
    let input := s.params.any (fun p => occurs i p.ty) || s.writtenReceiver.any (occurs i)
    if input && g.default.isNone then continue
    if g.inContract && !input && !written && occurs i s.ret && !(← contractInput n s sc i) then
      modify fun st => { st with contractResults := st.contractResults.push (vs[i]!, n) }
    if g.kind == .logical then continue
    let read := if g.kind == .const then constArg cx.w sc else (readTy cx.w sc ·)
    let default := g.default.map fun d => (read d).subst vs
    modify fun st => { st with callDefaults := st.callDefaults.push (vs[i]!, default, n) }
  return vs

/-- The generic arguments of a use of `s` at `n`: those `written`, and fresh
ones, or defaults, for the rest. -/
def genericArguments (n : Nat) (s : FnSig) (written : Option Nat) : B (Array Ty) := do
  let mut vs ← instantiate s.generics
  let f ← file
  let cx ← read
  let own := (genericsIn cx.w.files[s.file]!.src s.node).size
  -- the binders of the function's `Some` parameters come after its own,
  -- and no call names them (`gen.some.param`)
  let offset := s.writtenGenerics - own
  let some written := written | return ← callDefaults n s vs offset false
  let given := f.nodes written
  -- no list writes the types of closures, which come last
  let closures := (s.generics.toList.reverse.takeWhile (isClosureGeneric ·.name)).length
  let own := own - closures
  -- a logic call's list may stop early, the rest found from its proof
  -- arguments (`logic.call.infer`)
  let missingDefault := !s.logic &&
    (s.generics.extract (offset + min given.size own) (offset + own)).any (·.default.isNone)
  if given.size > own || (given.size < own && missingDefault) then report "P0201" written
  for i in [:min given.size own] do
    let g := given[i]!
    if s.generics[offset+i]!.kind == .const then
      for (code,pos) in countErrors cx.w cx.fi g (some (← scope)) do report code pos
      vs := vs.set! (offset+i) (constArg cx.w (← scope) g)
    else if s.generics[offset+i]!.kind == .type then
      if !isType (f.kind g) then
        report "P0209" g
        vs := vs.set! (offset+i) .error
      else
        for (code,pos) in typeErrors cx.w cx.fi g (some (← scope)) do report code pos
        let t := readTy cx.w (← scope) g
        applies g t
        vs := vs.set! (offset+i) t
  callDefaults n s vs (offset + min given.size own) true

/-- Explicit arguments on a function/method name bind that declaration's own
parameters. Enclosing implementation parameters still come from its receiver.
The CST attaches these arguments directly to the final path segment. -/
def writtenCallArgs (f : SFile) (n : Nat) : Option Nat :=
  if f.kind n == "MethodCall" then f.child n "GenericArgs"
  else ((f.nodes n)[0]?.bind fun callee =>
      if f.kind callee == "QualifiedExpr" then f.child callee "GenericArgs"
      else ((f.nodes callee).filter (f.kind · == "PathSeg")).back?.bind (f.child · "GenericArgs"))

def callTypes (n : Nat) (s : FnSig) : B (Array Ty) := do
  genericArguments n s (writtenCallArgs (← file) n)

/-- Neither a primitive type nor its built-in operations take generic
arguments: none may be written on any part of the path. -/
def checkBuiltinArgs (n : Nat) : B Unit := do
  let f ← file
  let written := if f.kind n == "MethodCall" then f.child n "GenericArgs"
    else (f.nodes n)[0]?.bind fun callee => (segments f callee).2
  if let some written := written then report "P0201" written

/-- How many arguments a closure takes. -/
def closureArity (f : SFile) (n : Nat) : Nat :=
  match f.child n "Params" with
  | some ps => (f.nodes ps).foldl (fun k p => if f.kind p == "ClosureParam" then k + 1 else k) 0
  | none => 0

/-- The entries that a run-time closure's `needs` lists, each a type by
value or in a mode, and about no value: not a fact, a parameter or a local of
the body around the closure (`fn.closure.needs`, `fn.closure.needs.about`).
The name of an entry is a local of the closure's body. -/
def closureNeeds (n : Nat) : B Unit := do
  let f ← file
  let w := (← read).w
  let some needs := f.child n "Needs" | return
  let isKey (decl : Nat) : Bool := (List.range decl).any fun k =>
    f.kind k == "UsingKey" && decl < f.elems[k]!.next
  for item in f.nodes needs do
    if f.kind item != "ContractItem" then continue
    let some written := (f.nodes item).find? (fun c => isType (f.kind c)) | continue
    if f.has item "If" || (proofAnnotation f item).isSome then
      report "P0200" item
      continue
    let tokens := (List.range (f.elems[written]!.next - written)).map (· + written)
    let value ← tokens.findM? fun t => do
      match ← nameOf t with
      | .loc decl kind => return ["let", "param", "held"].contains kind && !isKey decl
      | _ => return false
    if let some t := value then
      report "P0200" t
      continue
    let path := if f.kind written == "RefType" then (f.nodes written)[0]! else written
    let (mode, ty) := modeTy w (← scope) written
    if ty == .error then continue
    let name := f.child item "Ident"
    modify fun st => { st with closureNeeds := st.closureNeeds.push (path, ty, name) }
    record path ty
    if let some name := name then
      let l : Local := { ty, mode, mutable := f.has item "Mut" || mode == .mut, origin := .permission }
      modify fun st => { st with locals := st.locals.insert name l }

/-- Whether no closure has a type. A closure has none of its own here. -/
def neverAClosure : Ty → Bool
  | .int _ | .float _ | .bool | .char | .str | .tuple _ | .array .. | .slice _ | .adt .. => true
  | _ => false

/-- The tokens of an operator between the parts of an expression. -/
def operator (f : SFile) (n : Nat) : String := Id.run do
  let mut out := ""
  let mut seen := false
  for c in f.children n do
    if f.isToken c then
      if seen then out := out ++ f.text c
    else
      if seen && out != "" then break
      seen := true
  return out

/-- Whether only `using` calls the function `name` of the trait `key`: those
of the scope traits and of `Period` (`ops.using.only`, `ops.using.period.only`). -/
def onlyUsing (w : World) (key : String) (name : String) : Bool :=
  let among (items : List String) := items.any (isLang w (.item key))
  (["enter", "exit"].contains name && among ["scope", "scope_mut", "during", "during_mut"]) ||
    (["begin", "end"].contains name && among ["period"])

def blockLike : List String := ["IfExpr", "MatchExpr", "WhileExpr", "LoopExpr", "ForExpr", "UsingExpr", "TryBlockExpr", "AsmExpr", "Block"]

/-- The struct, enum or union a type is, with its arguments. -/
def adtOf (t : Ty) : B (Option (Adt × List Ty)) := do
  match ← shallow t with
  | .adt k as => return ((← read).w.adts[k]?).map (·, as)
  | _ => return none

def isPatternKind (k : String) : Bool :=
  ["WildPat", "MacroPat", "IdentPat", "LitPat", "RefPat", "TuplePat", "PathPat",
   "TupleStructPat", "StructPat", "RestPat", "WitnessPat", "BindPat", "OrPat",
   "RangePat", "SlicePat", "ParenPat"].contains k

/-- The first segment's and the last segment's tokens of a path. -/
def pathToks (f : SFile) (n : Nat) : Array Nat := (segments f n).1

/-- Which quote binds a local? Stop at the innermost splice: its
header and patterns belong to the computation, even within a quote. -/
def enclosingQuote (f : SFile) (start atNode : Nat) : Option Nat := Id.run do
  let mut owner := none
  for j in [start:atNode] do
    if f.elems[j]!.next > atNode then
      if f.kind j == "Splice" then owner := none
      if f.kind j == "TemplateExpr" then owner := some j
  return owner

/-- A local may pass through fill branches within the same quote.
The braces of a fill create an implicit template, with no opening
backquote. An explicit quote does not inherit another quote's locals. -/
def inheritedLocal (f : SFile) (start decl useAt : Nat) : Bool := Id.run do
  let some owner := enclosingQuote f start decl | return false
  if f.elems[owner]!.next ≤ useAt then return false
  for j in [owner + 1:useAt] do
    if f.elems[j]!.next > useAt && f.kind j == "TemplateExpr" &&
        f.has j "TemplateOpen" then return false
  return true

partial def runtimeRead (tf : TFile) (start n : Nat) : Option Nat := Id.run do
  let f := tf.src
  if f.kind n == "TemplateExpr" then return none
  if f.kind n == "PathExpr" then
    if let some name := (pathToks f n).back? then
      if let some (.loc decl _) := tf.names[name]? then
        if (enclosingQuote f start decl).isSome then return some name
  for child in f.nodes n do
    if let some bad := runtimeRead tf start child then return some bad
  return none

/-- A call argument doesn't tell the parser which category of
template to read. Result branches inherit the written return type. -/
partial def quotePosition (tf : TFile) (stated : Array Nat) (n : Nat) (expected : Bool) : Option Nat := Id.run do
  let f := tf.src
  let kind := f.kind n
  if kind == "TemplateExpr" then return if expected then none else some n
  let nodes := f.nodes n
  for c in nodes do
    let direct := match kind with
      | "Block" => expected && nodes.back? == some c
      | "ExprStmt" => expected && !f.has n "Semi"
      | "IfExpr" => expected && ["Block", "IfExpr"].contains (f.kind c)
      | "MatchExpr" => expected && f.kind c == "MatchArm"
      | "MatchArm" => expected && nodes.back? == some c
      | "ParenExpr" => expected
      | "LetStmt" => f.has n "Colon"
      | "ReturnExpr" => true
      | "AssignExpr" => Id.run do
          unless nodes.back? == some c do return false
          let some lhs := nodes[0]? | return false
          unless f.kind lhs == "PathExpr" do return false
          let some name := (pathToks f lhs).back? | return false
          let some (.loc decl _) := tf.names[name]? | return false
          return stated.contains decl
      | _ => false
    if let some bad := quotePosition tf stated c direct then return some bad
  return none

def expressionIndex (w : World) (t : Ty) : Option Ty :=
  match t with
  | .adt key [x] => if w.lang["macros.expr"]? == some key then some x else none
  | _ => none

/-- A single quotation splicing only parameter names is checked at its
runtime indices. A computed splice still has expression handles in scope. -/
def fixedExpression (w : World) (s : FnSig) : Bool := Id.run do
  let f := w.files[s.file]!.src
  if f.kind s.node != "MacroItem" || (expressionIndex w s.ret).isNone ||
      macroRest f s.node || s.params.any (fun p => (expressionIndex w p.ty).isNone) then return false
  let some body := f.child s.node "Block" | return false
  let #[stmt] := f.nodes body | return false
  if f.kind stmt != "ExprStmt" || f.has stmt "Semi" || !f.has stmt "TemplateExpr" then return false
  for i in [stmt:f.elems[stmt]!.next] do
    if f.kind i == "Splice" && !f.has i "PathExpr" then return false
  return true

/-- A bang call supplies the expressions represented by handles. The
caller checks options separately, and repeats the final parameter once
per variadic argument. The macro body always has its original signature. -/
def bangSignature (w : World) (s : FnSig) (rest : Bool) : FnSig :=
  let index := fun t => (expressionIndex w t).getD .unknown
  let last := s.params.back?.map (·.decl)
  let params := s.params.map fun p =>
    if rest && last == some p.decl then
      let ty := match p.ty with
        | .adt key [x] =>
          if w.lang["macros.const_array"]? != some key then .unknown
          else if macroScalar x then x else index x
        | _ => .unknown
      { p with ty }
    else if macroConstant p.ty then p else { p with ty := index p.ty }
  { s with params, ret := index ((macroSuccess w s.ret).getD s.ret) }

/-- Whether the values of a type can be written out in full
(`types.class.literal`); `none` where that is not known here, as for a type
parameter. -/
partial def literalType (w : World) : Ty → Option Bool
  | .int _ | .float _ | .bool | .char => some true
  | .tuple parts => all parts
  | .array elem _ => literalType w elem
  | .adt key args => do
    let a ← w.adts[key]?
    if !hasClass w a.file a.node "Literal" then return false
    all ((a.fields.toList.map (·.ty) ++ a.variants.toList.flatMap (·.2)).map
      (·.subst args.toArray))
  | .param _ | .assoc .. | .unknown | .error | .var _ => none
  | _ => some false
where
  all (parts : List Ty) : Option Bool :=
    parts.foldlM (fun ok t => (literalType w t).map (ok && ·)) true

/-- Resolve the standard statement handle in the defining scope.
In foundation it is an alias for one particular fragment category. -/
def statementType (w : World) : Option Ty := do
  let key ← w.lang["macros.stmts"]?
  if w.kinds[key]? == some "StructItem" then return .adt key []
  let (fi, decl) ← w.locate key
  let f := w.files[fi]!.src
  let body ← f.child decl "PathType"
  let ty := readTy w { file := fi, generics := #[], selfTy := none } body
  let .adt family [_] := ty | none
  guard (w.lang["macros.fragments"]? == some family)
  return ty

/-- A helper is private to evaluation even if only a parameter carries
code. -/
partial def containsCode (w : World) : Ty → Bool
  | .tuple ts => ts.any (containsCode w)
  | .adt key [] => w.lang["macros.name"]? == some key || w.lang["macros.error"]? == some key ||
      w.lang["macros.stmts"]? == some key || w.lang["macros.field"]? == some key ||
      w.lang["macros.trait"]? == some key ||
      w.lang["macros.type"]? == some key
  | t@(.adt key [_, _]) => w.lang["macros.impl"]? == some key || (macroSuccess w t).isSome
  | .adt key [x] => w.lang["macros.expr"]? == some key || w.lang["macros.var"]? == some key ||
      w.lang["macros.some"]? == some key || w.lang["macros.struct"]? == some key ||
      w.lang["macros.decl"]? == some key || w.lang["macros.enum"]? == some key ||
      w.lang["macros.impl"]? == some key ||
      (w.lang["macros.fragments"]? == some key && statementType w == some (.adt key [x])) ||
      (w.lang["macros.const_array"]? == some key &&
        (macroScalar x || (expressionIndex w x).isSome ||
          (w.lang["macros.trait"]?).any (fun k => x == .adt k [])))
  | _ => false

def computesCode (w : World) (s : FnSig) : Bool :=
  containsCode w s.ret || s.params.any (fun p => containsCode w p.ty)

/-- A direct implementation has no computation to check additional
subject bounds. Methods with spliced parameters or bodies are computed. -/
private def directProducer (f : SFile) (decl : Nat) : Bool := Id.run do
  let some body := f.child decl "Block" | return false
  let some tail := (f.nodes body).back? | return false
  unless f.kind tail == "ExprStmt" && !f.has tail "Semi" && f.has tail "TemplateExpr" do
    return false
  for i in [body:f.elems[body]!.next] do
    if f.kind i != "ImplItem" then continue
    let some members := f.child i "ItemList" | continue
    let #[method] := f.nodes members | continue
    if let some ps := f.child method "Params" then
      if (f.nodes ps).any (fun p => f.has p "Splice") then return false
    if let some block := f.child method "Block" then
      for j in [block:f.elems[block]!.next] do
        if f.kind j == "Splice" &&
            !((List.range j).reverse.find? (fun k => f.elems[k]!.next > j)).any
              (fun parent => f.kind parent == "FieldExpr") then return false
  return true

/-- A derive takes a view of its subject. The view can be restricted to
one shape or accept either shape. The output predicate is separate from
the bounds explicitly required of the subject. -/
def deriveProducer (w : World) (s : FnSig) : Bool := Id.run do
  let some output := s.outputTrait | return false
  let #[g] := s.generics | return false
  let #[p] := s.params | return false
  let .adt k [.param 0] := p.ty | return false
  let f := w.files[s.file]!.src
  let view := ["macros.decl", "macros.enum", "macros.struct"].any fun key => w.lang[key]? == some k
  if directProducer f s.node then
    let ordinary := g.boundNodes.filter fun b =>
      !((f.child b "PathType").bind (fun path => (segments f path).1.back?)).any fun tok =>
        match w.files[s.file]!.names[tok]? with
        | some (.builtin _ "DerivedModel") | some (.planned _ "DerivedModel") => true
        | _ => false
    unless ordinary.isEmpty || (ordinary.size == 1 && genericMaybeLinear w.files[s.file]! g) do
      return false
  return view && p.mode == .val && !p.mutable &&
    g.kind == .type && g.default.isNone &&
    !f.has s.node "WhereClause" && !macroRest f s.node &&
    output.receiver == .param 0 && output.arguments.isEmpty

/-- Check both paths by identity before an implementation template can
be selected. A nested implementation is never a method operand. -/
private def implementationHead (tf : TFile) (s : FnSig) (n : Nat) : Bool := Id.run do
  let some out := s.outputTrait | return false
  let f := tf.src
  unless f.has n "For" && !f.has n "WhereClause" do return false
  -- The producer may splice a checked sequence of generic parameters.
  -- Written binders would change the identity of the subject.
  if let some gs := f.child n "Generics" then
    let #[hole] := f.nodes gs | return false
    unless f.kind hole == "Splice" do return false
  let #[interface, subject] := (f.nodes n).filter (fun c => isType (f.kind c)) | return false
  let bare := fun path => Id.run do
    let (ns, args) := segments f path
    if args.isSome || f.has path "ValueArgs" then return none
    return ns.back?.bind (tf.names[·]?)
  return bare interface == some (.item out.key) &&
    bare subject == some (.loc s.generics[0]!.decl "generic")

/-- Check control targets and the boundary between a template and
its code parameters before checking ordinary expressions in the template.
A name in a splice belongs to macro code. Look at declaration identities
so a template-local binder may shadow a parameter. -/
partial def templateError (w : World) (tf : TFile) (s : FnSig) (root n : Nat)
    (insideFn loop : Bool) : Option (String × Nat) := Id.run do
  let f := tf.src
  let kind := f.kind n
  if kind == "Splice" then return (runtimeRead tf s.node n).map ("P0271", ·)
  if kind == "ImplItem" &&
      (n != root || !implementationHead tf s n) then return some ("P0271", n)
  if ["MacroItem", "DeriveItem", "DeriveArgs"].contains kind ||
      (kind == "Attr" && (f.child n "Ident").any (fun i => f.text i == "wrap")) then
    return some ("P0271", n)
  if !insideFn && ["ReturnExpr", "TryExpr"].contains kind then return some ("P0273", n)
  if !loop && ["BreakExpr", "ContinueExpr"].contains kind then return some ("P0273", n)
  if kind == "PathExpr" then
    if let some name := (pathToks f n).back? then
      if let some (.item key) := tf.names[name]? then
        if let some i := w.fnOf[key]? then
          if computesCode w w.fns[i]! then return some ("P0271", name)
      if let some (.loc decl _) := tf.names[name]? then
        -- A type parameter is in scope as a constructor in a quoted
        -- implementation. It is not a runtime read of a macro argument.
        let subject := f.kind root == "ImplItem" && s.generics.any (·.decl == decl)
        if !subject && (s.params.any (·.decl == decl) ||
            (decl < root && !inheritedLocal f s.node decl n)) then
          return some ("P0271", name)
  let nested := ["ClosureExpr", "FnItem"].contains kind
  let localLoop := ["LoopExpr", "WhileExpr", "ForExpr"].contains kind
  for child in f.nodes n do
    let inLoop := !nested && (loop || (localLoop && f.kind child == "Block"))
    if let some e := templateError w tf s root child (insideFn || nested) inLoop then return some e
  return none

/-- A static field requirement binds one type. The subject is the
outer type, the field type is the binder, and its trait obligations
are discharged only when a concrete field is selected. -/
structure FieldEvidence where
  subject : Ty
  copy : Bool
  discard : Bool
  traits : List String

def fieldEvidence (w : World) (target : Ty) : Option FieldEvidence := do
  let .adt k [.any [.hidden entries flags] (.adt field [subject, .bound 0 0])] := target | none
  guard (w.lang["macros.some"]? == some k && w.lang["macros.field_of"]? == some field)
  let traits ← entries.mapM fun
    | .trait key [] => some key
    | _ => none
  guard (!traits.isEmpty || flags &&& hiddenCopy != 0)
  guard (flags &&& hiddenLogical == 0)
  return { subject, copy := flags &&& hiddenCopy != 0, discard := flags &&& hiddenLinear == 0, traits }

def expressionWitness (w : World) : Ty → Bool
  | .adt marker [.any [.hidden entries flags] (.adt key [.bound 0 0])] =>
    w.lang["macros.some"]? == some marker && w.lang["macros.expr"]? == some key &&
      flags &&& hiddenLogical == 0 && (!entries.isEmpty || flags &&& hiddenCopy != 0) &&
      entries.all (fun e => match e with
        | .trait _ [] => true
        | _ => false)
  | _ => false

def computingName (w : World) (s : FnSig) (t : Ty) : Bool :=
  match t with
  | .adt key [] => w.lang["macros.name"]? == some key && computesCode w s
  | _ => false

/-! ## What the arms of a match cover

The reference model of `types/src/check/patterns.rs`: the patterns of a
`match` read as `Usefulness` reads them (`ops.match.exhaustive`,
`ops.match.unreachable`). -/

/-- What an opaque pattern becomes: it covers nothing, and is not checked. -/
def opaqueCtor : Usefulness.Ctor := .lit (2 ^ 32 - 1)

def opaquePat : Usefulness.Pat := .ctor opaqueCtor []

def intBits : String → Option Nat
  | "i8" | "u8" => some 8
  | "i16" | "u16" => some 16
  | "i32" | "u32" => some 32
  | "i64" | "u64" => some 64
  | "i128" | "u128" => some 128
  | _ => none

def isSignedInt (name : String) : Bool := name.startsWith "i"

/-- An encoded signed value: the sign bit flipped. -/
def encodeSigned (v : Int) : Nat := (v + 2 ^ 127).toNat

/-- The range of an integer type, encoded. `usize` and `isize` reach past
every literal (`ops.match.exhaustive`). -/
def intDomain (name : String) : Nat × Nat :=
  match intBits name with
  | none => (0, 2 ^ 128 - 1)
  | some bits =>
    if isSignedInt name then
      (encodeSigned (-(2 ^ (bits - 1) : Int)), encodeSigned (2 ^ (bits - 1) - 1))
    else (0, 2 ^ bits - 1)

def encodeInt (name : String) (v : Int) : Nat :=
  if isSignedInt name then encodeSigned v else v.toNat

/-- Where a constant expression of the body stands. -/
def constCx : B ConstCx := do
  let c ← read
  let owner := match (← scope).selfTy with
    | some (.adt key args) => some (.body (.item key) (.adt key args))
    | _ => none
  return { w := c.w, file := c.fi, owner }

/-- The value of a constant that a pattern names. -/
def constValue (key : String) : B (Option ConstValue) := do
  if (← read).w.kinds[key]? != some "ConstItem" then return none
  return ((← constCx).item key).toOption

/-- Check both operands even when evaluation will short circuit.
Follow each named initializer once. A runtime local, a static or a call
has no place in an expression macro's constant argument. -/
partial def macroScalarSource (w : World) (fi n : Nat) : Bool := Id.run do
  let mut pending := [(fi, n)]
  let mut seen : Std.HashSet String := {}
  while let (file, atNode) :: rest := pending do
    pending := rest
    let tf := w.files[file]!
    let f := tf.src
    match f.kind atNode with
    | "Lit" => pure ()
    | "PathExpr" =>
      let some tok := (pathToks f atNode).back? | return false
      let some (.item key) := tf.names[tok]? | return false
      unless seen.contains key do
        seen := seen.insert key
        let some (owner, decl) := w.locate key | return false
        let src := w.files[owner]!.src
        if src.kind decl != "ConstItem" then return false
        let afterEq := (src.children decl).toList.dropWhile (fun c => src.kind c != "Eq")
        let some init := afterEq.find? (fun c => !src.isToken c) | return false
        pending := (owner, init) :: pending
    | "ParenExpr" | "TupleExpr" | "PrefixExpr" | "BinExpr" =>
      if f.kind atNode == "PrefixExpr" && !f.has atNode "Bang" && !f.has atNode "Minus" then return false
      if f.kind atNode == "BinExpr" &&
          !["&&", "||", "&", "|", "^", "+", "-", "*", "/", "%", "<<", ">>",
            "==", "!=", "<", "<=", ">", ">="].contains (operator f atNode) then return false
      for c in f.nodes atNode do pending := (file, c) :: pending
    | _ => return false
  return true

/-- A single value of type `t` as a constructor. -/
def valueCtor (t : Ty) (v : ConstValue) : B (Option Usefulness.Ctor) := do
  match ← shallow t, v with
  | .int name, .int n =>
    if n < 0 && !isSignedInt name then return none
    let e := encodeInt name n
    let (lo, hi) := intDomain name
    return if lo ≤ e && e ≤ hi then some (.range e e) else none
  | .char, .char c => return some (.range c c)
  | .bool, .bool b => return some (.variant (if b then 0 else 1))
  | _, _ => return none

/-- The value of a literal pattern or a range end written as a literal. -/
def literalValue (p : Nat) : B (Option ConstValue) := do
  return ((← constCx).literal p ((← file).has p "Minus")).toOption

/-- The value of a range end: a literal or a constant. -/
def endValue (f : SFile) (e : Nat) : B (Option ConstValue) := do
  match f.kind e with
  | "LitPat" => literalValue e
  | "IdentPat" | "PathPat" =>
    let some tok := ((f.children e).filter (fun c => f.kind c == "Ident")).back? | return none
    match ← nameOf tok with
    | .item key => constValue key
    | _ => return none
  | _ => return none

/-- A type as patterns see it: a runtime struct's or enum's structural
model is matched as the type is (`shapeOf`). -/
def patternTy (t : Ty) : B Ty := do
  match ← modelView t with
  | some (k, ts, _) => return .adt k ts
  | none => shallow t

/-- What the values of a type are, for usefulness, as written. -/
def ownShape (t : Ty) : B (Usefulness.Shape Ty) := do
  match ← shallow t with
  | .bool => return .variants [[], []]
  | .never => return .variants []
  | .int name => return .ints [intDomain name]
  | .char => return .ints [(0, 0xD7FF), (0xE000, 0x10FFFF)]
  | .tuple ts => return .single ts
  | .array e n => return .slice e n.count
  | .slice e => return .slice e none
  | .adt key args =>
    let some a := (← read).w.adts[key]? | return .opaque
    if a.kind == "EnumItem" || (a.kind == "UnionItem" && !a.variants.isEmpty) then
      return .variants (a.variants.toList.map fun (_, payload) =>
        payload.map (·.subst args.toArray))
    if a.kind == "UnionItem" then return .opaque
    return .single (a.fields.toList.map fun fl =>
      if fl.logical then Ty.unknown else fl.ty.subst args.toArray)
  -- a trait value holds one value, of its body (`gen.any.destructure`)
  | .any _ body => return .single [body]
  | _ => return .opaque

/-- What the values of a type are, for usefulness. A runtime struct's or
enum's structural model is matched as the type is, its parts read at
their models (RFC 0044 T6). -/
def shapeOf (t : Ty) : B (Usefulness.Shape Ty) := do
  let some (k, ts, v) ← modelView t | ownShape t
  let models (us : List Ty) : B (List Ty) :=
    us.mapM fun u => if u == .unknown then pure u else partModel (some v) u
  match ← ownShape (.adt k ts) with
  | .variants vs => return .variants (← vs.mapM models)
  | .single us => return .single (← models us)
  | sh => return sh

/-- The variant a pattern's path names. -/
def variantOf (f : SFile) (p : Nat) : B (Option (String × Nat)) := do
  let head := ((f.children p).toList.takeWhile (fun c => f.kind c != "LParen" && f.kind c != "LBrace")).filter
    (fun c => f.kind c == "Ident")
  let some tok := head.getLast? | return none
  match ← nameOf tok with
  | .variant key v => return some (key, v)
  | _ => return none

def literalId (text : String) : B Nat := do
  let lits := (← get).patternLiterals
  match lits.findIdx? (· == text) with
  | some i => return i
  | none =>
    modify fun s => { s with patternLiterals := lits.push text }
    return lits.size

def patternsIn (f : SFile) (p : Nat) : Array Nat :=
  (f.nodes p).filter (fun c => isPatternKind (f.kind c))

def isRestPart (f : SFile) (s : Nat) : Bool :=
  f.kind s == "RestPat" || (f.kind s == "BindPat" && (f.children s).any (fun c => f.kind c == "RestPat"))

mutual
/-- A pattern of a value of type `t`, as usefulness reads it; `true` with
it when the pattern is opaque. -/
partial def lowerPat (p : Nat) (t : Ty) : StateT Bool B Usefulness.Pat := do
  let f ← file
  let subs := patternsIn f p
  let reported : StateT Bool B Usefulness.Pat := do set true; return opaquePat
  match f.kind p with
  | "WildPat" | "RestPat" => return .wild
  | "MacroPat" =>
    let ctx ← read
    match placedPat ctx.w ctx.w.files[ctx.fi]! p with
    | some .wild => return .wild
    | some (.lit b) =>
      let some c ← valueCtor t (.bool b) | reported
      return .ctor c []
    | none => reported
  | "ParenPat" | "RefPat" | "WitnessPat" =>
    match subs[0]? with
    | some s => lowerPat s t
    | none => reported
  | "OrPat" => return .or (← subs.toList.mapM (lowerPat · t))
  | "BindPat" =>
    let first := subs[0]?
    let binds ← match first.bind (f.child · "Ident") with
      | some tok => do
        match ← nameOf tok with
        | .unresolved | .loc .. => pure true
        | _ => pure false
      | none => pure false
    match binds, first, subs[1]? with
    | true, _, some s => lowerPat s t
    | false, some s, _ => lowerPat s t
    | _, _, _ => reported
  | "IdentPat" =>
    if f.has p "Splice" then return .wild
    let some tok := f.child p "Ident" | reported
    match ← nameOf tok with
    | .variant .. => lowerVariant p t subs
    | .item key =>
      let c ← match ← constValue key with
        | some v => valueCtor t v
        | none => pure none
      match c with
      | some c => return .ctor c []
      | none => reported
    -- a const generic parameter, reported
    | .loc _ "generic" => reported
    | _ => return .wild
  | "LitPat" =>
    let some tok := (f.children p).find? (fun c => f.kind c != "Minus") | reported
    if f.kind tok == "Str" || f.kind tok == "Float" then
      return .ctor (.lit (← literalId (f.text tok))) []
    let c ← match ← literalValue p with
      | some v => valueCtor t v
      | none => pure none
    match c with
    | some c => return .ctor c []
    | none => reported
  | "RangePat" => lowerRange p t
  | "TuplePat" =>
    let .tuple parts ← shallow t | reported
    return .ctor .single (← positional subs parts)
  | "PathPat" | "TupleStructPat" =>
    if (← variantOf f p).isSome then lowerVariant p t subs
    else
      match ← shapeOf t with
      | .single parts => return .ctor .single (← positional subs parts)
      | _ => reported
  | "StructPat" =>
    let .adt key _ ← patternTy t | reported
    let .single parts ← shapeOf t | reported
    let some a := (← read).w.adts[key]? | reported
    let mut fields := Array.replicate parts.length Usefulness.Pat.wild
    for fp in f.nodes p do
      if f.kind fp != "FieldPat" then continue
      let some tok := f.child fp "Ident" | continue
      let some i := a.fields.findIdx? (·.name == f.text tok) | continue
      if let some sub := (f.nodes fp).find? (fun c => isPatternKind (f.kind c)) then
        fields := fields.set! i (← lowerPat sub parts[i]!)
    return .ctor .single fields.toList
  | "SlicePat" => lowerSlice t subs
  | _ => reported

/-- The parts of a tuple, a tuple struct or a variant: `..` stands for the
parts not written. -/
partial def positional (subs : Array Nat) (parts : List Ty) : StateT Bool B (List Usefulness.Pat) := do
  let f ← file
  let rest := subs.findIdx? (fun s => f.kind s == "RestPat")
  let written := subs.size - (if rest.isSome then 1 else 0)
  let mut out := Array.replicate parts.length Usefulness.Pat.wild
  if written > parts.length || (rest.isNone && written != parts.length) then
    set true
    return out.toList
  for (s, i) in subs.zipIdx do
    let at_ := match rest with
      | some r => if i == r then none else if i > r then some (parts.length - (subs.size - i)) else some i
      | none => some i
    let some at_ := at_ | continue
    out := out.set! at_ (← lowerPat s parts[at_]!)
  return out.toList

partial def lowerVariant (p : Nat) (t : Ty) (subs : Array Nat) : StateT Bool B Usefulness.Pat := do
  let f ← file
  let reported : StateT Bool B Usefulness.Pat := do set true; return opaquePat
  let some (_, i) ← variantOf f p | reported
  let .variants vs ← shapeOf t | reported
  let some parts := vs[i]? | reported
  return .ctor (.variant i) (← positional subs parts)

/-- `a..=b` and the other ranges (`ops.pat.range`); one that matches no
value of its type is an error. -/
partial def lowerRange (p : Nat) (t : Ty) : StateT Bool B Usefulness.Pat := do
  let f ← file
  let reported : StateT Bool B Usefulness.Pat := do set true; return opaquePat
  let ends := patternsIn f p
  let inclusive := f.has p "DotDotEq"
  let startsOpen := ((f.children p)[0]?).any f.isToken
  let (lo, hi) ← match startsOpen, ends.toList with
    | true, [h] => pure (none, some h)
    | false, [l] => pure (some l, none)
    | false, [l, h] => pure (some l, some h)
    | _, _ => return ← reported
  let .ints domain ← shapeOf t | reported
  let (min, max) := ((domain.head!).1, (domain.getLast!).2)
  let value (e : Option Nat) : B (Option (Option Nat)) := do
    let some e := e | return some none
    let some v ← endValue f e | return none
    match ← valueCtor t v with
    | some (.range v _) => return some (some v)
    | _ => return none
  let some lo ← value lo | reported
  let some hi ← value hi | reported
  let lo := lo.getD min
  let hi : Option Nat := match hi with
    | none => some max
    | some h => if inclusive then some h else if h == 0 then none else some (h - 1)
  let empty := match hi with
    | none => true
    | some hi => lo > hi || domain.all (fun (a, b) => hi < a || lo > b)
  if empty then
    report "P0242" p
    reported
  else return .ctor (.range lo (hi.getD max)) []

/-- `[p, .., q]` (`ops.pat.slice`). -/
partial def lowerSlice (t : Ty) (subs : Array Nat) : StateT Bool B Usefulness.Pat := do
  let f ← file
  let reported : StateT Bool B Usefulness.Pat := do set true; return opaquePat
  let st ← shallow t
  let elem ← match st with
    | .array e _ | .slice e => pure e
    | _ => return ← reported
  let rest := subs.findIdx? (isRestPart f)
  let parts ← (subs.filter (fun s => !isRestPart f s)).toList.mapM (lowerPat · elem)
  let len := parts.length
  if let .array _ (.number n) := st then
    if len > n || (rest.isNone && len != n) then return ← reported
  return .ctor (.slice len rest.isSome (rest.getD len)) parts
end

def usefulAfter (rows : List Usefulness.Pat) (q : Usefulness.Pat) (t : Ty) : B Bool := do
  return (← Usefulness.useful shapeOf (rows.map ([·])) [q] [t]).isSome

/-- Whether a pattern, or one of the alternatives at its top, matches
nothing the rows before it do not: P0241 at it if so. -/
def reachable (p : Nat) (pat : Usefulness.Pat) (rows : List Usefulness.Pat) (t : Ty) : B Unit := do
  let f ← file
  if !(← usefulAfter rows pat t) then
    report "P0241" p
    return
  if let (true, .or alts) := (f.kind p == "OrPat", pat) then
    let mut before := rows
    for (alt, node) in alts.zip (patternsIn f p).toList do
      if !(← usefulAfter before alt t) then report "P0241" node
      before := before ++ [alt]

/-! ## Declared propositions (`logic.prop.decl`) -/

/-- A way to prove a proposition, `Via(middle: State) => { .. }`: its name,
its witnesses and how many parts its condition has. -/
structure PropArm where
  node : Nat
  name : String
  witnesses : Array (Nat × Ty)
  parts : Nat
  deriving Inhabited

structure PropDecl where
  file : Nat
  node : Nat
  generics : Array Generic
  params : Array (Nat × Ty)
  /-- `none` for one declared with `;` (`logic.prop.opaque`) -/
  arms : Option (Array PropArm)
  deriving Inhabited

/-- The operands of the chain of `&&` that `e` is, or `e` itself. -/
partial def conjuncts (f : SFile) (e : Nat) : Array Nat :=
  if f.kind e == "BinExpr" && operator f e == "&&" then (f.nodes e).flatMap (conjuncts f) else #[e]

/-- The parts of an arm's condition (`logic.prop.decl.parts`): what the
expression that ends its block joins with `&&`. -/
def conditionParts (f : SFile) (arm : Nat) : Array Nat := Id.run do
  let some b := f.child arm "Block" | return #[]
  let some last := (f.nodes b).back? | return #[]
  let some e := (if f.kind last == "ExprStmt" then (f.nodes last)[0]? else some last) | return #[]
  return conjuncts f e

/-- The declared proposition `key`. -/
def propDecl (w : World) (key : String) : Option PropDecl := do
  let (fi, n) ← w.locate key
  let f := w.files[fi]!.src
  guard (f.kind n == "PropItem")
  let generics := genericsOf w fi n
  let sc : TyScope := { file := fi, generics, selfTy := none }
  let params := fun of => match f.child of "Params" with
    | none => #[]
    | some ps => ((f.nodes ps).filter (f.kind · == "Param")).filterMap fun p => do
      return (← f.child p "Ident", readTy w sc (← (f.nodes p).find? (fun c => isType (f.kind c))))
  let arms := ((f.nodes n).filter (f.kind · == "PropCtor")).filterMap fun arm =>
    (f.child arm "Ident").map fun name =>
      { node := arm, name := f.text name, witnesses := params arm,
        parts := (conditionParts f arm).size : PropArm }
  return { file := fi, node := n, generics, params := params n,
           arms := if f.has n "LBrace" then some arms else none }

/-- The declared proposition a path names. -/
def propNamed (path : Nat) : B (Option (String × PropDecl)) := do
  let some last := (segments (← file) path).1.back? | return none
  let .item key ← nameOf last | return none
  return (propDecl (← read).w key).map (key, ·)

/-- The arm of a declared proposition a name is. -/
def armNamed (d : RDef) : B (Option (String × PropDecl × Nat)) := do
  let .variant key i := d | return none
  return (propDecl (← read).w key).map (key, ·, i)

/-- The part of a pattern that names an arm, without the proof's name. -/
def armPattern (f : SFile) (p : Nat) : Nat :=
  if ["WitnessPat", "BindPat"].contains (f.kind p) then ((patternsIn f p)[0]?).getD p else p

/-- The arm the pattern `p` takes a proof apart by, if it does. -/
def patternArm (p : Nat) : B (Option (String × PropDecl × Nat)) := do
  let f ← file
  let head := ((f.children p).toList.takeWhile (fun c => f.kind c != "LParen" && f.kind c != "LBrace")).filter
    (fun c => f.kind c == "Ident")
  let some tok := head.getLast? | return none
  armNamed (← nameOf tok)

def takesProof (p : Nat) : B Bool := do
  return (← patternArm (armPattern (← file) p)).isSome

/-- The pattern `p` takes a proof apart at an arm with witnesses. -/
def takesWitness (p : Nat) : B Bool := do
  let some (_, of, i) ← patternArm (armPattern (← file) p) | return false
  return ((of.arms.getD #[])[i]?).any (!·.witnesses.isEmpty)

/-- The arms of a `match` on a proof (`logic.prop.match`): one for each way
the proposition is proved. -/
def checkProofArms (n : Nat) (arms : Array Nat) : B Unit := do
  let f ← file
  -- an arm of another proposition has its own error, and says nothing about
  -- which arms are left
  let named ← (arms.filterMap fun arm => (f.nodes arm).find? (fun c => isPatternKind (f.kind c))).filterMapM
    fun p => patternArm (armPattern f p)
  if named.any (·.1 != named[0]!.1) then return
  let mut seen : List Nat := []
  let mut rest := false
  for arm in arms do
    let some p := (f.nodes arm).find? (fun c => isPatternKind (f.kind c)) | continue
    let mut covered := false
    match ← patternArm (armPattern f p) with
    | some (_, _, i) =>
      if seen.contains i then covered := true
      else if !f.has arm "If" then seen := i :: seen
    | none => pure ()
    if rest || covered then report "P0241" p
    if ["WildPat", "IdentPat"].contains (f.kind p) && (← patternArm p).isNone then rest := true
  if rest then return
  let some (_, of, _) := named[0]? | return
  if (List.range ((of.arms.getD #[]).size)).any (!seen.contains ·) then report "P0214" n

/-- A `match` or `let` on a proof gives a proof (`logic.prop.match.proof`):
what stands at `at_` is a value. -/
def proofGivesValue (at_ : Nat) (t : Ty) : B Unit := do
  match ← shallow t with
  | .proof | .never | .error | .var _ => return
  | _ => report "P0232" at_

/-- The first name in `n` that is the proposition `key`. -/
partial def mention (key : String) (n : Nat) : B (Option Nat) := do
  let f ← file
  if f.isToken n then
    if f.kind n == "Ident" && (← nameOf n) == .item key then return some n else return none
  for c in f.children n do
    if let some m ← mention key c then return some m
  return none

/-- One part of a condition: the proposition is the whole of it, under
`forall` and the right of `==>`, or is not in it
(`logic.prop.decl.recursive`). -/
partial def partReferences (key : String) (e : Nat) : B Unit := do
  let f ← file
  let refused (at_ : Nat) : B Bool := do
    match ← mention key at_ with
    | some m => report "P0239" m; return true
    | none => return false
  let parts := f.nodes e
  match f.kind e with
  | "NamedCond" => if let some c := parts[0]? then partReferences key c
  | "QuantExpr" =>
    if f.has e "Exists" then let _ ← refused e
    else
      if let some ps := f.child e "Params" then
        if ← refused ps then return
      if let some b := parts.find? (fun c => f.kind c != "Params") then partReferences key b
  | "BinExpr" =>
    if operator f e == "==>" then
      if let some l := parts[0]? then
        if ← refused l then return
      if let some q := parts[1]? then partReferences key q
    else let _ ← refused e
  | k =>
    -- the self-reference: its arguments do not name the proposition
    let callee := if k == "CallExpr" then parts[0]? else if k == "PathExpr" then some e else none
    let itself ← match callee.bind (fun c => if f.kind c == "PathExpr" then (segments f c).1.back? else none) with
      | some t => pure ((← nameOf t) == .item key)
      | none => pure false
    if itself then
      if k == "CallExpr" then
        if let some a := f.child e "Args" then let _ ← refused a
    else let _ ← refused e

/-- The places an arm names the proposition itself, held to
`logic.prop.decl.recursive`. -/
def selfReferences (key : String) (arm : Nat) : B Unit := do
  let f ← file
  if let some ps := f.child arm "Params" then
    for p in (f.nodes ps).filter (f.kind · == "Param") do
      if let some m ← mention key p then report "P0239" m
  if let some b := f.child arm "Block" then
    for st in (f.nodes b).pop do
      if let some m ← mention key st then report "P0239" m
  for part in conditionParts f arm do partReferences key part

/-- The proof type written for the name `e`: a parameter's, or a `let`'s. -/
def statedProposition (e : Nat) : B (Option Nat) := do
  let f ← file
  let mut e := e
  while f.kind e == "ParenExpr" do e := (f.nodes e)[0]!
  if f.kind e != "PathExpr" then return none
  let #[tok] := (segments f e).1 | return none
  let .loc d _ ← nameOf tok | return none
  if let some t := (← get).stated[d]? then return some t
  let s := (← read).sig
  let some ps := f.child s.node "Params" | return none
  let some p := (f.nodes ps).find? (fun p => f.child p "Ident" == some d) | return none
  return (f.nodes p).find? (f.kind · == "ProofType")

/-- Whether the closure `n`, where nothing says what is expected, is a proof
of a `forall` or an implication: a function of the logic there has each
parameter written with its type, and takes no proof. -/
def proves (f : SFile) (n : Nat) : Bool :=
  f.kind n == "ClosureExpr" && match f.child n "Params" with
    | none => false
    | some ps => ((f.nodes ps).filter (f.kind · == "ClosureParam")).any fun p =>
      match (f.nodes p).find? (fun c => isType (f.kind c)) with
      | some t => f.kind t == "ProofType"
      | none => true

/-- A match can omit cases only as a direct splice in a statement
list. A match inside a call or the operand of an operator is a value. -/
def statementMatch (f : SFile) (n : Nat) : Bool := Id.run do
  let parent := fun i => (List.range i).reverse.find? fun j => f.elems[j]!.next > i
  let some hole := parent n | return false
  let some stmt := parent hole | return false
  return f.kind hole == "Splice" && f.kind stmt == "ExprStmt"

/-- Check reachability and coverage. Return true when the uncovered
cases are supplied by the empty sequence in a statement fill. -/
def checkArms (n : Nat) (subject : Ty) (arms : Array Nat) : B Bool := do
  let f ← file
  match ← shallow subject with
  -- which arms a proof has is its proposition's (`logic.prop.match`)
  | .proof => checkProofArms n arms; return false
  | .unknown | .error | .var _ | .param _ => return false
  | _ => pure ()
  let mut rows : List Usefulness.Pat := []
  for arm in arms do
    if f.kind arm != "MatchArm" then continue
    let some p := (f.nodes arm).find? (fun c => isPatternKind (f.kind c)) | continue
    let (pat, isOpaque) ← (lowerPat p subject).run false
    if !isOpaque then reachable p pat rows subject
    if !f.has arm "If" then rows := rows ++ [pat]
  if ← usefulAfter rows .wild subject then
    if f.has n "Dollar" && computesCode (← read).w (← read).sig && statementMatch f n then
      return true
    report "P0214" n
  return false

/-- Whether a declaration says `!Discard` (`types.class.discard`). -/
def adtNotDiscard (w : World) (a : Adt) : Bool :=
  let (fi,n) := w.structSpecs.getD (a.file,a.node) (a.file,a.node)
  let tf := w.files[fi]!
  let f := tf.src
  (((f.child n "Bounds").map f.nodes).getD #[]).any fun b =>
    f.kind b == "Bound" && f.has b "Bang" &&
      ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).any fun tok =>
        match tf.names[tok]? with
        | some (.builtin _ "Discard") | some (.planned _ "Discard") => true
        | _ => false

/-- Whether values of a type must be used exactly once
(`types.class.discard`). -/
partial def linearTy (t : Ty) : B Bool := do
  match ← shallow t with
  | .tuple ts => ts.anyM linearTy
  | .array e _ | .slice e => linearTy e
  | .adt key args =>
    let w := (← read).w
    let some a := w.adts[key]? | return false
    if adtNotDiscard w a then return true
    let tf := w.files[a.file]!
    for (g, u) in a.generics.toList.zip args do
      if genericMaybeLinear tf g then
        if ← linearTy u then return true
    return false
  | _ => return false

/-- Whether a trait declares its associated type `name` as `Copy`. -/
def declaresCopyPart (w : World) (owner name : String) : Bool := (w.locate owner).any fun (fi, n) =>
  let f := w.files[fi]!.src
  (((f.child n "ItemList").map f.nodes).getD #[]).any fun a =>
    f.kind a == "TypeItem" && ((f.child a "Ident").map f.text) == some name && (Queries.associatedClass w fi a).copy

/-- Whether a declaration bounds its type parameter by `Copy`. -/
def copyBound (w : World) (file : Nat) (g : Generic) : Bool :=
  let tf := w.files[file]!
  g.boundNodes.any fun b =>
    ((tf.src.child b "PathType").bind (fun p => (segments tf.src p).1.back?)).any fun tok =>
      match tf.names[tok]? with
      | some (.builtin _ "Copy") | some (.planned _ "Copy") => true
      | _ => false

/-- Whether values of a type are copied rather than moved. -/
partial def copyTy (t : Ty) : B Bool := do
  match ← shallow t with
  | .int _ | .float _ | .bool | .char | .never | .ptr _ | .static _ | .fnPtr .. => return true
  | .tuple ts => ts.allM copyTy
  | .array e _ => copyTy e
  | .adt key args =>
    let w := (← read).w
    let some a := w.adts[key]? | return false
    if !a.copy then return false
    -- a logical type holds nothing, and may contain itself directly
    if hasClass w a.file a.node "Logical" then return true
    -- where each of its parts is, at its arguments (`types.class.copy.param`)
    let parts := (a.fields.toList.filter (!·.logical)).map (·.ty) ++ a.variants.toList.flatMap (·.2)
    parts.allM fun part => do
      let part := part.subst args.toArray
      match part with
      | .assoc owner name (receiver :: _) =>
        if w.lang.get? "model" == some owner || declaresCopyPart w owner name then return true
        -- what an implementation gives is not looked up here
        return !(receiver matches .param _ | .assoc ..)
      | .nat | .logicInt | .prop | .arrow .. | .snap _ | .proof | .any .. => return true
      | _ => copyTy part
  | .assoc owner name _ => return declaresCopyPart (← read).w owner name
  | .opaqueTy key k _ => return (← opaqueSigOf key k).any (·.copy)
  | .param i =>
    let cx ← read
    let some g := (← scope).generics[i]? | return false
    return g.copyClass || copyBound cx.w (← scope).file g
  | _ => return false

/-- The mode of the borrow that `e` is, if it is one: a name bound by `&` or
`&mut`, or a call that returns by one. What a call returns by is known once
the call is checked (`refs.value`). -/
partial def borrowedMode (e : Nat) : B (Option Mode) := do
  let f ← file
  match f.kind e with
  | "ParenExpr" | "WithPerms" =>
    match (f.nodes e)[0]? with
    | some i => borrowedMode i
    | none => return none
  | "PathExpr" =>
    let #[tok] := (segments f e).1 | return none
    let .loc d _ ← nameOf tok | return none
    return ((← get).locals[d]?).bind fun l => if l.borrow then some l.mode else none
  | "CallExpr" | "MethodCall" =>
    return ((← get).resultModes[e]?).bind fun m => if m == .val then none else some m
  | _ => return none

/-- Whether `n` is `*x` for an `x` that is a borrow: the place of `x`, which
the name stands for. -/
def samePlace (n : Nat) : B Bool := do
  let f ← file
  if f.kind n != "DerefExpr" || !f.has n "Star" then return false
  match (f.nodes n)[0]? with
  | some i => return (← borrowedMode i).isSome
  | none => return false

/-- The fields a place selects from its root, outermost last; an index or a
step selects an unknown part, so the path stops before it. -/
partial def placePath (e : Nat) (acc : List String := []) : B (List String) := do
  let f ← file
  match f.kind e with
  | "FieldExpr" =>
    let acc := match (f.children e).find? (fun c => f.kind c == "Ident" || f.kind c == "Int") with
      | some tok => f.text tok :: acc
      | none => acc
    match (f.nodes e)[0]? with
    | some i => placePath i acc
    | none => return acc
  | "IndexExpr" | "DerefExpr" =>
    let acc := if ← samePlace e then acc else []
    match (f.nodes e)[0]? with
    | some i => placePath i acc
    | none => return []
  | "ParenExpr" | "WithPerms" | "ByExpr" =>
    match (f.nodes e)[0]? with
    | some i => placePath i acc
    | none => return acc
  | _ => return acc

/-- The names a pattern binds, by their tokens. -/
partial def binderToks (f : SFile) (p : Nat) : Array Nat :=
  let own := if f.kind p == "IdentPat" then (f.child p "Ident").toArray else #[]
  (f.nodes p).foldl (init := own) fun acc c =>
    if isPatternKind (f.kind c) then acc ++ binderToks f c
    else if f.kind c == "FieldPat" then
      -- `name` alone binds the field to `name`
      match (f.nodes c).find? (fun x => isPatternKind (f.kind x)) with
      | some sub => acc ++ binderToks f sub
      | none => acc ++ (f.child c "Ident").toArray
    else acc

/-- Whether a pattern moves a part that is not `Copy` out of its scrutinee
(`values.match.move`). -/
def bindsOwned (p : Nat) : B Bool := do
  let f ← file
  for tok in binderToks f p do
    if let some l := (← get).locals[tok]? then
      if l.mode == .val then
        if !(← copyTy l.ty) then return true
  return false

mutual
/-- The first linear part a pattern loses under `_` or `..`
(`ops.pat.linear`): where. -/
partial def droppedPart (p : Nat) (t : Ty) (lost : Bool) : B (Option Nat) := do
  let f ← file
  let subs := patternsIn f p
  match f.kind p with
  | "WildPat" => return if lost && (← linearTy t) then some p else none
  | "ParenPat" | "WitnessPat" =>
    match subs[0]? with
    | some s => droppedPart s t lost
    | none => return none
  | "OrPat" =>
    for s in subs do
      if let some at_ ← droppedPart s t lost then return some at_
    return none
  | "TuplePat" =>
    let .tuple parts ← shallow t | return none
    positionalDropped subs parts lost
  | "TupleStructPat" | "PathPat" =>
    match ← shapeOf t with
    | .variants vs =>
      let some (_, i) ← variantOf f p | return none
      let some parts := vs[i]? | return none
      positionalDropped subs parts (lost || (← bindsOwned p))
    | .single parts => positionalDropped subs parts lost
    | _ => return none
  | "StructPat" =>
    let .adt key _ ← patternTy t | return none
    let .single parts ← shapeOf t | return none
    let some a := (← read).w.adts[key]? | return none
    let mut named := Array.replicate parts.length false
    for fp in f.nodes p do
      if f.kind fp != "FieldPat" then continue
      let some tok := f.child fp "Ident" | continue
      let some i := a.fields.findIdx? (·.name == f.text tok) | continue
      named := named.set! i true
      if let some sub := (f.nodes fp).find? (fun c => isPatternKind (f.kind c)) then
        if let some at_ ← droppedPart sub parts[i]! lost then return some at_
    if !lost then return none
    let some rest := (f.nodes p).find? (fun c => f.kind c == "RestPat") | return none
    for (u, i) in parts.zipIdx do
      if !named[i]! then
        if ← linearTy u then return some rest
    return none
  | "SlicePat" =>
    let .array elem len ← shallow t | return none
    for s in subs do
      if f.kind s == "RestPat" then
        let written := subs.size - 1
        if len.count.any (· > written) then
          if ← linearTy elem then return some s
      else if f.kind s != "BindPat" then
        if let some at_ ← droppedPart s elem true then return some at_
    return none
  | _ => return none

partial def positionalDropped (subs : Array Nat) (parts : List Ty) (lost : Bool) : B (Option Nat) := do
  let f ← file
  let rest := subs.findIdx? (fun s => f.kind s == "RestPat")
  let written := subs.size - (if rest.isSome then 1 else 0)
  if written > parts.length || (rest.isNone && written != parts.length) then return none
  for (s, i) in subs.zipIdx do
    match rest with
    | some r =>
      if i == r then
        if !lost then continue
        for k in [r:r + (parts.length - written)] do
          if ← linearTy parts[k]! then return some s
      else
        let at_ := if i > r then parts.length - (subs.size - i) else i
        if let some found ← droppedPart s parts[at_]! lost then return some found
    | none =>
      if let some found ← droppedPart s parts[i]! lost then return some found
  return none
end

/-- A temporary or loop item disappears immediately. On a place only
a move out of a variant loses its payload. Struct and tuple siblings
remain available, with their ordinary obligations at exit. -/
def requireKept (p : Nat) (t : Ty) (temporary : Bool) : B Unit := do
  if (← get).logic then return
  if !temporary && !(← bindsOwned p) then return
  if let some at_ ← droppedPart p t temporary then report "P0245" at_

/-- Whether some value of `t` does not match `p`; `none` when the type has
no shape here or the pattern has an error. -/
def patternFails (p : Nat) (t : Ty) : B (Option Bool) := do
  match ← shallow t with
  | .proof | .unknown | .error | .var _ | .param _ => return none
  | _ => pure ()
  let (pat, isOpaque) ← (lowerPat p t).run false
  if isOpaque then return none
  return some (← usefulAfter [pat] .wild t)

/-- `let p = e;`, `for`: `p` matches every value (`ops.pat.refutable`). -/
def requireIrrefutable (p : Nat) (t : Ty) : B Unit := do
  -- a proof's proposition has no other arm (`logic.prop.match`)
  if (← shallow t) == .proof then
    if let some (_, of, _) ← patternArm (armPattern (← file) p) then
      if (of.arms.getD #[]).size > 1 then report "P0214" p
    return
  if (← patternFails p t) == some true then report "P0214" p

/-- `let .. else`, `if let`, `while let`: `p` can fail (`ops.pat.refutable`). -/
def requireRefutable (p : Nat) (t : Ty) : B Unit := do
  if (← patternFails p t) == some false then report "P0241" p

def cannotFail (p : Nat) (t : Ty) : B Bool := do
  let f ← file
  match ← patternFails p t with
  | some fails => return !fails
  | none =>
    match f.kind p with
    | "WildPat" => return true
    | "IdentPat" =>
      let some tok := f.child p "Ident" | return false
      match ← nameOf tok with
      | .unresolved | .loc .. => return true
      | _ => return false
    | _ => return false

/-- Whether `n` is `prove!(_)`, a proof of what is due where it stands
(`logic.prove.due`). -/
def provesDue (f : SFile) (n : Nat) : Bool :=
  let rec hole : Nat → Nat → Bool
    | 0, _ => false
    | depth + 1, p =>
      f.kind p == "Hole" ||
        (f.kind p == "ParenExpr" && ((f.nodes p)[0]?).any (hole depth))
  f.kind n == "ProveExpr" && ((f.nodes n)[0]?).any (hole f.elems.size)

/-- Whether a run-time condition states a proposition a name can prove
(`ops.match.named`): a comparison, `&&`, `||` or `!` of such, a `bool`
place or literal, or `matches!`. A call states none. -/
partial def statesProp (n : Nat) : B Bool := do
  let f ← file
  match f.kind n with
  | "Lit" | "PathExpr" | "FieldExpr" | "MatchesExpr" | "ChainExpr" => return true
  | "ParenExpr" | "NamedCond" | "PrefixExpr" =>
    match (f.nodes n)[0]? with
    | some c => statesProp c
    | none => return false
  | "DerefExpr" =>
    match (f.nodes n)[0]? with
    | some c => return (← samePlace n) && (← statesProp c)
    | none => return false
  | "BinExpr" =>
    let op := operator f n
    if ["<", "<=", ">", ">=", "==", "!=", "===", "!=="].contains op then return true
    else if op == "&&" || op == "||" then (f.nodes n).allM statesProp
    else return false
  | _ => return false

/-- `h: p =>` and `h: p if g =>` (`ops.match.named`). -/
def namedArm (h : Nat) (p : Option Nat) (guard : Option Nat) (t : Ty) (place : Bool) : B Unit := do
  let f ← file
  modify fun s => { s with locals := s.locals.insert h { ty := .proof, mode := .val, mutable := false } }
  let some p := p | return
  let sequence := match ← shallow t with
    | .array .. | .slice _ => true
    | _ => false
  if !place || sequence || (← cannotFail p t) then
    report "P0244" h
  else if let some g := guard then
    if !(← statesProp g) then report "P0244" h


/-- Read the trait application arguments without choosing a receiver. -/
def traitArguments (w : World) (sc : TyScope) (key : String) (qualifier : Nat)
    (written : Option Nat) : B (Option (Array Ty)) := do
  let f ← file
  -- a value list belongs to an indexed type, never to a trait qualifier
  if let some values := f.child qualifier "ValueArgs" then
    report "P0201" values
    return none
  let given := argNodes f written
  let parameters := traitGenerics w key
  if given.size != parameters.size then
    report "P0201" qualifier
    return none
  let mut arguments := #[]
  for (argument,parameter) in given.zip parameters do
    if parameter.kind != .type then
      if parameter.kind == .const then
        for (code,pos) in countErrors w sc.file argument (some sc) do report code pos
      arguments := arguments.push (readTraitArgument w sc (some parameter) argument)
    else if !isType (f.kind argument) then
      report "P0209" argument
      arguments := arguments.push .error
    else
      for (code,pos) in typeErrors w sc.file argument (some sc) do report code pos
      arguments := arguments.push (readTy w sc argument)
  return some arguments


def rememberCallMode (n : Nat) (mode : Mode) : B Unit := do
  modify fun st => {st with resultModes := st.resultModes.insert n mode}

/-- `T::Name<{e}, p, ..>`: the terms that index an associated type with
logical parameters (`gen.assoc`), each a block or a bare name. -/
def indexTerms (f : SFile) (names : Std.HashMap Nat RDef) (n : Nat) : Option (Array Nat) := do
  guard (f.kind n == "PathType" && (f.child n "ValueArgs").isNone)
  let segs := (f.nodes n).filter (f.kind · == "PathSeg")
  guard (segs.size == 2)
  guard ((f.child segs[0]! "GenericArgs").isNone && (f.child segs[0]! "ValueArgs").isNone)
  let name ← f.child segs[1]! "Ident"
  let member : Bool := match names[name]? with
    | some .member | some (.loc _ "associated") => true
    | _ => false
  guard member
  let args ← f.child segs[1]! "GenericArgs"
  let terms := f.nodes args
  let bare (c : Nat) : Bool :=
    let parts := (f.nodes c).filter (f.kind · == "PathSeg")
    f.kind c == "PathType" && (f.child c "ValueArgs").isNone && parts.size == 1 &&
      parts.all (fun s => (f.child s "GenericArgs").isNone)
  guard (!terms.isEmpty && terms.all (fun c => f.kind c == "Block" || bare c))
  return terms

/-- The logical parameters of an associated type member, `type Bound<p:
Prop>`, for the index terms a projection of it is written with: the type
of each. -/
def indexParameters (w : World) (key name : String) : Array Ty := Id.run do
  let some (fi, decl) := w.locate key | return #[]
  let source := w.files[fi]!.src
  let some members := source.child decl "ItemList" | return #[]
  let some member := (source.nodes members).find? (fun m => source.kind m == "TypeItem" &&
    ((source.child m "Ident").map source.text == some name)) | return #[]
  let some generics := source.child member "Generics" | return #[]
  let sc : TyScope := {file := fi, generics := #[], selfTy := none}
  let mut out := #[]
  for p in source.nodes generics do
    if (source.child p "Ident").isNone then continue
    let bound := ((source.child p "Bounds").bind fun bs =>
      ((source.nodes bs).filter (source.kind · == "Bound")).findSome? (source.child · "PathType"))
    out := out.push (match bound with
      | some b => readTy w sc b
      | none => .unknown)
  return out

/-- `P<..>(e, ..)`: a type of an item written with value indices. Those of
`Share` are logical code (`perm.deed`); a type that checking finds is not
`Share` keeps its indices unchecked. -/
def valueIndexed (f : SFile) (names : Std.HashMap Nat RDef) (n : Nat) : Bool :=
  f.kind n == "PathType" && (f.child n "ValueArgs").isSome &&
    (match ((f.nodes n).filter (f.kind · == "PathSeg")).back? with
      | some seg => match (f.child seg "Ident").bind (names[·]?) with
        | some (.item _) => true
        | _ => false
      | none => false)

/-- The propositions (`@( .. )`) written in a node, outermost ones only, in
order, the index terms of associated types (`A::Bound<{P}>`) and the types
written with value indices. -/
partial def propositionsIn (f : SFile) (names : Std.HashMap Nat RDef) (n : Nat) : Array Nat :=
  (f.nodes n).foldl (init := #[]) fun acc c =>
    if f.kind c == "ProofType" || (indexTerms f names c).isSome || valueIndexed f names c then
      acc.push c
    else acc ++ propositionsIn f names c

/-- The propositions of a declaration outside its body, in order. -/
def signaturePropositions (f : SFile) (names : Std.HashMap Nat RDef) (decl : Nat) : Array Nat :=
  (f.nodes decl).foldl (init := #[]) fun acc c =>
    if f.kind c == "Block" then acc
    else if f.kind c == "ProofType" then acc.push c
    else acc ++ propositionsIn f names c

partial def resultBase (f : SFile) (n : Nat) : Nat :=
  if ["FieldExpr", "IndexExpr", "DerefExpr", "ParenExpr", "WithPerms", "ByExpr"].contains (f.kind n) then
    resultBase f (f.nodes n)[0]!
  else n

/-- The steps on the way to a place (`ops.deref`), the last one first. -/
partial def stepsTo (place : Nat) : B (List Nat) := do
  let f ← file
  if !["FieldExpr", "IndexExpr", "DerefExpr", "ParenExpr", "WithPerms", "ByExpr"].contains (f.kind place) then
    return []
  let rest ← match (f.nodes place)[0]? with
    | some inner => stepsTo inner
    | none => pure []
  return if (← get).steps.contains place then place :: rest else rest

/-- What checking found an expression to be, the latest record. -/
def recorded (n : Nat) : B (Option Ty) := do
  match ((← get).exprs.toList.reverse.find? (·.1 == n)).map (·.2) with
  | some t => return some (← shallow t)
  | none => return none

/-- Whether an operand under `by` is an integer, and signed. -/
def intOperand (n : Nat) : B (Option Bool) := do
  match ← recorded n with
  | some (.int name) => return some (signed name)
  | some (.var i) => return if (← get).vkinds[i]! == .int then some false else none
  | _ => return none

/-- Whether an operand is of a built-in scalar type (`ops.trait`). -/
def builtinScalar (n : Nat) : B Bool := do
  match ← recorded n with
  | none | some (.int _) | some (.float _) | some .bool | some .char
  | some .unknown | some .error | some (.var _) => return true
  | _ => return false

/-- Whether a conversion may fail on some target (`ops.as.value`); `usize`
and `isize` are 32 or 64 bits wide. -/
def narrows (src dst : String) : Bool := Id.run do
  -- Two occurrences of the same word type always share a target width.
  if src == dst then return false
  let w := fun (n : String) => if n.endsWith "size" then (32, 64)
    else ((n.drop 1).toString.toNat!, (n.drop 1).toString.toNat!)
  let fmax := (w src).2
  let tmin := (w dst).1
  return match signed src, signed dst with
  | false, false | true, true => tmin < fmax
  | false, true => tmin ≤ fmax
  | true, false => true

partial def throughParens (f : SFile) (e : Nat) : Nat :=
  if f.kind e == "ParenExpr" && (f.nodes e).size == 1 then throughParens f (f.nodes e)[0]! else e

/-- `ops.by.ops`: 0 if the operation owes a proof, 1 if nothing, 2 if it is
a call of a library member. -/
def byOwes (target : Nat) : B Nat := do
  let f ← file
  if (← get).logic then return (if f.kind target == "ProveExpr" then 0 else 1)
  let parts := f.nodes target
  match f.kind target with
  | "ProveExpr" => return 0
  | "BinExpr" | "AssignExpr" =>
    let op := operator f target
    let op := if f.kind target == "AssignExpr" && op != "=" && op.endsWith "=" then String.ofList op.toList.dropLast else op
    let some lhs := parts[0]? | return 1
    let int ← intOperand lhs
    if ["+", "-", "*", "/", "%", "<<"].contains op && int.isSome then return 0
    if ["+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^"].contains op && int.isNone && !(← builtinScalar lhs) then return 2
    return 1
  | "PrefixExpr" =>
    if !f.has target "Minus" then return 1
    let some o := parts[0]? | return 1
    match ← intOperand o with
    | some true => return (if f.kind o != "Lit" then 0 else 1)
    | none => return (if !(← builtinScalar o) then 2 else 1)
    | _ => return 1
  | "CastExpr" =>
    let some v := parts[0]? | return 1
    match ← recorded v, ← recorded target with
    | some (.int a), some (.int b) => return (if narrows a b then 0 else 1)
    | _, _ => return 1
  | "IndexExpr" =>
    let some base := parts[0]? | return 1
    -- a step before the index leads to what is indexed (`ops.deref.index`)
    let indexed ← match (← get).steps[target]? with
      | some (_, t) => pure (some (← shallow t))
      | none => recorded base
    match indexed with
    | some (.array ..) | some (.slice _) =>
      let whole := parts[1]?.any fun i => f.kind i == "RangeExpr" && (f.nodes i).isEmpty
      return (if whole then 1 else 0)
    | some .unknown | some .error | none => return 1
    | _ => return 2
  | _ => return 1

/-- `ops.by.operands`: whether an operand has a name in logic. The place
that a step yields has none (`ops.deref.index`). -/
partial def byNamed (f : SFile) (steps : Std.HashMap Nat (Array Ty × Ty)) (n : Nat) : Bool :=
  !steps.contains n &&
  match f.kind n with
  | "PathExpr" | "Lit" => true
  | "CastExpr" => byNamed f steps (f.nodes n)[0]!
  | "ParenExpr" | "FieldExpr" | "IndexExpr" | "BinExpr" | "RangeExpr" | "PrefixExpr" | "DerefExpr" =>
    (f.nodes n).all (byNamed f steps)
  | "ByExpr" => byNamed f steps (f.nodes n)[0]!
  | _ => false

/-- The operands of a comparison chain, and each link's operator with its
first token (`ops.compare.chain`). -/
def chainParts (f : SFile) (n : Nat) : Array Nat × Array (String × Nat) := Id.run do
  let mut operands := #[]
  let mut links : Array (String × Nat) := #[]
  let mut open_ := false
  for c in f.children n do
    if f.isToken c then
      if open_ then
        let (op, k) := links.back!
        links := links.pop.push (op ++ f.text c, k)
      else
        links := links.push (f.text c, c)
        open_ := true
    else
      operands := operands.push c
      open_ := false
  return (operands, links)

/-- Whether `e` is `v # (..)` after a `v` that is not a call: entries passed
at an exit, not a call's own. -/
def entriesAfterValue (f : SFile) (e : Nat) : Bool :=
  f.kind e == "WithPerms" &&
    match (f.nodes e)[0]? with
    | some v => !["CallExpr", "MethodCall"].contains (f.kind v)
    | none => false

/-- What a function returns, without a prefix `&` or `*` before `v # (..)`:
the entries belong to the exit, and not to `v`. -/
def returnedValue (f : SFile) (e : Nat) : Nat :=
  if ["RefExpr", "DerefExpr"].contains (f.kind e) && !f.has e "DotStar" then
    match (f.nodes e)[0]? with
    | some v => if entriesAfterValue f v then v else e
    | none => e
  else e

/-- The expression that a block ends in, if it has a value. -/
def lastOf (f : SFile) (block : Nat) : Option Nat := do
  let last ← (f.nodes block).back?
  if f.kind last == "ExprStmt" then
    if f.has last "Semi" then none else (f.nodes last)[0]?
  else some last
/-- Value exits of a function body or an explicit return operand.
Keep implicit unit exits for evidence checking. A call's own entries
remain attached to the call. -/
private partial def valueExits (f : SFile) (n : Nat) : List Nat := Id.run do
  let parts := f.nodes n
  match f.kind n with
  | "Block" =>
    let some last := parts.back? | return [n]
    if f.kind last != "ExprStmt" then return valueExits f last
    if f.has last "Semi" then return [n]
    let some tail := (f.nodes last)[0]? | return [n]
    return valueExits f tail
  | "ParenExpr" => return parts.toList.flatMap (valueExits f)
  | "UsingExpr" => return parts.back?.toList.flatMap (valueExits f)
  | "IfExpr" =>
    let exits := (parts.toList.drop 1).flatMap (valueExits f)
    return if f.has n "Else" then exits else n :: exits
  | "MatchExpr" =>
    return parts.toList.flatMap fun arm =>
      if f.kind arm == "MatchArm" then (f.nodes arm).back?.toList.flatMap (valueExits f)
      else []
  | _ => return [n]

private def returnEntriesAt (f : SFile) (n : Nat) : List Nat :=
  (valueExits f n).filter (entriesAfterValue f)

/-- The tail `v # (p, ..)` or `v # {h: p}` of a loop's `else` block, which
passes the loop's entries at its exit (`ops.loop.gives`): a `#` list after
an expression that is not a call. A call's own entries stay its. -/
def exitTail (f : SFile) (block : Nat) : Option Nat := do
  let e ← lastOf f block
  if entriesAfterValue f e then some e else none

/-- The open names `t` mentions (`gen.any.closed`), each once, in the order
met: a type parameter or `Self` of a trait not bounded `Closed` (`true`),
or a logical parameter not bounded `Closed` (`false`). A trait value
type's own binders are not names of the context. -/
partial def openNames (t : Ty) (out : Array (Ty × Bool) := #[]) : B (Array (Ty × Bool)) := do
  match ← zonk t with
  | t@(.param i) =>
    -- A let-bound opaque type mentions the names of its initializer
    -- when checked for packaging into Any (gen.some.opaque).
    for (_, _, binders) in (← get).letSomes do
      for (p, hidden) in binders do
        if p == i then return ← openNames hidden out
    let some g := (← scope).generics[i]? | return out
    if !g.closed && !out.any (·.1 == t) then return out.push (t, g.kind != .logical)
    return out
  | .tuple ts | .adt _ ts | .assoc _ _ ts | .hidden ts _ | .trait _ ts | .opaqueTy _ _ ts => ts.foldlM (fun o t => openNames t o) out
  | .slice e | .ptr e | .static e | .snap e | .hiddenValue e | .lent e _ | .entry e _ => openNames e out
  | .array a b | .arrow a b | .equal a b => openNames b (← openNames a out)
  | .any bs b | .fnPtr bs b _ => openNames b (← bs.foldlM (fun o t => openNames t o) out)
  | _ => return out

/-- `key` and its supertraits, each once. -/
partial def supertraits (w : World) (key : String) (out : Array String := #[]) : Array String := Id.run do
  if out.contains key then return out
  let mut out := out.push key
  let some (fi, decl) := w.locate key | return out
  let tf := w.files[fi]!
  let f := tf.src
  for b in ((f.child decl "Bounds").map f.nodes).getD #[] do
    if f.kind b != "Bound" then continue
    let some path := f.child b "PathType" | continue
    let some (.item k) := (segments f path).1.back?.bind (tf.names[·]?) | continue
    if w.kinds[k]? == some "TraitItem" then out := supertraits w k out
  return out

/-- Whether `t` mentions a type a destructure introduced that is among
`ending`. -/
def mentionsOpened (ending : Array (Nat × Ty × Nat × Nat × Bool)) (t : Ty) : B Bool := do
  return (← openNames t).any fun (n, _) => match n with
    | .param i => ending.any (·.1 == i)
    | _ => false

/-- The end of a block or `match` arm (`gen.any.scope`): a type a
destructure introduced in it is in scope no longer, so neither its value
nor a local declared outside it mentions the type. -/
def endOpened (sc : Nat) (value : Ty) (at_ : Nat) : B Unit := do
  let ending := (← get).openedAt.filter fun (_, _, _, s, ended) => !ended && s == sc
  if ending.isEmpty then return
  modify fun st => { st with openedAt := st.openedAt.map fun o@(i, a, b, s, _) =>
    if s == sc then (i, a, b, s, true) else o }
  if ← mentionsOpened ending value then report "P0254" at_
  let f ← file
  let next := f.elems[sc]!.next
  for (d, l) in (← get).locals.toList do
    if d < sc || d >= next then
      if ← mentionsOpened ending l.ty then report "P0254" at_

/-- Share the scope, bound and equality rules of existential
destructuring with a field witness opened inside a template. -/
def openBinders (p scopeNode : Nat) (any : Ty) (binders : List Ty)
    (names : Option (Array Nat)) : B (Array Ty) := do
  let f ← file
  let first := (← scope).generics.size
  let opened := (Array.range binders.length).map fun i => Ty.param (first + i)
  for (h, i) in binders.zipIdx do
    let token := (names.bind (·[i]?)).filter (f.kind · == "Ident")
    let name := (token.map f.text).getD (["S", "T", "U", "V", "W", "X"][i]?.getD s!"S{i}_")
    let (kind, flags) := match h with
      | .hidden _ flags => (GKind.type, flags)
      | .hiddenValue _ => (GKind.logical, 0)
      | _ => (GKind.type, 0)
    let g : Generic := {
      decl := token.getD (f.elems.size + 1 + first + i)
      name := name
      kind := kind
      copyClass := flags &&& hiddenCopy != 0
      maybeLinear := flags &&& hiddenLinear != 0
      logical := flags &&& hiddenLogical != 0 }
    let entry : Nat × Ty × Nat × Nat × Bool := (first + i, any, i, scopeNode, false)
    modify fun st => { st with opened := st.opened.push g }
    modify fun st => { st with openedAt := st.openedAt.push entry }
  -- what each binder's bound gives it, with the new types in place
  for (h, i) in binders.zipIdx do
    let .hidden entries _ := h | continue
    for e in entries do
      match e with
      | .trait key args =>
        let arguments := (args.map (·.instantiate opened)).toArray
        let app : TraitApplication := { key := key, receiver := opened[i]!, arguments := arguments }
        modify fun st => { st with openedBounds := st.openedBounds.push app }
      | .equal pr v =>
        let fi := (← read).fi
        let eq : Equality := { projection := pr.instantiate opened, value := v.instantiate opened, file := fi, node := p }
        modify fun st => { st with openedEqualities := st.openedEqualities.push eq }
      | _ => pure ()
  return opened

/-- A function's address whose type arguments mention a type a
destructure introduced is rejected (`gen.any.fn-address`). -/
def functionAddress (n : Nat) : B Unit := do
  let f ← file
  let some args := (segments f n).2 | return
  for a in f.nodes args do
    let t := readTy (← read).w (← scope) a
    if ← mentionsOpened (← get).openedAt t then
      report "P0254" a
      return

/-- Whether `t` has no parameter, projection or unknown in it, so that the
implementations of a trait for it are all known. -/
partial def knownExactly : Ty → Bool
  | .int _ | .float _ | .bool | .char | .str | .nat | .logicInt | .never => true
  | .tuple l | .adt _ l => l.all knownExactly
  | .array e _ | .slice e => knownExactly e
  | _ => false

/-- An entry that an expression leaves in scope where it stands: the call
that gives it, its declaration, and its type, none for a proof
(`fn.contract.tail`). -/
structure Passed where
  call : Nat
  file : Nat
  entry : Nat
  label : Option String := none
  ty : Option Ty := none

/-- The `Some` types in `t`, in order. -/
partial def somesIn : Ty → List Ty
  | t@(.someType ..) => [t]
  | .tuple ts | .adt _ ts | .assoc _ _ ts => ts.flatMap somesIn
  | .array e _ | .slice e => somesIn e
  | _ => []

/-- `t` with each `Some` in it replaced by its body at the next types of
`by_`, in order, with the types left. -/
partial def somesReplaced (t : Ty) (by_ : List (Array Ty)) : Ty × List (Array Ty) :=
  match t with
  | .someType _ body => match by_ with
    | types :: rest => (body.instantiate types, rest)
    | [] => (body.instantiate #[], [])
  | .tuple ts => let (ts, r) := each ts by_; (.tuple ts, r)
  | .adt k ts => let (ts, r) := each ts by_; (.adt k ts, r)
  | .assoc k m ts => let (ts, r) := each ts by_; (.assoc k m ts, r)
  | .array e n => let (e, r) := somesReplaced e by_; (.array e n, r)
  | .slice e => let (e, r) := somesReplaced e by_; (.slice e, r)
  | t => (t, by_)
where
  each (ts : List Ty) (by_ : List (Array Ty)) : List Ty × List (Array Ty) :=
    ts.foldl (fun (acc, r) t => let (t, r) := somesReplaced t r; (acc ++ [t], r)) ([], by_)

/-- For a type a `let` at `n` states that holds a `Some`
(`gen.some.let`): the type its initializer is checked against, each binder
a variable, and the local's type, each binder a type parameter of its own
after those in scope, with its bound. `none` when it holds no `Some`. -/
def letSome (t : Ty) (n : Nat) : B (Option (Ty × Ty)) := do
  let somes := somesIn t
  if somes.isEmpty then return none
  let f ← file
  let mut vars : List (Array Ty) := []
  let mut params : List (Array Ty) := []
  for some_ in somes do
    let .someType binders _ := some_ | continue
    let first := (← scope).generics.size
    let opened := (Array.range binders.length).map fun i => Ty.param (first + i)
    let mut fresh_ : Array Ty := #[]
    for _ in binders do fresh_ := fresh_.push (← fresh)
    for (h, i) in binders.zipIdx do
      let flags := match h with | .hidden _ flags => flags | _ => 0
      let g : Generic := {
        decl := f.elems.size + 1 + first + i
        name := "S"
        kind := .type
        copyClass := flags &&& hiddenCopy != 0
        maybeLinear := flags &&& hiddenLinear != 0
        maybeLocal := flags &&& hiddenLocal != 0
        logical := flags &&& hiddenLogical != 0 }
      modify fun st => { st with opened := st.opened.push g }
    -- what each binder's bound gives its type
    for (h, i) in binders.zipIdx do
      let .hidden entries _ := h | continue
      for e in entries do
        match e with
        | .trait key args =>
          let app : TraitApplication := { key, receiver := opened[i]!, arguments := (args.map (·.instantiate opened)).toArray }
          modify fun st => { st with openedBounds := st.openedBounds.push app }
        | .equal pr v =>
          let fi := (← read).fi
          let eq : Equality := { projection := pr.instantiate opened, value := v.instantiate opened, file := fi, node := n }
          modify fun st => { st with openedEqualities := st.openedEqualities.push eq }
        | _ => pure ()
    let entry := (n, some_, (Array.range binders.length).map fun i => (first + i, fresh_[i]!))
    modify fun st => { st with letSomes := st.letSomes.push entry }
    vars := vars ++ [fresh_]
    params := params ++ [opened]
  return some ((somesReplaced t vars).1, (somesReplaced t params).1)
/-- The parts of a type that inference left open (`gen.infer.known`). -/
partial def openParts : Ty → List Nat
  | .var i => [i]
  | .tuple ts | .adt _ ts => ts.flatMap openParts
  | .slice t | .ptr t | .static t | .snap t | .lent t _ => openParts t
  | .array a b | .arrow a b => openParts a ++ openParts b
  | .fnPtr ps r _ => ps.flatMap openParts ++ openParts r
  | _ => []

/-- What `x.*` is for an `x` of some type (`ops.deref`). -/
inductive Lead where
  /-- the place that this member of `Deref` yields, the trait at these types,
  and the type of the value there, as the implementation states it: it is
  found by the head of the type alone, before its arguments are known -/
  | to (member : Nat) (application : Array Ty) (target : Option Ty)
  /-- the type does not implement `Deref` -/
  | none
  /-- which `Deref` it implements depends on a type that is not known yet -/
  | undetermined
  /-- the type is not known here, or an error is reported -/
  | unknown

/-- A step that a type has: the member of `Deref`, the trait at these types,
and the type it leads to, as `Lead.to` has them. -/
abbrev Leading := Nat × Array Ty × Option Ty

/-- Why a way goes no further than its last type. -/
inductive WayEnd where
  /-- the type leads nowhere, or is not known here -/
  | last
  /-- which implementation the type has is not known yet -/
  | undetermined
  /-- its next type is one that was there before, or it has as many steps as
  are allowed -/
  | endless
  deriving BEq

/-- How many steps a dot or an index leaves out at most (`ops.deref.limit`). -/
def maxSteps : Nat := 128

/-- The types that a value leads to, one after the other, found as far as
they were asked for, and the steps between them (`ops.deref.auto`). -/
structure Way where
  types : Array Ty
  steps : Array Leading := #[]
  stop : Option WayEnd := none

/-- Where a step is recorded: at `x.*` itself, and at the dot or the bracket
that leaves it out. -/
def stepSite (f : SFile) (n : Nat) : Nat :=
  let token := match f.kind n with
    | "FieldExpr" | "MethodCall" => f.child n "Dot"
    | "IndexExpr" => f.child n "LBracket"
    | _ => none
  token.getD n

/-- A method that a call selects: a function, and the implementation or the
bound that it is reached by where that is not its own `impl` block. -/
structure MethodChoice where
  member : Nat
  instance_ : Option Nat := none
  bound : Option TraitApplication := none

/-- The parameters of the implementation head `head` at which it is
`actual`, and whether it is whatever the open types of `actual` are. -/
partial def headAt (head actual : Ty) (at_ : Std.HashMap Nat Ty := {}) : Option (Std.HashMap Nat Ty × Bool) :=
  let all (hs ts : List Ty) : Option (Std.HashMap Nat Ty × Bool) := do
    guard (hs.length == ts.length)
    let mut out := (at_, true)
    for (h, t) in hs.zip ts do
      let (at_, settled) ← headAt h t out.1
      out := (at_, out.2 && settled)
    return out
  match head, actual with
  | .param i, t => match at_[i]? with
    | some u => if u == t then some (at_, true)
      else if openParts u != [] || openParts t != [] then some (at_, false) else none
    | none => some (at_.insert i t, true)
  | _, .var _ => some (at_, false)
  | .adt k hs, .adt k' ts => if k == k' then all hs ts else none
  | .tuple hs, .tuple ts => all hs ts
  | .array h n, .array t m => all [h, n] [t, m]
  | .slice h, .slice t | .ptr h, .ptr t | .static h, .static t | .snap h, .snap t => headAt h t at_
  | h, t => if h == t then some (at_, true) else none

/-- Whether every parameter of a type is one that `at_` gives. -/
partial def paramsIn (at_ : Std.HashMap Nat Ty) : Ty → Bool
  | .param i => at_.contains i
  | .adt _ ts | .tuple ts | .assoc _ _ ts => ts.all (paramsIn at_)
  | .array t n => paramsIn at_ t && paramsIn at_ n
  | .slice t | .ptr t | .static t | .snap t => paramsIn at_ t
  | _ => true

/-- The forms that are no operation, so a `let` with `#` has nothing to name
there, whatever a call inside them gives (`fn.contract.explicit`,
`values.place.fresh.known`). -/
def noOperation : List String :=
  ["FieldExpr", "PathExpr", "Lit", "TupleExpr", "ArrayExpr", "RepeatExpr",
   "StructExpr"]

private def erasedField (w : World) : Ty → Bool
  | .nat | .prop | .proof | .logicInt | .snap _ | .arrow .. => true
  | .assoc k .. => w.lang.get? "model" == some k
  | .adt key _ => Id.run do
    if w.kinds[key]? == some "PermItem" || w.kinds[key]? == some "PropItem" then return true
    let some a := w.adts[key]? | return false
    let (si, decl) := w.structSpecs.getD (a.file, a.node) (a.file, a.node)
    return hasClass w si decl "Phantom" || hasClass w si decl "Logical"
  | _ => false

/-- For a closed field only one bit per argument matters: a type has
storage, or a const length is nonzero. Using those bits as the key also
bounds recursion through malformed declarations such as S<S<T>>. -/
private partial def storedBytes (w : World) (args : Array Bool) (t : Ty) :
    StateM (Std.HashMap (String × List Bool) Bool) Bool := do
  if erasedField w t then return false
  match t with
  | .never => return false
  | .param i => return args[i]?.getD true
  | .number n => return n != 0
  | .tuple ts => ts.anyM (storedBytes w args)
  | .array elem len =>
    if ← storedBytes w args len then storedBytes w args elem else return false
  | .adt key ts =>
    let some a := w.adts[key]? | return true
    let bits ← ts.mapM (storedBytes w args)
    if let some b := (← get)[(key, bits)]? then return b
    modify fun cache => cache.insert (key, bits) true
    let field := storedBytes w bits.toArray
    let b ← match a.kind with
      | "StructItem" => a.fields.anyM fun f => if f.logical then pure false else field f.ty
      | "UnionItem" => a.variants.anyM fun v => v.2.anyM field
      | _ => pure true
    modify fun cache => cache.insert (key, bits) b
    return b
  | _ => return true

/-- An erased field is exempt. Otherwise a parameter in the written
field type counts even in an array of length zero (layout.repr). -/
private def reprBytes (w : World) (t : Ty) :
    StateM (Std.HashMap (String × List Bool) Bool) Bool := do
  if erasedField w t then return false
  -- Substitution with no arguments replaces exactly the parameters by .error.
  if t.subst #[] != t then return true
  storedBytes w #[] t

/-- Text and slices can be the last field of a transparent record.
Such a record may be borrowed, but not passed by value. -/
private def unsizedType (w : World) (t : Ty) : Bool := Id.run do
  match t with
  | .str | .slice _ => return true
  | .adt key _ =>
    let some a := w.adts[key]? | return false
    let (i, decl) := w.structSpecs.getD (a.file, a.node) (a.file, a.node)
    let some ("transparent", _) := w.files[i]!.src.fixedRepr decl | return false
    return a.fields.back?.any (fun field => field.ty matches .str | .slice _)
  | _ => return false

/-- Whether a cell lies in a value of the type, not only behind a pointer or a
handle in it (`cell.bytes`). -/
partial def holdsCell (w : World) (seen : List Ty) (t : Ty) : Bool :=
  if seen.contains t then false else
  let next := holdsCell w (t :: seen)
  match t with
  | .tuple ts => ts.any next
  | .array t _ | .slice t => next t
  | .adt key args => w.lang.get? "cell.content" == some key || (w.adts[key]?).any fun a =>
      let fields := (a.fields.toList.filter (!·.logical)).map (·.ty)
      (fields ++ a.variants.toList.flatMap (·.2)).any fun part => next (part.subst args.toArray)
  | _ => false

/-- Whether `key` is a shared static, one in whose value a cell lies
(`static.shared`). -/
def sharedStatic (w : World) (key : String) : Bool :=
  w.kinds[key]? == some "StaticItem" && (w.values[key]?).any (holdsCell w []) &&
    (w.locate key).any fun (fi, node) => !w.files[fi]!.src.has node "Mut"
/-- The same witness supplies one abstract type throughout a quotation.
A distinct binding or a distinct quote introduces a new type. -/
def openWitness (hole operand : Nat) (t : Ty) : B Ty := do
  let ctx ← read
  let f ← file
  let invalid : B Ty := do
    report "P0271" hole
    return .error
  let some quote := enclosingQuote f ctx.sig.node hole | return ← invalid
  let some tok := (pathToks f operand).back? | return ← invalid
  let .loc binding _ ← nameOf tok | return ← invalid
  if let some ty := (← get).fieldTypes[(quote, binding)]? then return ty
  let .adt _ [payload@(.any binders _)] := t | return ← invalid
  let #[ty] ← openBinders hole quote payload binders none | return ← invalid
  modify fun st => { st with fieldTypes := st.fieldTypes.insert (quote, binding) ty }
  return ty

/-- How many `Static`s a type starts with. -/
def handles : Ty → Nat
  | .static t => handles t + 1
  | _ => 0

/-- Whether a type is one type wherever it is written: no parameter and
nothing still to be inferred is in it. -/
partial def isClosed : Ty → Bool
  | .var _ | .param _ | .assoc .. | .error | .unknown => false
  | .tuple ts | .adt _ ts => ts.all isClosed
  | .array a b | .arrow a b => isClosed a && isClosed b
  | .slice t | .ptr t | .static t | .snap t | .lent t _ | .entry t _ => isClosed t
  | .fnPtr ps r _ => ps.all isClosed && isClosed r
  | _ => true

/-- The type that the constant or static named by a path is declared with, and
whether it is a static, and one that is written. -/
def declaredValue (n : Nat) : B (Option (Ty × Bool × Bool)) := do
  let f ← file
  let w := (← read).w
  let toks := pathToks f n
  let some last := toks.back? | return none
  match ← nameOf last with
  | .item key =>
    let some t := w.values[key]? | return none
    let isStatic := w.kinds[key]? == some "StaticItem"
    let written := match w.locate key with
      | some (fi, node) => isStatic && w.files[fi]!.src.has node "Mut"
      | none => false
    return some (t, isStatic, written)
  | .member =>
    let some qualifier := toks.pop.back? | return none
    let base := match ← nameOf qualifier, (← scope).selfTy with
      | .selfType, some (.adt key _) => some (.item key)
      | named, _ => typeHead w named
    return (w.inherentConsts.find? fun c => some c.base == base && c.name == f.text last).map fun c => (c.ty, false, false)
  | _ => return none

/-- What the handle that `n` forms leads to, where a `Static` is expected and
`n` is a constant expression or the name of a static (`types.static.form`).
None where `n` is checked as any other expression, as one that is of that
`Static` itself. False for a `static mut`, which has no handle. -/
def handleTarget (n : Nat) (exp : Option Ty) : B (Option (Ty × Bool)) := do
  let f ← file
  if (← get).logic || f.kind n == "ParenExpr" then return none
  let some e := exp | return none
  let .static _ ← shallow e | return none
  let .static target ← zonk e | return none
  if !isClosed target then return none
  -- a text is only itself: `"seven"` is no `Static<u32>`
  let text := f.kind n == "Lit" && ((f.children n).back?).any (f.kind · == "Str")
  if text && !(target matches .str | .slice _ | .static _) then return none
  let c ← constCx
  let formed := do match ← c.forms n (.type target) with
    | .own => pure false
    | .static _ => pure true
    | .value e => c.isConstant e (.type target); pure true
  match formed with
  | .ok true => return some (target, true)
  | .error .noHandle =>
    report "P0200" n
    return some (target, false)
  | _ => return none

mutual

/-- An expression against what it is expected to be. -/
partial def expr (n : Nat) (exp : Option Ty) : B Ty := do
  let res := (← get).result
  modify fun s => { s with result := false }
  let t ← handleOr n exp res
  let t ← inLogic (← resolvedType t)
  -- in logical code, `unreachable(p)` is a value of the type expected
  -- where it stands (`logic.unreachable.logic`)
  let t ← match exp with
    | some e => if (← get).logic && t == .never && (← callsUnreachable n) then pure e else pure t
    | none => pure t
  if res && (← read).sig.retMode != .val && t != .never && t != .error then
    if ["PathExpr", "CallExpr", "MethodCall", "FieldExpr", "IndexExpr", "WithPerms", "Lit",
        "StructExpr", "ArrayExpr", "RepeatExpr", "BinExpr", "ChainExpr", "PrefixExpr", "CastExpr",
        "DerefExpr"].contains ((← file).kind n) then
      checkYieldedPlace n ((← read).sig.retMode == .mut)
  -- what is expected of an expression whose type is not known takes that
  if t == .unknown then
    if let some e := exp then let _ ← unify e .unknown
  record n t
  return t

/-- An expression that forms a handle where one is expected
(`types.static.form`), or any other. -/
partial def handleOr (n : Nat) (exp : Option Ty) (res : Bool) : B Ty := do
  let some (target, known) ← handleTarget n exp | exprInner n exp res
  if known then
    -- a handle to a slice leads to an array, of a length of its own
    let of ← match target, (← file).kind n with
      | .slice elem, k => if k == "Lit" then pure target else pure (Ty.array elem (← fresh))
      | _, _ => pure target
    let reported := (← get).errors.size
    let _ ← handleOr n (some of) false
    -- what the program would stop at has no value (`const.eval`)
    if (← get).errors.size == reported then
      if let .error (.stops code) := (← constCx).formed n (.type target) then
        report code n
  return .static target

/-- An expression in the place of the function's result, or not. -/
partial def exprR (n : Nat) (exp : Option Ty) (res : Bool) : B Ty := do
  modify fun s => { s with result := res }
  expr n exp

partial def exprInner (n : Nat) (exp : Option Ty) (res : Bool) : B Ty := do
  let f ← file
  let parts := f.nodes n
  match f.kind n with
  | "Lit" => literal n exp
  | "ParenExpr" => exprR parts[0]! exp res
  | "NamedCond" =>
    -- `(h: c)`: of the type of `c`; `h` proves it, or its negation under
    -- `||`, in the later operands of its chain (`logic.facts.flow.named`)
    let t ← exprR parts[0]! exp res
    if let some h := f.child n "Ident" then
      modify fun s => { s with locals := s.locals.insert h { ty := .proof, mode := .val, mutable := false } }
    return t
  | "ByExpr" =>
    -- `e by p` (`ops.by`)
    let t ← exprR parts[0]! exp res
    byCheck parts[0]! parts[1]?
    return t
  | "Block" => block n exp res
  -- `final!(x)`: what `x` holds when its exclusive borrow ends, of the
  -- type it holds (`logic.forms`)
  | "FinalExpr" =>
    let some e := parts[0]? | return .unknown
    let t ← expr e none
    let sig := (← read).sig
    let stated := (f.child sig.node "Gives").toArray ++ resultProofs f sig.node
    let atExit := stated.any fun g => g ≤ n && n < f.elems[g]!.next
    let mut wrongMode := false
    if let some tok := (pathToks f e).back? then
      if let .loc d _ ← nameOf tok then
        wrongMode := sig.params.any (fun p => p.decl == d && p.mode != .mut) ||
          sig.receiver.any (fun (m, ident) => ident == d && m != .mut)
    if !atExit || wrongMode then report "P0202" n
    expect n t exp
    return t
  -- `model!(x)` captures a place, including a final value. Resolve
  -- a declared carrier before checking the other side of an equality.
  | "ModelExpr" =>
    let some e := parts[0]? | return .unknown
    let t ← expr e none
    if f.kind e != "FinalExpr" && !(← isPlaceExpr e) then report "P0220" e
    let mut carrier := t
    if let .adt .. := ← shallow t then
      if ← modelPending t then
        if let some model := (← read).w.lang.get? "model" then
          modify fun st => {st with modelOperand := some (n, t)}
          carrier ← resolvedType (.assoc model "M" [t])
    expect n carrier exp
    return carrier
  -- `snap!(x)`: the snapshot of the place's value, a
  -- `Snap<T>` (`logic.capture`)
  | "SnapExpr" =>
    let t ← match parts[0]? with
      | some e => snapTy (← expr e none)
      | none => pure .unknown
    expect n t exp
    return t
  -- a bare name written as an index term, `A::Bound<p>`
  | "PathExpr" | "PathType" =>
    -- a function's name where a function pointer is expected
    -- (`fn.pointer.from`)
    if f.kind n == "PathExpr" then
      if let some e := exp then
        if let some last := (pathToks f n).back? then
          if let .item key ← nameOf last then
            if let some i := (← read).w.fnOf[key]? then
              if (← read).w.kinds[key]? == some "MacroItem" then
                report "P0274" last
                return .error
              let s := (← read).w.fns[i]!
              if let .fnPtr _ _ ext ← shallow e then
                return ← functionPointer n last s ext e
              if (← shallow e) matches .arrow .. || (← asksForEvidence e) then
                return ← logicFunction n s e
    let t ← pathValue n (← modelExpected exp)
    expect n t exp
    return t
  | "TupleExpr" =>
    -- an accessor's result that is a tuple of places: each component is a
    -- place yielded in its own mode (`fn.accessor.one`)
    let modes := (← read).sig.retPlaces
    if res && !modes.isEmpty && modes.length == parts.size then
      let expParts : List (Option Ty) := match exp with
        | some (.tuple ts) => if ts.length == parts.size then ts.map some else parts.toList.map (fun _ => none)
        | _ => parts.toList.map (fun _ => none)
      let mut ts := #[]
      for ((p, e), m) in (parts.toList.zip expParts).zip modes do
        ts := ts.push (← yieldedComponent p e m)
      let t := Ty.tuple ts.toList
      expect n t exp
      return t
    let expParts : List (Option Ty) := match exp with
      | some (.tuple ts) => if ts.length == parts.size then ts.map some else parts.toList.map (fun _ => none)
      | _ => parts.toList.map (fun _ => none)
    let mut ts := #[]
    for (p, e) in parts.toList.zip expParts do ts := ts.push (← expr p e)
    let t := Ty.tuple ts.toList
    expect n t exp
    return t
  | "ArrayExpr" =>
    let elem ← match exp with
      | some e => match ← shallow e with
        | .array el _ => pure el
        | _ => fresh
      | none => fresh
    for p in parts do let _ ← expr p (some elem)
    let t := Ty.array elem (.number parts.size)
    expect n t exp
    return t
  | "RepeatExpr" =>
    let elem ← match exp with
      | some e => match ← shallow e with
        | .array el _ => expr parts[0]! (some el)
        | _ => expr parts[0]! none
      | none => expr parts[0]! none
    let length := parts[1]!
    let _ ← expr length (some (.int "usize"))
    -- what is not a `usize` was reported with the expression
    for (code,pos) in countError (← read).w (← read).fi length (some (← scope)) do
      if code == "P0207" && f.kind length != "Lit" then report code pos
    let t := Ty.array elem (constArg (← read).w (← scope) length)
    expect n t exp
    return t
  | "IfExpr" => ifExpr n exp res
  | "WhileExpr" =>
    -- a loop's `gives` stands between the condition and the body
    let parts := parts.filter (fun c => f.kind c != "Gives")
    let _ ← expr parts[0]! (some .bool)
    conditionLinks n parts[0]!
    let t ← loopValue n parts[1]? parts[2]? exp
    expect n t exp
    return t
  | "LoopExpr" =>
    let gives := f.child n "Gives"
    if let some g := gives then loopGives g
    let parts := parts.filter (fun c => f.kind c != "Gives")
    let v ← fresh
    let id := match v with | .var i => some i | _ => none
    let (broke, _) ← withLoop id gives (do let _ ← expr parts[0]! (some unit))
    let t := if broke then v else .never
    expect n t exp
    return t
  | "UsingExpr" =>
    let pat := parts.find? (fun c => isPatternKind (f.kind c))
    let values := parts.filter (fun c => some c != pat && f.kind c != "UsingKey")
    let some head := values[0]? | return .unknown
    -- each place the head names must be one (`ops.using`, `P0220`); a
    -- parenthesized list of two or more is a tuple of places
    -- (`ops.using.head`). Whether each is a scope is the trait solver's
    -- question, which this reference does not ask.
    let comps := if f.kind head == "TupleExpr" && (f.nodes head).size >= 2 then f.nodes head else #[head]
    let mut placed := true
    -- what each component binds: an error where it names no place
    let mut inside : List Ty := []
    for c in comps do
      let t ← expr c none
      let _ ← unify t .unknown
      if f.kind c == "RefExpr" || f.kind c == "CallExpr" || f.kind c == "MethodCall" then
        -- a reference names the place it refers to, by its type
        unsupported "using with a reference head requires the scope protocol"
        placed := false
        inside := inside ++ [.unknown]
      else if !(← isPlaceExpr c) then
        report "P0220" c
        placed := false
        inside := inside ++ [.error]
      else
        inside := inside ++ [.unknown]
    if placed then
      unsupported "using with a place head requires the scope protocol"
    let bound : Ty := match inside with
      | [t] => t
      | ts => .tuple ts
    if let some p := pat then pattern p bound .val
    let some body := values[1]? | return .error
    exprR body exp res
  | "ForExpr" => forExpr n exp
  | "LetExpr" =>
    -- a `let` link (`ops.match.if-let`)
    let value := parts.find? (fun c => !isPatternKind (f.kind c) && f.kind c != "PermBinds")
    let (t, mode) ← scrutineeOf value
    if let some p := parts.find? (fun c => isPatternKind (f.kind c)) then
      pattern p t mode
      requireConsumedKept value mode p t
      modify fun st => { st with linkTypes := st.linkTypes.push (n, t) }
    -- `let p # (st) = it.next()`: its call's proofs (`ops.for.place`)
    bindProofNames (f.child n "PermBinds")
    expect n .bool exp
    return .bool
  | "BreakExpr" =>
    -- `break v # (p)`: the value, and the loop's `gives` entries
    -- (`ops.loop.gives`)
    let (value, entries) := match parts[0]? with
      | some w =>
        if f.kind w == "WithPerms" then
          ((f.nodes w).find? (fun c => !["Args", "NamedPerms"].contains (f.kind c)), some w)
        else (some w, none)
      | none => (none, none)
    if let some w := entries then exitEntries w (← get).loopGives.head?.join
    match (← get).loops with
    | [] =>
      report "P0212" n
      if let some p := value then let _ ← expr p none
      -- an error, so the code after it is not also unreachable
      return .error
    | some v :: _ =>
      modify fun s => { s with broke := true :: s.broke.tail }
      match value with
      | some p => let _ ← expr p (some (.var v))
      | none => let _ ← unify (.var v) unit
    | none :: _ =>
      if let some p := value then let _ ← expr p none
    return .never
  | "ContinueExpr" =>
    if (← get).loops.isEmpty then
      report "P0212" n
      return .error
    return .never
  | "ReturnExpr" =>
    let ret := (← get).ret.getD (← read).sig.ret
    match parts[0]? with
    | some p =>
      modify fun st => { st with returnTails := returnEntriesAt f p ++ st.returnTails }
      let _ ← exprR p (some ret) true
    | none => expect n unit (some ret)
    return .never
  | "BinExpr" => operatorExpr exp (binary n exp)
  | "ChainExpr" => chain n exp
  | "PrefixExpr" => operatorExpr exp (prefixExpr n exp)
  | "CastExpr" => cast n exp
  | "AssignExpr" => assign n exp
  | "CallExpr" => call n exp
  | "TemplateExpr" =>
    let s := (← read).sig
    let w := (← read).w
    unless computesCode w s do
      report "P0271" n
      return .error
    match parts[0]? with
    | some code =>
      if f.kind code == "ImplItem" then
        -- The producer computes the handle. checkFn checks the
        -- methods separately in their own runtime scopes.
        if s.outputTrait.isNone then return .error
        for hole in [code:f.elems[code]!.next] do
          if f.kind hole != "Splice" || enclosingQuote f n hole != some n then continue
          let some operand := (f.nodes hole)[0]? | continue
          let t ← expr operand none
          if let some gs := f.child code "Generics" then
            if f.child gs "Splice" == some hole then
              let valid := match t with
                | .adt family [.adt item []] =>
                  w.lang["macros.fragments"]? == some family && w.lang["macros.generic"]? == some item
                | _ => false
              unless valid || t == .error do report "P0271" hole
          modify fun st => { st with captures := st.captures.insert hole t }
        expect n s.ret exp
        return s.ret
      if f.kind code == "Block" && !f.has code "LBrace" then
        let some ty := statementType w | do
          report "P0271" n
          return .error
        expect n ty exp
        let _ ← expr code (some (.tuple []))
        endOpened n ty n
        return ty
      let some key := w.lang["macros.expr"]? | return .error
      let index := exp.bind (expressionIndex w)
      let t ← expr code (index.filter (!erasedIndex w ·))
      endOpened n t n
      return .adt key [t]
    | none =>
      unsupported "empty expression template"
      return .error
  | "Splice" =>
    let some code := parts[0]? | return .error
    let w := (← read).w
    let parent := fun i => (List.range i).reverse.find? fun j => f.elems[j]!.next > i
    let statement := (parent n).filter fun s => f.kind s == "ExprStmt" && !f.has s "Semi"
    let fill := ["IfExpr", "MatchExpr", "ForExpr"].contains (f.kind code) && f.has code "Dollar"
    let sequence := !fill && statement.any fun s =>
      (parent s).any fun b => f.kind b == "Block" &&
        (f.elems[b]!.next != f.elems[s]!.next + 1 || !f.has b "LBrace")
    let capture := (← get).captures[n]?
    unless capture.isSome || computesCode w (← read).sig do
      report "P0271" n
      return .error
    let expected : Option Ty := do
      guard fill
      let key ← w.lang["macros.expr"]?
      let ty ← exp
      return .adt key [ty]
    let before := (← get).errors.size
    let t ← match capture with
      | some ty => pure ty
      | none => expr code expected
    if let .adt key [index] := t then
      if w.lang["macros.var"]? == some key then
        -- The proposition comes from the checked call at placement.
        -- An opaque handle cannot be read as an arbitrary runtime value.
        if !sequence && erasedIndex w index then
          if let some t := exp then
            if (← shallow t) == .proof then return .proof
        if sequence || erasedIndex w index then
          report "P0271" n
          return .error
        if (← get).errors.size == before then expect n index exp
        return index
    if (parent n).any (fun p => f.kind p == "IdentPat") then
      if t != .error then report "P0271" code
      return .error
    if statementType w == some t then
      if statement.isNone && !(capture.isSome && statementMatch f code) then
        report "P0271" n
        return .error
      expect n (.tuple []) exp
      return .tuple []
    if sequence && (← get).errors.size == before then
      report "P0271" n
      return .error
    if expressionWitness w t then
      let x ← openWitness n code t
      if (← get).errors.size == before then expect n x exp
      return x
    if let some x := expressionIndex w t then
      if erasedIndex w x then
        report "P0271" code
        return .error
      -- The operand produces a handle. Its index must fit the
      -- surrounding expression even in an unselected branch.
      if (← get).errors.size == before then expect n x exp
      return x
    if literalType w t == some true then
      if (← get).errors.size == before then expect n t exp
      return t
    if t != .error then report "P0271" code
    return .error
  | "BangExpr" =>
    -- `m!(a, b)`: checked as a call with the macro's signature
    -- (`macro.use.call`)
    let some callee := parts[0]? | return .error
    let some last := (pathToks f callee).back? | do
      unknownArgs n
      return .unknown
    match ← nameOf last with
    | .item key =>
      let w := (← read).w
      match (if w.kinds[key]? == some "MacroItem" then w.fnOf[key]? else none) with
      | some i =>
        let s := w.fns[i]!
        if s.outputTrait.isSome || typeEntry w w.files[s.file]! s.node || patEntry w w.files[s.file]! s.node then
          report "P0272" n
          return .error
        let opts := macroOptions w s
        if let some a := opts then
          let mut seen : Array String := #[]
          for arg in parts.extract 1 do
            if f.kind arg != "MacroOption" then
              if !seen.isEmpty then report "P0271" arg
              continue
            let some key := f.child arg "Ident" | continue
            let some v := (f.nodes arg)[0]? | continue
            let name := f.text key
            let some fl := a.fields.find? (·.name == name) | do
              report "P0271" key
              continue
            if seen.contains name then
              report "P0271" key
              continue
            seen := seen.push name
            checkVisibility fl.vis a.file key
            let ty := (optionPayload w fl.ty).getD fl.ty
            let _ ← expr v (some ty)
            if !macroScalarSource w (← read).fi v then report "P0271" v
          for fl in a.fields do
            if !(seen.contains fl.name) && (optionPayload w fl.ty).isNone then report "P0271" n
        else if let some option := f.child n "MacroOption" then
          report "P0272" option
        let parts := parts.filter (fun c => f.kind c != "MacroOption")
        let raw := if opts.isSome then { s with params := s.params.pop } else s
        for p in raw.params, arg in parts.extract 1 do
          if macroConstant p.ty && !macroScalarSource w (← read).fi arg then report "P0271" arg
        let variadic := macroRest w.files[s.file]!.src s.node
        let s := bangSignature w raw variadic
        if variadic then
          if let some finalParam := s.params.back? then
            let fixed := s.params.pop
            if let some p := raw.params.back? then
              if let .adt _ [element] := p.ty then
                if macroScalar element then
                  for arg in parts.extract (1 + fixed.size) do
                    if !macroScalarSource w (← read).fi arg then report "P0271" arg
            let rest := Array.replicate (parts.size - 1 - fixed.size) finalParam
            return ← callSig n { s with params := fixed ++ rest } false exp
        callSig n s false exp
      | none =>
        report "P0274" last
        unknownArgs n
        return .error
    | .unresolved =>
      unknownArgs n
      return .unknown
    | _ =>
      report "P0274" last
      unknownArgs n
      return .error
  | "MethodCall" => methodCall n exp
  | "FieldExpr" =>
    let t ← fieldOf n
    expect n t exp
    return t
  | "DerefExpr" =>
    let from_ ← expr parts[0]! none
    let mark := ((f.child n "DotStar").orElse fun _ => f.child n "Star").getD n
    if (← get).logic then
      -- a type's own logic fn names its value (`ops.deref.logic`), and a
      -- borrowed name is its value there
      report "P0230" n
      return .error
    -- `*x` on a borrow is the value there, which the name stands for until
    -- it is a reference (`refs.value`)
    if ← samePlace n then
      expect n from_ exp
      return from_
    match ← leadOf from_ with
    | .to member application target =>
      let t ← stepTo n from_ #[(member, application, target)]
      expect n t exp
      return t
    | .none =>
      report "P0225" mark
      return .error
    | .undetermined =>
      report "P0334" parts[0]!
      return .error
    | .unknown => return (if from_ == .error then .error else .unknown)
  | "StructExpr" => structLit n exp
  | "IndexExpr" =>
    let base ← expr parts[0]! none
    let i := parts[1]!
    let some base ← indexedType n base (f.kind i == "RangeExpr") | return .error
    -- in logical code an array, a slice or std's `List` is indexed by a
    -- `Nat`, as `List`'s `get` (`logic.index`)
    let w := (← read).w
    -- A captured sequence is also a logical read inside a runtime
    -- body, for example in an argument to a logical function.
    let snapshot := (← shallow base) matches .snap (.array ..) | .snap (.slice _)
    if ((← get).logic || snapshot) && f.kind i != "RangeExpr" && w.lang.contains "list.get" then
      let elem ← match ← shallow base with
        | .array e _ | .slice e => pure (some e)
        | .snap (.array e _) | .snap (.slice e) => pure (some (← snapTy e))
        | .adt k [e] => pure (if w.lang.get? "list" == some k then some e else none)
        | _ => pure none
      if let some e := elem then
        let _ ← logical (expr i (some .nat))
        expect n e exp
        return e
    -- arrays and slices are indexed by `usize`; what else is indexed, and
    -- by what, is its `Index` implementation's (`ops.index`)
    let (idx, t) ← match ← shallow base with
      | .array e _ => pure (Ty.int "usize", e)
      | .slice e => pure (Ty.int "usize", e)
      | .error => pure (Ty.unknown, Ty.error)
      | _ =>
        if !(← get).logic && f.kind i != "RangeExpr" then
          if let some t ← elementAccessor n base i exp then return t
        pure (Ty.unknown, Ty.unknown)
    if f.kind i == "RangeExpr" && idx == .int "usize" then
      for endpoint in f.nodes i do
        let _ ← expr endpoint (some idx)
      let result := Ty.slice t
      expect n result exp
      return result
    -- a range index is a form of the index operation, not a `Range`
    -- value (`ops.range`)
    if f.kind i == "RangeExpr" then
      for endpoint in f.nodes i do
        let _ ← expr endpoint (some idx)
      expect n t exp
      return t
    let _ ← expr parts[1]! (some idx)
    expect n t exp
    return t
  | "MatchExpr" => matchExpr n exp res
  | "OffsetExpr" =>
    let w := (← read).w
    let sc ← scope
    let some written := parts[0]? | return .error
    let recordTy := readTy w sc written
    record written recordTy
    let ok := Id.run do
      let .adt key _ := recordTy | return false
      let some a := w.adts[key]? | return false
      if a.kind != "StructItem" then return false
      let (si, decl) := w.structSpecs.getD (a.file, a.node) (a.file, a.node)
      if (w.files[si]!.src.fixedRepr decl).isNone && !(w.files[a.file]!.src.has a.node "Extern") then return false
      let some tok := (f.children n).findRev? (fun t => f.kind t == "Ident" || f.kind t == "Int") | return false
      let some field := a.fields.find? (·.name == f.text tok) | return false
      return visibleFrom w field.vis a.file sc.file && !field.logical &&
        ((reprBytes w field.ty).run' {} || f.deriveItems.any fun ((start, stop), _) =>
          start ≤ f.elems[n]!.start && f.elems[n]!.start < stop)
    if !ok then report "P0329" n
    expect n (.int "usize") exp
    return .int "usize"
  | "MatchesExpr" => matchesForm n exp
  | "RefExpr" =>
    if res && (← read).sig.retMode != .val then
      let place := parts[0]!
      if f.has n "Mut" then changesPlace place
      let mode := if f.has n "Mut" then Mode.mut else .shr
      -- Library accessors may yield a shared byte view of text. The
      -- borrowed place retains type str, only the result changes type.
      let ctx ← read
      let bytes := mode == .shr && ctx.sig.retMode == .shr &&
        ctx.w.files[ctx.fi]!.standard && exp == some (.slice (.int "u8"))
      let t ← if bytes then do
          let found ← exprR place none false
          if (← shallow found) == .str then pure (.slice (.int "u8"))
          else
            expect place found exp
            pure found
        else exprR place exp false
      checkYieldedPlace place (mode == .mut && mode == (← read).sig.retMode)
      if mode != (← read).sig.retMode then report "P0202" n
      return t
    else
      -- a borrow is not a value (`values.second-class`)
      report "P0211" n
      let _ ← expr parts[0]! none
      return .error
  | "TryExpr" => tryExpr n exp
  | "TryBlockExpr" => tryBlock n exp
  -- name resolution reports the block as not supported yet
  | "AsmExpr" => return .error
  | "RangeExpr" =>
    -- `a..b` is std's `Range { start: a, end: b }`, its ends of one type (`ops.range`)
    match (← read).w.lang.get? "range", parts.toList, f.has n "DotDotEq" with
    | some range, [a, b], false =>
      -- the end has the start's type, which a number nothing has fixed
      -- keeps open, for a `for` loop's body to fix (`ops.for.iter`)
      let t ← expr a none
      let _ ← expr b (some t)
      return .adt range [t]
    | _, _, _ =>
      for p in parts do let _ ← expr p (some .unknown)
      return .unknown
  | "QuantExpr" =>
    logical do
      if let some ps := f.child n "Params" then
        for p in f.nodes ps do
          if f.kind p != "ClosureParam" then continue
          let cx ← read
          let ty ← match (f.nodes p).find? (fun c => isType (f.kind c)) with
            | some t => pure (readTy cx.w (← scope) t)
            | none => fresh
          if let some domain := proofAnnotation f p then proposition domain
          if let some pat := (f.nodes p).find? (fun c => isPatternKind (f.kind c)) then
            pattern pat ty .val
      if let some body := parts.find? (fun c => f.kind c != "Params") then
        let _ ← expr body (some .prop)
    expect n .prop exp
    return .prop
  | "Hole" =>
    -- a hole where a proof is expected: the proof is found later
    if let some t := exp then
      if (← shallow t) == .proof then return .proof
    -- any other hole: what is expected, or a type inference may fix later,
    -- as a tuple's proof component in `Some((0, _))`. Nothing is inferred
    -- at a join, so a hole that inference does not make a proof is
    -- reported when the function is done (`types.tuple.dependent`)
    let t ← match exp with
      | some t => pure t
      | none => fresh
    modify fun st => { st with openHoles := st.openHoles.push (n, t, false) }
    return t
  -- `unfold!(f(args))`: a logical term of `f`'s result type, one layer
  -- of `f`'s body at `args` (`logic.unfold.application`)
  | "UnfoldExpr" =>
    let some c := parts[0]? | return .error
    if !(← get).logic then
      report "P0213" n
      logical (discard <| expr c none)
      return .error
    let t ← withReader (fun cx : BCx => { cx with opening := some c }) (logical (expr c exp))
    -- a logical constant is a call with no arguments (`const.logical`)
    let wNow := (← read).w
    let last := (← get).calls.head?
    let constant := f.kind c == "PathExpr" && match last with
      | some (m, sig) => m == c && wNow.files[sig.file]!.src.kind sig.node == "ConstItem"
      | none => false
    if f.kind c != "CallExpr" && f.kind c != "MethodCall" && !constant then
      report "P0249" c
      return .error
    if let some (m, sig) := (← get).calls.head? then
      if m == c then
        -- a trait member's body is its implementation's, chosen by the
        -- access rules (`logic.unfold.lookup`); a logical constant's is
        -- its initializer
        let w := (← read).w
        let hasBody := sig.logic &&
          (sig.traitOwner.isSome || w.hasBody sig
            || w.files[sig.file]!.src.kind sig.node == "ConstItem")
        if !hasBody then
          report "P0249" c
          return .error
        modify fun st => { st with unfolds := st.unfolds.push (c, sig, none) }
    return t
  | "DecideExpr" | "ClassicalExpr" =>
    -- `decide!(p)` and `classical!(p)` (`logic.decide`, `logic.classical`):
    -- the `bool` that is `true` exactly when a proposition holds
    if !(← get).logic then report "P0213" n
    logical do
      if let some p := parts[0]? then let _ ← expr p (some .prop)
    expect n .bool exp
    return .bool
  | "NamesExpr" =>
    let t ← namesForm n
    expect n t exp
    return t
  | "ProveExpr" | "AssumeExpr" =>
    if provesDue f n then return ← dueProof n exp
    logical do
      if f.kind n == "ProveExpr" then
        if let some p := parts[0]? then let _ ← expr p (some .prop)
        if let some w := parts[1]? then discard <| evidence w
      else if let some p := parts[0]? then let _ ← expr p (some .prop)
    -- The proof stage checks its proposition. A proof cannot supply a
    -- concrete runtime value, even when its enclosing body is trusted.
    if let some t := exp then
      match ← shallow t with
      | .unknown | .error | .var _ | .param _ | .assoc .. | .proof => pure ()
      | _ => report "P0200" n; return .error
    if let some t := exp then let _ ← unify t .proof
    return .proof
  -- `|x: A, ..| e` in logic: a function of the logic, typed
  -- `A -> .. -> B`; what is expected gives the types not written
  -- (`logic.fn.closure`). A closure where a proof is expected proves a
  -- `forall` or an implication, one parameter per binder
  -- (`logic.prop.forall`): the logical checker finds which proposition;
  -- a parameter not written with its type takes the one its uses give.
  | "ClosureExpr" =>
    let isProof ← match exp with
      | some e => pure ((← shallow e) == .proof)
      | none => pure false
    if let some e := exp then
      if ← asksForEvidence e then return ← evidenceClosure n e
    -- no call supplies what a `needs` lists here (`fn.closure.needs`)
    if isProof then
      if let some needs := f.child n "Needs" then report "P0200" needs
      let outer := (← get).hypotheses
      logical do
        if let some ps := f.child n "Params" then
          for p in f.nodes ps do
            if f.kind p != "ClosureParam" then continue
            let cx ← read
            let ty ← match (f.nodes p).find? (fun c => isType (f.kind c)) with
              | some t => pure (readTy cx.w (← scope) t)
              | none =>
                let ty ← fresh
                modify fun st => { st with hypotheses := ty :: st.hypotheses }
                pure ty
            if let some pat := (f.nodes p).find? (fun c => isPatternKind (f.kind c)) then
              pattern pat ty .val
        if let some body := parts.find? (fun c =>
            f.kind c != "Params" && f.kind c != "Needs" && !isType (f.kind c)) then
          let _ ← expr body (some .proof)
      modify fun st => { st with hypotheses := outer }
      return .proof
    -- A runtime statement can pass a logical function to a proof.
    -- Any other closure there is not typed here, but only what is expected
    -- says how it is called (`fn.capture.call`): a function pointer is what
    -- it becomes, and a type that no closure has is an error.
    if !(← get).logic then
      let logical ← match exp with
        | some e => pure ((← shallow e) matches .arrow ..)
        | none => pure false
      if !logical then closureNeeds n
      let some e := exp | return .unknown
      match ← shallow e with
      | .arrow .. => pure ()
      | .fnPtr ps .. =>
        -- its entries are no arguments, and a closure has none
        -- (`fn.pointer.from`)
        let (entries, params) := ps.partition (· matches .entry ..)
        if closureArity f n != params.length then report "P0201" n
        if !entries.isEmpty then report "P0226" n
        return e
      | known =>
        if !neverAClosure known then return .unknown
        report "P0200" n
        return .error
    if let some needs := f.child n "Needs" then report "P0200" needs
    logical do
      let mut expected := exp
      let mut params : Array Ty := #[]
      if let some ps := f.child n "Params" then
        for p in f.nodes ps do
          if f.kind p != "ClosureParam" then continue
          let given ← match expected with
            | some e => match ← shallow e with
              | .arrow a b => expected := some b; pure (some a)
              | _ => expected := none; pure none
            | none => pure none
          let cx ← read
          let ty ← match (f.nodes p).find? (fun c => isType (f.kind c)) with
            | some t =>
              let written := readTy cx.w (← scope) t
              applies t written
              -- a mismatch is reported here once: the closure is then of
              -- the type expected
              match given with
              | some a => expect t written (some a); pure a
              | none => pure written
            | none => match given with
              | some a => pure a
              | none => fresh
          if let some pat := (f.nodes p).find? (fun c => isPatternKind (f.kind c)) then
            pattern pat ty .val
          params := params.push ty
      let ret ← match parts.find? (fun c =>
            f.kind c != "Params" && f.kind c != "Needs" && !isType (f.kind c)) with
        | some body => match expected with
          | some r => let _ ← expr body (some r); pure r
          | none => expr body none
        | none => pure .unknown
      let ty := params.foldr (fun a b => Ty.arrow a b) ret
      expect n ty exp
      return ty
  | "TakeExpr" => return .unknown
  | "WitnessExpr" => buildProof n
  -- `e # (p, q)`: the call, with what the logic passes it
  | "WithPerms" =>
    -- `v # (p)` returning `v`: the function's `gives` (`fn.contract.return`)
    if (← get).returnTails.contains n then
      modify fun s => { s with returnTails := s.returnTails.filter (· != n) }
      let t ← expr parts[0]! exp
      returnEntries n
      return t
    -- `v # (p)` ending a loop's `else` block (`ops.loop.gives`)
    if let some (_, gives) := (← get).exitTails.find? (·.1 == n) then
      modify fun s => { s with exitTails := s.exitTails.filter (·.1 != n) }
      let t ← expr parts[0]! exp
      exitEntries n gives
      return t
    let t ← withReader (fun cx : BCx => { cx with contractCall := some (parts[0]!, n) }) (expr parts[0]! exp)
    if let some (_, ps) := (← get).pointerCalls.reverse.find? (·.1 == parts[0]!) then
      pointerArgs n (entriesOf ps false)
      return t
    -- not the newest one: a closure among the arguments has calls of its own
    if let some (c, s) := (← get).calls.find? (·.1 == parts[0]!) then contractArgs n c s
    return t
  | k =>
    unsupported k
    return .unknown

/-- `P<A>(e, ..)`: a declared proposition at its type arguments, written or
inferred, and its value arguments, each a term of its parameter's type
(`logic.prop.decl`). -/
partial def applyProp (n path : Nat) (key : String) (of : PropDecl) (args : Array Nat) : B Unit := do
  let types ← propTypes path key of
  if args.size != of.params.size then report "P0201" n
  for i in [:args.size] do
    let exp := (of.params[i]?).map (·.2.subst types)
    logical do let _ ← expr args[i]! exp

/-- The type arguments of the proposition `path` names: a self-reference
takes the declaration's own parameters (`logic.prop.decl.uniform`). -/
partial def propTypes (path : Nat) (key : String) (of : PropDecl) : B (Array Ty) := do
  let f ← file
  let w := (← read).w
  let own := (← get).declaring == some key
  let itself := (Array.range of.generics.size).map Ty.param
  let seg := ((f.nodes path).filter (f.kind · == "PathSeg")).back?
  let some written := seg.bind (f.child · "GenericArgs") |
    if own then return itself else instantiate of.generics
  let sc ← scope
  let nodes := f.nodes written
  let types := nodes.map (readTy w sc)
  if types.size != of.generics.size then report "P0201" path
  let types := (Array.range of.generics.size).map fun i => (types[i]?).getD .error
  if own then
    for i in [:types.size] do
      let t ← shallow types[i]!
      if t != .param i && t != .error then
        report "P0239" ((nodes[i]?).getD path)
        return itself
  return types

/-- The witnesses `values` of the arm `arm` of `decl`, built at `built`. -/
partial def armWitnesses (built : Nat) (decl : PropDecl) (arm : PropArm) (values : Array Nat) : B Unit := do
  let f ← file
  let types ← instantiate decl.generics
  logical do
    if values.size != arm.witnesses.size then
      report "P0201" ((f.child built "Args").getD built)
    for (a, (_, t)) in values.zip arm.witnesses do let _ ← expr a (some (t.subst types))
    for a in values.extract arm.witnesses.size values.size do
      let t ← expr a none
      let _ ← unify t .unknown

/-- `P::Arm` or `P::Arm(e, ..)` at `built` with no `@` after it: the proof
of the condition is always written (`logic.prop.build`). None where `d` is no
arm of a proposition. -/
partial def armWithoutProof (built : Nat) (d : RDef) (values : Array Nat) : B (Option Ty) := do
  let some (_, of, i) ← armNamed d | return none
  let some arm := (of.arms.getD #[])[i]? | return none
  armWitnesses built of arm values
  report "P0293" built
  return some .proof

/-- `P::Arm(e, ..) @ h` and `P::Arm(e, ..) @ (h1, .., hn)`: a proof of `P`
from the arm's witnesses and the proof of its condition, or one proof for
each of its parts (`logic.prop.build`). -/
partial def buildProof (n : Nat) : B Ty := do
  let f ← file
  let some built := (f.nodes n)[0]? | return .proof
  let call := f.kind built == "CallExpr"
  let path := if call then (f.nodes built)[0]! else built
  let given := ((f.child built "Args").map f.nodes).getD #[]
  let d ← match (segments f path).1.back? with
    | some t => nameOf t
    | none => pure .unresolved
  let some (_, of, i) ← armNamed d |
    let _ ← expr built none
    if d != .unresolved then report "P0200" built
    return .proof
  let some arm := (of.arms.getD #[])[i]? | return .proof
  -- `@ h` names a proof
  if let some h := ((f.children n).toList.dropWhile (f.kind · != "At")).find? (f.kind · == "Ident") then
    if let .loc d _ ← nameOf h then
      if let some l := (← get).locals[d]? then expect h l.ty (some .proof)
  let proofs := ((f.child n "Args").map f.nodes).getD #[]
  armWitnesses built of arm given
  logical do
    for h in proofs do let _ ← expr h (some .proof)
  if proofs.size > 1 && proofs.size != arm.parts then report "P0293" ((f.child n "Args").getD n)
  return .proof

/-- `P::Arm(w, ..) @ h` and `P::Arm(w, ..) @ (h1, .., hn)` against a proof
(`logic.prop.match`): the witnesses, and the proof of the condition or of
each part. False where `p` names no arm of a proposition. -/
partial def proofPattern (p : Nat) (t : Ty) : B Bool := do
  let f ← file
  let arm := armPattern f p
  let some (key, of, i) ← patternArm arm | return false
  let names : Array Nat := match f.kind p with
    | "WitnessPat" => ((f.children p).toList.dropWhile (f.kind · != "At")).toArray.filter
        (fun c => ["Ident", "Underscore"].contains (f.kind c))
    | "BindPat" => match (patternsIn f p)[1]? with
      | some h => #[(f.child h "Ident").getD h]
      | none => #[]
    | _ => #[]
  expect p .proof (some t)
  let some declared := (of.arms.getD #[])[i]? | return true
  let types ← match ← (← get).matched.mapM proved with
    | some (some (found, types)) =>
      if found == key then pure types
      else
        report "P0200" p
        instantiate of.generics
    | _ => instantiate of.generics
  let subs := if f.kind arm == "TupleStructPat" then patternsIn f arm else #[]
  if subs.size != declared.witnesses.size then report "P0201" arm
  for (sub, (_, w)) in subs.zip declared.witnesses do pattern sub (w.subst types) .val
  for h in names do
    if f.kind h != "Ident" then continue
    modify fun s => { s with locals := s.locals.insert h { ty := .proof, mode := .val, mutable := false } }
  if names.size > 1 && names.size != declared.parts then report "P0293" names[0]!
  return true

/-- The declared proposition the proof `e` is stated to prove, with its type
arguments, where `e` is a name whose `@(..)` is written. -/
partial def proved (e : Nat) : B (Option (String × Array Ty)) := do
  let f ← file
  let some stated ← statedProposition e | return none
  let some inner := f.child stated "PathType" <|> f.child stated "ParenExpr" | return none
  let mut path := inner
  while f.kind path == "ParenExpr" do path := (f.nodes path)[0]!
  if f.kind path == "CallExpr" then path := (f.nodes path)[0]!
  let some (key, of) ← propNamed path | return none
  -- its own errors are reported where it is written
  let before ← get
  let types ← propTypes path key of
  modify fun s => { s with errors := before.errors, errorNodes := before.errorNodes }
  return some (key, types)

/-- `@( P )`: `P` is a proposition (`logic.prop`). One named by a path,
`@Name(..)`, is a declared `prop`, checked with proofs. -/
partial def proposition (n : Nat) : B Unit := do
  let f ← file
  -- an associated type written with index terms: each is logical code, of
  -- its parameter's type
  let cx ← read
  if let some terms := indexTerms f cx.w.files[cx.fi]!.names n then
    let params : Array Ty := match readTy cx.w (← scope) n with
      | .assoc key name _ => (indexParameters cx.w key name)
      | _ => #[]
    for i in [:terms.size] do
      let exp := if params.size == terms.size then some params[i]! else none
      logical do let _ ← expr terms[i]! exp
    return
  -- `Share<C>(asset, stake)`: `asset` is logical code of type `Asset<C>`
  -- and `stake` of type `C` (`perm.deed`)
  if valueIndexed f cx.w.files[cx.fi]!.names n then
    if let some (key, of) ← propNamed n then
      applyProp n n key of (((f.child n "ValueArgs").map f.nodes).getD #[])
      return
    match readTy cx.w (← scope) n, f.child n "ValueArgs" with
    | .adt "Share" [c], some args =>
      let asset := match cx.w.lang.get? "asset" with
        | some key => Ty.adt key [c]
        | none => .unknown
      for (term, ty) in (f.nodes args).zip #[asset, c] do
        logical do let _ ← expr term (some ty)
    | .adt key actuals, some args =>
      if let some record := cx.w.adts[key]? then
        for (term, (_, ty)) in (f.nodes args).zip record.indices do
          logical do let _ ← expr term (some (ty.subst actuals.toArray))
    | _, _ => pure ()
    return
  -- `@Name(e, ..)`: a declared `prop` applied to its arguments
  if let some path := f.child n "PathType" then
    if let some (key, of) ← propNamed path then
      if (f.child path "ValueArgs").isNone then
        applyProp path path key of #[]
        return
    if valueIndexed f cx.w.files[cx.fi]!.names path then
      proposition path
      return
  -- `@p`: a name of a value, a parameter or an index, that is the
  -- proposition; a declared `prop` is checked with proofs
  if let some path := f.child n "PathType" then
    let toks := pathToks f path
    if toks.size == 1 then
      if let .loc d _ ← nameOf toks[0]! then
        if (← get).locals.contains d
            || (← scope).generics.any (fun g => g.decl == d && g.kind == .logical) then
          logical do
            let t ← pathValue path
            expect path t (some .prop)
            record path t
          return
  -- `@true` and `@false` are `@(true)` and `@(false)` (`syntax.type.proof`)
  let some p := (f.child n "ParenExpr").orElse (fun _ => f.child n "Lit") | return
  logical do let _ ← expr p (some .prop)

/-- The named components of the tuple types written in `ty`, as locals of
the propositions after them (`types.tuple.dependent`). -/
partial def bindComponents (ty : Nat) : B Unit := do
  let f ← file
  if f.kind ty == "TupleType" then
    for p in f.nodes ty do
      -- a part without a name can be a tuple type whose own parts have names
      if f.kind p != "Param" then
        bindComponents p
        continue
      let some t := (f.nodes p).find? (fun c => isType (f.kind c)) | continue
      bindComponents t
      let some name := f.child p "Ident" | continue
      let lowered := readTy (← read).w (← scope) t
      modify fun s => { s with locals := s.locals.insert name { ty := lowered, mode := .val, mutable := false, origin := .exempt } }
  else
    for c in f.nodes ty do bindComponents c

/-- The propositions written in a type in a body. -/
partial def propositions (t : Nat) : B Unit := do
  let f ← file
  let cx ← read
  bindComponents t
  let found := if f.kind t == "ProofType" then #[t]
    else propositionsIn f cx.w.files[cx.fi]!.names t
  for p in found do proposition p

partial def literal (n : Nat) (exp : Option Ty) (negative : Bool := false) : B Ty := do
  let f ← file
  let tokens := f.children n
  let some tok := tokens.back? | return .error
  let t ← match f.kind tok with
    | "Int" => match suffix (f.text tok) with
      | some s => pure (if s.startsWith "f" then Ty.float (if s == "f32" then 32 else 64) else .int s)
      | none => do
        let v ← fresh .int
        if (← get).logic then
          modify fun st => { st with logicLiterals := st.logicLiterals.push (v, negative) }
          if let .var i := v then
            modify fun st => { st with numerals := st.numerals.insert i }
        pure v
    | "Float" => match suffix (f.text tok) with
      | some "f32" => pure (Ty.float 32)
      | some _ => pure (Ty.float 64)
      | none => fresh .float
    | "True" | "False" => pure Ty.bool
    | "Char" => pure (if (f.text tok).startsWith "b'" then .int "u8" else .char)
    | "Str" =>
      let spelling := f.text tok
      if spelling.startsWith "b\"" then pure (Ty.slice (.int "u8"))
      else if spelling.startsWith "\"" || spelling.startsWith "r\"" then do
        let ctx ← read
        pure <| (exp.filter (computingName ctx.w ctx.sig)).getD Ty.str
      else pure Ty.unknown
    | _ => pure Ty.unknown
  expect n t exp
  if f.kind tok == "Int" then
    if let some magnitude := intValue (f.text tok) then
      modify fun s => { s with literals := s.literals.push (n, t, magnitude, negative) }
  return t

/-- The arguments of the type expected of a variant of `key`, if one is a
function pointer: a function's name in the payload is checked against it, so
it gives the function's address (`fn.pointer.from`). -/
partial def functionArguments (key : String) (exp : Option Ty) : B (Option (Array Ty)) := do
  let some e := exp | return none
  let .adt found args ← shallow e | return none
  if found != key then return none
  for t in args do
    if (← shallow t) matches .fnPtr .. then return some args.toArray
  return none

/-- The name of a function where a function pointer is expected: its
address, at the type its signature gives (`fn.pointer.from`,
`fn.pointer.extern`, `trust.abi.pointer`). -/
partial def functionPointer (n last : Nat) (s : FnSig) (ext : Bool) (e : Ty) : B Ty := do
  let df := (← read).w.files[s.file]!.src
  if (df.has s.node "Extern" || isImported df s.node) != ext then
    report "P0200" last
    return .error
  if s.logic || s.owner.isSome || s.traitOwner.isSome || unsaidContract (← read).w s ||
      (ext && df.has s.node "Gives") || s.retMode != .val || s.generics.any (·.kind != .type) then
    report "P0226" last
    return .error
  -- `gen.any.fn-address`
  functionAddress n
  let f ← file
  let vs ← genericArguments n s (segments f n).2
  let ps := s.params.toList.map fun p => match p.mode with
    | .val => p.ty.subst vs
    | .shr => Ty.lent (p.ty.subst vs) false
    | .mut => Ty.lent (p.ty.subst vs) true
  let sc : TyScope := { file := s.file, generics := s.generics, selfTy := s.owner, traitContext := s.traitContext }
  let w := (← read).w
  let entries := [("Needs", false), ("Gives", true)].flatMap fun (clause, gives) =>
    (contractItems df s.node clause).toList.map fun e =>
      let ty : Ty := match (df.nodes e).find? (fun c => isType (df.kind c)) with
        | none => .unknown
        | some t => if (proofAnnotation df e).isSome then .proof else
          match modeTy w sc t with
          | (.val, t) => t
          | (.shr, t) => .lent t false
          | (.mut, t) => .lent t true
      Ty.entry (ty.subst vs) gives
  let t := Ty.fnPtr (ps ++ entries) (s.ret.subst vs) ext
  expect n t (some e)
  if !s.generics.isEmpty then
    modify fun st => {st with requirements := st.requirements.push (n,s,vs)}
  return t

/-- The name of a logic function where a logical function is expected, or
after `by`: a value of the type `A -> .. -> B` that its signature gives
(`logic.fn.closure`). A function's own body calls it directly, so that its
termination is checked; only a strategy may name itself. -/
partial def logicFunction (n : Nat) (s : FnSig) (e : Ty) : B Ty := do
  let df := (← read).w.files[s.file]!.src
  if !s.logic || df.has s.node "Needs" || df.has s.node "Gives" || s.owner.isSome ||
      s.traitOwner.isSome || s.generics.any (·.kind != .type) || s.params.isEmpty ||
      s.params.any (·.mode != .val) || s.retMode != .val then
    report "P0200" n
    return .error
  let own := (← read).sig
  if s.file == own.file && s.node == own.node && !(← asksForEvidence e) then
    report "P0200" n
    return .error
  let f ← file
  let vs ← genericArguments n s (segments f n).2
  let t := s.params.foldr (fun p r => Ty.arrow (p.ty.subst vs) r) (s.ret.subst vs)
  expect n t (some e)
  if !s.generics.isEmpty then
    modify fun st => {st with requirements := st.requirements.push (n,s,vs)}
  return t

/-- Whether `t` is what `by` asks for, not yet known to be a proof or a
strategy. -/
partial def asksForEvidence (t : Ty) : B Bool := do
  match ← shallow t with
  | .var i => return (← get).vkinds[i]! == .evidence
  | _ => return false

/-- `e` of `by e`: a proof, or a strategy, a function from `Goal` to
`Option<Proof>`, which its type alone tells (`logic.prove.strategy`).
Whether it is a strategy. -/
partial def evidence (e : Nat) : B Bool := do
  let f ← file
  let asked ← if f.kind e == "Hole" then pure .proof else fresh .evidence
  let found ← logical (expr e (some asked))
  let w := (← read).w
  match ← shallow found with
  | .proof | .unknown | .error | .never => return false
  | .var _ =>
    if !(← unify found .proof) then report "P0200" e
    return false
  | .arrow goal result =>
    if let .adt key _ ← shallow goal then
      if w.lang.get? "proof.goal" == some key then
        if let (some option, some proof) := (w.lang.get? "option", w.lang.get? "proof.proof") then
          if !(← unify result (.adt option [.adt proof []])) then report "P0200" e
        return true
    report "P0200" e
    return false
  | _ =>
    report "P0200" e
    return false

/-- A closure after `by`: a strategy when its only parameter is written
`g: Goal`, unless its body is a proof. Any other proves a `forall` or an
implication. -/
partial def evidenceClosure (n : Nat) (exp : Ty) : B Ty := do
  let f ← file
  let cx ← read
  let params := match f.child n "Params" with
    | some ps => (f.nodes ps).filter (f.kind · == "ClosureParam")
    | none => #[]
  let written := if params.size == 1 then
      (f.nodes params[0]!).find? (fun c => isType (f.kind c))
    else none
  let goal ← match written with
    | some t => pure (readTy cx.w (← scope) t)
    | none => pure .unknown
  let isGoal := match goal with
    | .adt key _ => cx.w.lang.get? "proof.goal" == some key
    | _ => false
  let ty ← if isGoal then do
      let body ← fresh .evidence
      let arrow := Ty.arrow goal body
      let was := (← get).namesAllowed
      modify fun st => { st with namesAllowed := true }
      discard <| expr n (some arrow)
      modify fun st => { st with namesAllowed := was }
      match ← shallow body with
      | .proof => pure .proof
      | .var _ => do discard <| unify body .proof; pure .proof
      | _ => pure arrow
    else expr n (some .proof)
  discard <| unify exp ty
  return ty

/-- `prove!(_) by e` (`logic.prove.due`), against what is expected where it
stands. -/
partial def dueProof (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  -- nothing says how to prove what is due
  let some by_ := (f.nodes n)[1]? | report "P0270" n; return .proof
  if f.kind by_ == "Hole" then
    report "P0270" n
    return .proof
  let t ← match exp with
    | none => do report "P0270" n; pure .proof
    | some t =>
      if ← asksForEvidence t then
        discard <| unify t .proof
        pure .proof
      else
        modify fun st => { st with openHoles := st.openHoles.push (n, t, true) }
        pure t
  discard <| evidence by_
  return t

/-- `names!(f, ..)` (`logic.strategy.names`), a `List<Name>`: written in a
closure that is the strategy after `by`, with 32 names at most. -/
partial def namesForm (n : Nat) : B Ty := do
  let f ← file
  let w := (← read).w
  let names := f.nodes n
  if !(← get).namesAllowed then report "P0327" n
  if names.size > 32 then report "P0327" n
  for name in names do strategyName name
  match w.lang.get? "list", w.lang.get? "proof.name" with
  | some list, some name => return .adt list [.adt name []]
  | _, _ => return .unknown

/-- A name of `names!` is a logic fn: a lemma, which may be named wherever
it may be called, or a definition, which may be named only where `unfold!`
may open it. -/
partial def strategyName (n : Nat) : B Unit := do
  let f ← file
  let cx ← read
  let w := cx.w
  let known := fun (i : Option Nat) => match i with
    | some i => NamedFn.fn i none
    | none => .other
  let named ← match f.kind n with
    | "PathExpr" => do
      let toks := pathToks f n
      let some last := toks.back? | return
      match ← nameOf last with
      | .loc d _ => pure (known w.localFns[keyOf w.files[cx.fi]! d]?)
      | .item key => pure (known w.fnOf[key]?)
      | .member => namedMember toks
      | .unresolved => return
      | _ => pure .other
    | "QualifiedExpr" => do
      match ← qualifiedMember n with
      | some m => pure (if m.selected.isSome then .fn m.declared m.selected else .member)
      | none => pure .reported
    | _ => pure .other
  let (i, selected) ← match named with
    | .fn i selected => pure (i, selected)
    | .member | .other => report "P0249" n; return
    | .reported | .unknown => return
  let s := w.fns[i]!
  if !s.logic then
    report "P0249" n
    return
  let df := w.files[s.file]!.src
  if s.retMode == .val && s.ret == .proof then
    let isPerm : Ty → Bool
      | .adt key _ => w.kinds[key]? == some "PermItem"
      | _ => false
    -- an entry of `needs` that is no proof is a permission
    let entries := match df.child s.node "Needs" with
      | some needs => (df.nodes needs).any fun e =>
          !((df.nodes e).any (df.kind · == "ProofType")) && df.kind e != "ProofType"
      | none => false
    let permission := (s.receiver.any (·.1 != .val)) ||
      s.params.any (fun p => p.mode != .val || isPerm p.ty) || entries
    let default := selected.any fun j => !supplies w w.instances[j]! s.name
    if permission || default then report "P0249" n
    return
  if s.traitOwner.isNone && !w.hasBody s then
    report "P0249" n
    return
  modify fun st => { st with unfolds := st.unfolds.push (n, s, selected) }

/-- The function a path of `names!` names through a type, found as a call of
the path finds it. -/
partial def namedMember (toks : Array Nat) : B NamedFn := do
  let f ← file
  let cx ← read
  let w := cx.w
  let some last := toks.back? | return .other
  if toks.size < 2 then return .other
  let name := f.text last
  let base ← nameOf toks[toks.size - 2]!
  let receiver ← match base with
    | .item key => match w.adts[key]? with
      | some a => pure (Ty.adt key (← a.generics.toList.mapM fun _ => fresh))
      | none => return .member
    | .selfType => match (← scope).selfTy with
      | some t => pure t
      | none => return .other
    | .loc _ _ => return .member
    | .builtin "prim" integer =>
      if intNames.contains integer then pure (.int integer) else return .other
    | _ => return .other
  let (own, legacy) := match receiver with
    | .adt key _ => ((w.methods[key]?).getD #[], #[])
    | .int integer =>
      ((w.intMethods[integer]?).getD #[], (w.intIfaceMethods[integer]?).getD #[])
    | _ => (#[], #[])
  match receiver with
  | .param _ | .assoc .. => return .member
  | _ => pure ()
  let candidates ← concreteMembers last receiver name own legacy true
  let candidates := match receiver with
    | .adt .. => preferInherent w cx.fi true candidates
    | _ => candidates
  if (oneTraitMember w candidates).isSome then return .member
  match candidates with
  | #[(i, selected)] =>
    checkVisibility w.fns[i]!.vis w.fns[i]!.visFile last
    return .fn i selected
  | #[] =>
    if (modelTraitMember w name).isSome then return .other
    if unknownTraitMaySupply w receiver then return .unknown
    report "P0203" last
    return .reported
  | _ =>
    report "P0219" last
    return .reported

/-- A path used as a value. -/
partial def pathValue (n : Nat) (mexp : Option Ty := none) : B Ty := do
  let f ← file
  let w := (← read).w
  let some last := (pathToks f n).back? | return .error
  match ← nameOf last with
  | .loc d k =>
    match (← get).locals[d]? with
    | some l => return l.ty
    | none =>
      -- a type parameter is not a value; a constant one is a value of the
      -- type it is declared with (`types.param.const.value`)
      if k == "generic" then
        let gens := (← scope).generics
        if (gens.find? (·.decl == d)).map (·.kind) == some .type then
          report "P0209" last
          return .error
        -- a logical parameter is a value of the type it is declared with,
        -- `p: Prop`
        if let some g := gens.find? (fun g => g.decl == d && g.kind == .logical) then
          if let some bound := g.boundNodes[0]? then
            if let some path := f.child bound "PathType" then
              return readTy w (← scope) path
        if let some path := (f.constParam d).bind (f.child · "PathType") then
          return readTy w (← scope) path
      return .unknown
  | .item key =>
    if w.kinds[key]? == some "MacroItem" then
      report "P0274" last
      return .error
    -- a logical constant: a call of it (`const.logical`)
    if let some i := w.fnOf[key]? then
      let sig := w.fns[i]!
      if sig.logic && w.files[sig.file]!.src.kind sig.node == "ConstItem" then
        modify fun st => { st with calls := (n, sig) :: st.calls }
        return sig.ret
    match w.values[key]? with
    | some t =>
      -- what lies in its cells may change between two uses of its name
      if (← get).logic && sharedStatic w key then report "P0230" n
      return t
    | none =>
      if let some of := propDecl w key then
        applyProp n n key of #[]
        return .prop
      if w.fnOf.contains key then
        functionAddress n
        return .unknown
      -- a tuple struct's constructor as a function (`types.struct.tuple.constructor`):
      -- every field a runtime field, visible here; function pointer types
      -- are not checked by this stage
      if let some a := (w.adts[key]?).filter (·.tuple) then
        if a.fields.any (·.logical) then
          report "P0209" last
          return .error
        let here := (← read).fi
        if let some fl := a.fields.find? (fun fl => !visibleFrom w fl.vis a.file here) then
          checkVisibility fl.vis a.file last
          return .error
        return .unknown
      -- a type, where a value is needed (`P0209`)
      if w.adts.contains key || w.kinds[key]? == some "TypeItem" ||
         w.kinds[key]? == some "TraitItem" then
        report "P0209" last
        return .error
      return .unknown
  | .variant key v =>
    match w.adts[key]? with
    | some a =>
      match a.variants[v]? with
      | some (_, []) =>
        let (args, model) ← builtArguments n key a.generics mexp
        match model, mexp with
        | some _, some e => return e
        | _, _ => return .adt key args.toList
      | some _ =>
        -- a variant that holds a payload is written with it
        report "P0209" last
        return .error
      | none => return .unknown
    | none => return (← armWithoutProof n (.variant key v) #[]).getD .unknown
  -- the propositions `False` and `True`
  | .planned "logical" "False" | .planned "logical" "True" => return .prop
  | .builtin "prim" _ | .selfType =>
    report "P0209" last
    return .error
  | .member =>
    let some qualifier := (pathToks f n).pop.back? | return .unknown
    -- `Self` is the type of the implementation the code is in
    let named ← nameOf qualifier
    let sc ← scope
    let own := if named == .selfType then sc.selfTy else none
    let head : Option RDef := match own with
      | some (.adt key _) => some (RDef.item key)
      | _ => typeHead w named
    let some base := head | return .unknown
    let segment := ((f.nodes n).filter (f.kind · == "PathSeg")).pop.back?
    let written ← match own, segment.bind (f.child · "GenericArgs"), base with
      | some t, _, _ => pure (some t)
      | none, some args, .item key =>
        let generics := ((w.adts[key]?).map (·.generics)).getD #[]
        pure (some (Ty.adt key ((argNodes f args).mapIdx fun i a =>
          readTraitArgument w sc generics[i]? a).toList))
      | _, _, _ => pure none
    let some c := w.inherentConsts.find? (fun c => c.base == base && c.name == f.text last) | do
      if let .item key := base then
        let fi := (← read).fi
        let members := ((w.methods[key]?).getD #[]).filter (w.fns[·]!.name == f.text last)
        if members.any (reaches w fi) then return .unknown
        if let some (of, params, ret) ← measureOf key written last then
          -- which type it is about, for the stages after this one
          record qualifier of
          return params.foldr .arrow ret
      if ConstCx.hasFunction w base (f.text last) then return .unknown
      report "P0203" last
      return .error
    checkVisibility c.vis c.file last
    if let some actual := written then
      if !receiverMayMatch w c.head actual then
        report "P0203" n
        return .error
    let args ← instantiate c.generics
    if let some actual := written then
      let _ ← unify (c.head.subst args) actual
    if let some i := c.logicFn then
      modify fun st => { st with calls := (n, w.fns[i]!) :: st.calls }
    return c.ty.subst args
  | .module | .unresolved => return .error
  | _ => return .unknown

/-- A block: its statements, and the value of the last if it is an
expression with no `;` after it. A non-tail block-form expression without
`;` must return unit normally; divergence is allowed (T7). -/
partial def block (n : Nat) (exp : Option Ty) (res : Bool := false) : B Ty := do
  let parent := (← get).lexicalBlock
  modify fun st => { st with lexicalBlock := some n }
  let t ← blockInner n exp res
  modify fun st => { st with lexicalBlock := parent }
  let f ← file
  -- `let P::Arm(w) @ h = e;` is a match whose arm is the rest; without
  -- witnesses it only names proofs (`logic.prop.match.let`)
  if ← (f.nodes n).anyM (fun c => do
      if f.kind c != "LetStmt" then return false
      (patternsIn f c).anyM takesWitness) then
    proofGivesValue (((f.nodes n).back?).getD n) t
  endOpened n t (f.elems[n]!.next - 1)
  return t

partial def blockInner (n : Nat) (exp : Option Ty) (res : Bool) : B Ty := do
  let f ← file
  let stmts := (f.nodes n).filter (fun c => !itemKinds.contains (f.kind c))
  let mut value : Ty := unit
  let mut diverges := false
  let mut unreached := false
  for i in [0:stmts.size] do
    let s := stmts[i]!
    let last := i + 1 == stmts.size
    -- `ops.reachable`: the first statement after one that cannot finish
    let runs := match f.kind s with
      | "ExprStmt" => (f.nodes s).size > 0
      | _ => true
    if diverges && runs && !unreached then
      unreached := true
      report "P0255" s
    match f.kind s with
    | "LetStmt" =>
      if ← letStmt s then diverges := true
    | "ExprStmt" =>
      let some e := (f.nodes s)[0]? | continue
      let semi := f.has s "Semi"
      if last && !semi then
        value ← exprR e exp res
      else
        let t ← expr e none
        if !semi && blockLike.contains (f.kind e) then expect e t (some unit)
        else if !(← get).logic then
          modify fun st => { st with ignored := st.ignored.push (e, t) }
        if (← shallow t) == .never then diverges := true
    | k => unsupported k
  let lastIsValue := match stmts.back? with
    | some s => f.kind s == "ExprStmt" && !f.has s "Semi"
    | none => false
  if lastIsValue then return value
  let t := if diverges then Ty.never else unit
  -- a block that ends without a value is reported where it ends
  let before := (← get).errors.size
  expect (f.elems[n]!.next - 1) t exp
  -- that error says what to do about the value of a last `e;`
  if (← get).errors.size > before then
    if let some s := stmts.back? then
      if f.kind s == "ExprStmt" then
        let e := (f.nodes s)[0]?
        modify fun st => { st with ignored := st.ignored.filter (some ·.1 != e) }
  return t

/-- Whether evaluating this binding prevents the following statement from
running. The annotation classifies the bound value, not initializer control. -/
partial def letStmt (n : Nat) : B Bool := do
  let f ← file
  let cx ← read
  let parts := f.nodes n
  let pat := parts.find? (fun c => isPatternKind (f.kind c))
  let ann := parts.find? (fun c => isType (f.kind c))
  let init := parts.find? (fun c => some c != pat && some c != ann && f.kind c != "PermBinds")
  let init := init.filter (fun c => !((f.children n).toList.dropWhile (fun x => f.kind x != "Else")).contains c)
  -- a `Some` in the stated type hides the value (`gen.some.let`): the
  -- initializer is checked with each binder a variable, and the local has
  -- each binder's opaque type
  let logicLet := (← get).logic
  let annTy := ann.map (readTy cx.w { (← scope) with someAt := if logicLet then .no else .value } ·)
  let mut hiddenAs : Option Ty := none
  let mut annTy := annTy
  if let (some a, some t) := (ann, annTy) then
    if let some (checked, bound) ← letSome t a then
      annTy := some checked
      hiddenAs := some bound
  if let some a := ann then
    for (code, pos) in typeErrors cx.w cx.fi a (some (← scope)) do report code pos
    if let some t := annTy then applies a t
    propositions a
  let mut t := Ty.unknown
  let mut mode := Mode.val
  let mut diverges := false
  match init with
  | some e =>
    if f.kind e == "RefExpr" then
      -- `let r = &p;` names a place (`values.alias`)
      if f.has e "Mut" then changesPlace (f.nodes e)[0]!
      t ← expr (f.nodes e)[0]! annTy
      mode := if f.has e "Mut" then .mut else .shr
      -- only a place is named (`values.alias`, `P0220`)
      if (← placeRoot (f.nodes e)[0]!).isNone then report "P0220" e
      else if mode == .mut then changeable (f.nodes e)[0]! e
    else
      -- the expected `Snap` gives the literal's fields their views, so the
      -- literal is checked in logic, with its proof fields
      let snapshot ← match annTy with
        | some a => pure (f.kind e == "StructExpr" && (← shallow a) matches .snap (.adt ..))
        | none => pure false
      let found ← if snapshot then logical (expr e annTy) else expr e annTy
      diverges := (← shallow found) == .never
      -- a closure type is not one of the types here: the value is compared
      -- with what is written
      if let some form := ann then
        if f.kind form == "ClosureType" then
          let params := (f.nodes form).foldl (fun k c => if f.kind c == "Param" then k + 1 else k) 0
          if f.kind e == "ClosureExpr" then
            if closureArity f e != params then report "P0201" e
          else if neverAClosure (← shallow found) then report "P0200" e
      t := annTy.getD found
      -- a pattern that takes apart a place reached through a local held
      -- by `&` or `&mut` matches it in that mode, as `match` does
      -- (`ops.pat.modes`); a plain name still takes the value
      if let some p := pat then
        if f.kind p != "IdentPat" then mode ← heldMode (some e) .val
  | none =>
    t ← match annTy with
      | some a => pure a
      | none => fresh
  if let some b := hiddenAs then t := b
  if mode == .val && (t matches .adt ..) && unsizedType cx.w t then
    report "P0263" ((ann <|> pat).getD n)
  -- `let p = e else { b };` (`ops.match.let-else`): `b` must not finish
  let otherwise := ((f.children n).toList.dropWhile (fun c => f.kind c != "Else")).find?
    (fun c => !f.isToken c)
  if let some b := otherwise then
    let bt ← expr b none
    match ← shallow bt with
    | .never | .error => pure ()
    | _ => report "P0200" (((f.children b).back?).getD b)
  if let some p := pat then
    let matched := (← get).matched
    modify fun s => { s with matched := init }
    pattern p t mode
    modify fun s => { s with matched }
    if let (some a, some tok) := (ann.filter (f.kind · == "ProofType"), f.child p "Ident") then
      if f.kind p == "IdentPat" then modify fun s => { s with stated := s.stated.insert tok a }
    if mode == .val then requireConsumedKept init .val p t
    if otherwise.isSome then requireRefutable p t else requireIrrefutable p t
    -- `let x;` is given its value later
    if init.isNone then
      if let some tok := f.child p "Ident" then
        modify fun s => { s with locals := s.locals.modify tok fun l => { l with later := true } }
  -- `let r # (e) = loop gives(..) { .. };`: the loop's proofs (`ops.loop.gives`)
  if let some e := init then
    if ["LoopExpr", "WhileExpr", "ForExpr"].contains (f.kind e) then
      if let some b := f.child n "PermBinds" then
        if let (some named, some g) := (f.child b "NamedPerms", f.child e "Gives") then
          let _ ← loopLabels named g
      bindProofNames (f.child n "PermBinds")
    else if let some b := f.child n "PermBinds" then outputNames b e
  -- `h: let p = e else { .. };` (`ops.match.named.let`)
  if let some h := f.child n "Ident" then
    modify fun s => { s with locals := s.locals.insert h { ty := .proof, mode := .val, mutable := false } }
    if let some e := init then namedLetValue h e
  return diverges

partial def ifExpr (n : Nat) (exp : Option Ty) (res : Bool) : B Ty := do
  let f ← file
  let parts := f.nodes n
  -- the condition is a `bool`, in logical code too (`logic.if`); a
  -- proposition is decided with `decide!` (`logic.decide`)
  if (← get).logic then
    let found ← expr parts[0]! none
    if (← shallow found) == .prop then report "P0200" parts[0]!
    else expect parts[0]! found (some .bool)
  else
    let _ ← expr parts[0]! (some .bool)
  conditionLinks n parts[0]!
  match parts[2]? with
  | none =>
    -- No statement is emitted on the false path. A true branch
    -- produces code for a unit block, including when never selected.
    let mut t := unit
    if f.has n "Dollar" && computesCode (← read).w (← read).sig then
      let some key := (← read).w.lang["macros.expr"]? | return .error
      t := .adt key [unit]
    let _ ← expr parts[1]! (some t)
    expect n t exp
    return t
  | some els =>
    let a ← exprR parts[1]! exp res
    if (← shallow a) == .never then return ← exprR els exp res
    let _ ← exprR els (some (exp.getD a)) res
    return a

partial def withLoop (id : Option Nat) (gives : Option Nat) (k : B Unit) : B (Bool × Unit) := do
  modify fun s => { s with loops := id :: s.loops, broke := false :: s.broke,
                           loopGives := gives :: s.loopGives }
  k
  let broke := (← get).broke.head!
  modify fun s => { s with loops := s.loops.tail, broke := s.broke.tail,
                           loopGives := s.loopGives.tail }
  return (broke, ())

/-- The body of `while` or `for` and its `else` block: the loop's value is
what its `break`s give and what the `else` block gives, `()` with none
(`ops.loop.gives`). -/
partial def loopValue (n : Nat) (body els : Option Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let gives := f.child n "Gives"
  if let some g := gives then loopGives g
  let v ← fresh
  if let some t := exp then let _ ← unify v t
  let id := match v with | .var i => some i | _ => none
  let (broke, _) ← withLoop id gives (do if let some b := body then let _ ← expr b (some unit))
  -- the `else` block's tail `v # (p)` passes the loop's entries
  if let some t := els.bind (exitTail f) then
    modify fun s => { s with exitTails := (t, gives) :: s.exitTails }
  let set := exp.isSome || broke
  match els with
  | some e =>
    if set then
      let t ← expr e (some v)
      if (← shallow v) == .never then return t
      return v
    else expr e none
  | none =>
    if set then
      expect n unit (some v)
      -- a value only a `break` gave is not the loop's
      return if exp.isSome then v else unit
    else return unit

/-- A loop's `gives`: each proof's proposition (`ops.loop.gives`). -/
partial def loopGives (g : Nat) : B Unit := do
  let f ← file
  for entry in (f.nodes g).filter (fun c => f.kind c == "ContractItem") do
    if let some t := (f.nodes entry).find? (fun c => isType (f.kind c)) then propositions t

/-- `break # (p, ..)` or `break # {h: p}`, and the tail `v # (p)` of a
loop's `else` block: entries of the loop's `gives`, each a proof
(`ops.loop.gives`). -/
partial def exitEntries (w : Nat) (gives : Option Nat) : B Unit := do
  let f ← file
  let some g := gives | report "P0201" w
  let expected := ((f.nodes g).filter (fun c => f.kind c == "ContractItem")).size
  let args ← match f.child w "Args" with
    | some list =>
      let args := f.nodes list
      if args.size != expected then report "P0201" list
      pure args
    | none => match f.child w "NamedPerms" with
      | some l => do
        let slots := (← loopLabels l g).getD #[]
        pure (slots.filterMap id |>.filterMap (fun e => (f.nodes e)[0]?))
      | none => pure #[]
  for a in args do logical do let _ ← expr a (some .proof)

/-- The name at token `t` is of a proof. -/
partial def bindProof (t : Nat) : B Unit :=
  modify fun s => { s with locals := s.locals.insert t { ty := .proof, mode := .val, mutable := false } }

/-- The name `t` of a permission of type `ty` that a call gives. -/
partial def bindGiven (t : Nat) (ty : Ty) : B Unit :=
  modify fun s => { s with locals := s.locals.insert t { ty, mode := .val, mutable := false } }

/-- The type of the entry `entry` of `s`, at the type arguments of the call
`call`. -/
partial def entryType (call : Nat) (s : FnSig) (entry : Nat) : B (Mode × Ty) := do
  let w := (← read).w
  let df := w.files[s.file]!.src
  let some t := (df.nodes entry).find? (fun c => isType (df.kind c)) | return (.val, .unknown)
  let vs := (((← get).requirements.reverse.find? (·.1 == call)).map (·.2.2)).getD #[]
  let sc : TyScope := { file := s.file, generics := s.generics, selfTy := s.owner, traitContext := s.traitContext }
  let (m, t) := modeTy w sc t
  return (m, t.subst vs)

/-- The entries of a function's `gives` block. -/
partial def givenEntries (s : FnSig) : B (Array Nat) := do
  let df := (← read).w.files[s.file]!.src
  return match df.child s.node "Gives" with
    | some g => (df.nodes g).filter (df.kind · == "ContractItem")
    | none => #[]

/-- The entries `h: p` of `# {h: p, ..}` in the order of the `gives` of
`s`, or none where a name is missing, unknown or repeated, which is
reported as `code`. -/
partial def entryLabels (code : String) (list : Nat) (s : FnSig) : B (Array (Option Nat)) := do
  let df := (← read).w.files[s.file]!.src
  labelSlots code list ((← givenEntries s).map fun e => (df.child e "Ident").map df.text)

/-- `entryLabels` for entries with these labels. -/
partial def labelSlots (code : String) (list : Nat) (labels : Array (Option String)) :
    B (Array (Option Nat)) := do
  let f ← file
  let mut slots : Array (Option Nat) := labels.map fun _ => none
  for e in (f.nodes list).filter (f.kind · == "PermEntry") do
    let some lb := f.child e "Ident" | report code e; return #[]
    let some i := labels.findIdx? (· == some (f.text lb)) | report code lb; return #[]
    if slots[i]!.isSome then report code lb; return #[]
    slots := slots.set! i (some e)
  return slots

/-- `e` without the entries passed to it or parentheses around it, which make
no difference to what a `let` names (`fn.contract.explicit`). -/
partial def outermost (e : Nat) : B Nat := do
  let f ← file
  if ["WithPerms", "ParenExpr"].contains (f.kind e) then
    if let some inner := (f.nodes e)[0]? then return ← outermost inner
  return e

/-- The local declared inside the form `form` that the proof `p`, given by a
call there, is about: the call's argument for a parameter that the proof
mentions. -/
partial def mentionsLocalOf (form : Nat) (p : Passed) : B Bool := do
  let f ← file
  let some (call, s) := (← get).calls.find? (·.1 == p.call) | return false
  let names := (← read).w.files[s.file]!.names
  let stop := (← read).w.files[s.file]!.src.elems[p.entry]!.next
  let about := (List.range (stop - p.entry)).filterMap fun i =>
    match names[p.entry + i]? with | some (.loc d _) => some d | _ => none
  let receiver := if f.kind call == "MethodCall" then (f.nodes call).toList.take 1 else []
  let arguments := receiver ++ ((f.child call "Args").map (fun a => (f.nodes a).toList)).getD []
  for (param, argument) in s.params.toList.zip arguments do
    if !about.contains param.decl then continue
    let mut argument := argument
    while ["RefExpr", "ParenExpr", "FieldExpr"].contains (f.kind argument) do
      let some inner := (f.nodes argument)[0]? | break
      argument := inner
    if f.kind argument != "PathExpr" then continue
    let some token := (segments f argument).1.back? | continue
    if let .loc d _ ← nameOf token then
      if form ≤ d && d < f.elems[form]!.next then return true
  return false

/-- What `e` leaves in scope where it stands: what a call gives, and what the
last expression of a block, or of every branch, does (`fn.contract.tail`).
Proofs and other entries leave the branches apart, each list where every
branch that reaches its end gives the same one
(`fn.contract.tail.branches`). A borrowed entry stays inside, and so does a
proof about a local that ends there. -/
partial def passedOn (e : Nat) : B (List Passed) := do
  let f ← file
  let e ← outermost e
  let parts := f.nodes e
  let leaving (last : Nat) : B (List Passed) := do
    (← passedOn last).filterM fun p => do return p.ty.isSome || !(← mentionsLocalOf e p)
  let branches ← match f.kind e with
    | "Block" =>
      let some last := parts.back? | return []
      if f.kind last != "ExprStmt" then
        return ← if (f.kind last).endsWith "Stmt" then pure [] else leaving last
      if f.has last "Semi" then return []
      let some last := (f.nodes last)[0]? | return []
      return ← leaving last
    | "UsingExpr" =>
      let some body := parts.back? | return []
      return ← leaving body
    | "IfExpr" => pure (if parts.size == 3 then parts.toList.drop 1 else [])
    | "MatchExpr" =>
      pure (parts.toList.filterMap fun arm =>
        if f.kind arm == "MatchArm" then (f.nodes arm).back? else none)
    | _ =>
      if let some (_, ps) := (← get).pointerCalls.reverse.find? (·.1 == e) then
        -- the entries of a pointer type are declared where it is called
        let file := (← read).sig.file
        return (entriesOf ps true).map fun t =>
          { call := e, file, entry := e, ty := if t == .proof then none else some t }
      let some (_, s) := (← get).calls.find? (·.1 == e) | return []
      if s.retMode != .val then return []
      let df := (← read).w.files[s.file]!.src
      let mut out := []
      for entry in ← givenEntries s do
        let label := (df.child entry "Ident").map df.text
        if (proofAnnotation df entry).isSome then
          out := out ++ [{ call := e, file := s.file, entry, label }]
        else
          let (m, t) ← entryType e s entry
          if m == .val then out := out ++ [{ call := e, file := s.file, entry, label, ty := some t }]
      return out
  let mut lists := []
  for b in branches do
    let t := ((← get).exprs.reverse.find? (·.1 == b)).map (·.2)
    let never ← match t with
      | some t => pure ((← shallow t) == .never)
      | none => pure false
    if !never then lists := lists ++ [← passedOn b]
  let first :: others := lists | return []
  let mut kept := first
  for other in others do
    for proofs in [true, false] do
      let ours := kept.filter (·.ty.isNone == proofs)
      let theirs := other.filter (·.ty.isNone == proofs)
      let same ← if ours.length != theirs.length then pure false else
        (ours.zip theirs).allM fun (a, b) => do
          match a.ty, b.ty with
          | some s, some t => return (← resolvedType s) == (← resolvedType t)
          -- the reference does not read what proofs prove
          | _, _ => return true
      if !same then kept := kept.filter (·.ty.isNone != proofs)
  return kept

/-- `let y # (a, b) = form;` where `form` is a block or has branches: the
names stand for the entries it leaves in scope. -/
partial def passedNames (list form : Nat) : B Unit := do
  let f ← file
  let entries := (← passedOn form).toArray
  let isName := fun c => ["Ident", "Underscore"].contains (f.kind c)
  let names : Array (Option Nat) ← match f.child list "NamedPerms" with
    | some named => pure ((← labelSlots "P0224" named (entries.map (·.label))).map
        fun e => e.bind fun e => ((f.children e).filter isName)[1]?)
    | none => pure (((f.children list).filter isName).map some)
  if names.size > entries.size then report "P0201" list; return
  for (entry, name) in entries.zip names do
    if let some name := name then
      if f.kind name == "Ident" then
        match entry.ty with
        | none => bindProof name
        | some t => bindGiven name t

/-- `let y # (a, b) = f(x);`: a name for each entry the outermost operation
on the right gives, and no more (`fn.contract.explicit`), one for a `?`
(`ops.try.fact`). -/
partial def outputNames (list : Nat) (init : Nat) : B Unit := do
  let f ← file
  let call ← outermost init
  if noOperation.contains (f.kind call) then report "P0201" list; return
  if ["Block", "IfExpr", "MatchExpr", "UsingExpr"].contains (f.kind call) then
    passedNames list call
    return
  if let some (_, ps) := (← get).pointerCalls.reverse.find? (·.1 == call) then
    if let some named := f.child list "NamedPerms" then report "P0224" named; return
    let gives := entriesOf ps true
    let names := (f.children list).filter (fun c => ["Ident", "Underscore"].contains (f.kind c))
    if names.size > gives.length then report "P0201" list
    for (name, t) in names.toList.zip gives do
      if f.kind name == "Ident" then bindGiven name (lentMode t).2
    return
  let some (m, s) := (← get).calls.head? | return
  if m != call then return
  let df := (← read).w.files[s.file]!.src
  let entries ← givenEntries s
  let isName := fun c => ["Ident", "Underscore"].contains (f.kind c)
  let names : Array (Option Nat) ← match f.child list "NamedPerms" with
    | some named => pure ((← entryLabels "P0224" named s).map
        fun e => e.bind fun e => ((f.children e).filter isName)[1]?)
    | none => pure (((f.children list).filter isName).map some)
  if names.size > entries.size then report "P0201" list
  for (entry, name) in entries.zip names do
    if let some name := name then
      if f.kind name != "Ident" then continue
      if !(proofAnnotation df entry).isSome then bindGiven name (← entryType m s entry).2
      else if s.retMode == .val then bindProof name

/-- `v # (p, ..)` or `v # {g: p}` returning `v`: one entry for each of the
function's `gives`, in order or by name (`fn.contract.return`). A proof
entry takes a proof; a permission entry takes the value passed. -/
partial def returnEntries (w : Nat) : B Unit := do
  let f ← file
  let s := (← read).sig
  let df := (← read).w.files[s.file]!.src
  let entries ← givenEntries s
  let slots : Array (Option Nat) ← match f.child w "Args" with
    | some list =>
      let args := f.nodes list
      if args.size != entries.size then report "P0201" list
      pure (args.map some)
    | none => match f.child w "NamedPerms" with
      | some l => pure ((← entryLabels "P0201" l s).map fun e => e.bind fun e => (f.nodes e)[0]?)
      | none => pure #[]
  for i in [:slots.size] do
    let some a := slots[i]! | continue
    if (entries[i]?.map (fun e => (proofAnnotation df e).isSome)).getD false then
      logical do let _ ← expr a (some .proof)
    else
      let _ ← expr a none

/-- The entries of `# {h: p, ..}` by the names of a loop's `gives`, in the
order of the `gives`; `none` when a name is wrong, which is reported at it. -/
partial def loopLabels (list g : Nat) : B (Option (Array (Option Nat))) := do
  let f ← file
  let labels := ((f.nodes g).filter (f.kind · == "ContractItem")).map
    fun e => (f.child e "Ident").map f.text
  let mut slots : Array (Option Nat) := labels.map fun _ => none
  for e in (f.nodes list).filter (f.kind · == "PermEntry") do
    let some l := f.child e "Ident" | report "P0201" e; return none
    let some i := labels.findIdx? (· == some (f.text l)) | report "P0201" l; return none
    if slots[i]!.isSome then report "P0201" l; return none
    slots := slots.set! i (some e)
  return some slots

/-- The names `# (..)` binds after a `for` pattern, in a `let` link, or
after a loop's `let`: each a proof. -/
partial def bindProofNames (b : Option Nat) : B Unit := do
  let f ← file
  let some b := b | return
  let named := match f.child b "NamedPerms" with
    | some l => ((f.nodes l).filter (fun e => f.kind e == "PermEntry")).filterMap
        (fun e => ((f.children e).filter (fun t => f.kind t == "Ident"))[1]?)
    | none => #[]
  for t in (f.children b).filter (fun t => f.kind t == "Ident") ++ named do
    bindProof t

/-- Select the declared standard trait before asking the ordinary evidence
and normalization query for its associated value. -/
private partial def iterationProjection (receiver : Ty) (protocol member : String) : B (Except String (Option Ty)) := do
  let cx ← read
  let some key := cx.w.lang.get? protocol | return .error "missing standard iteration protocol"
  let available ← bounds
  match Queries.protocolMember cx.w (← scope) available key member receiver with
  | .ok value => return .ok value
  | .error reason =>
    -- Do not turn an unknown head or an unrepresented caller into
    -- a negative answer. Source evidence can only recover impl lookup.
    let sc ← scope
    if sc.generics.any (!·.kind matches .type | .const) ||
        (cx.w.files[cx.fi]!.src.child cx.sig.node "WhereClause").isSome then
      return .error reason
    -- The source fallback can still decide an absent implementation
    -- when the receiver and its transitive field types are representable.
    -- Encoding just the head misses unsupported dependencies inside it.
    if let some t := cx.project available key member receiver [] then return .ok (some t)
    let .ok _ := Queries.build cx.w [receiver] sc available | return .error reason
    return .ok none

/-- Give each number in `t` that nothing has fixed its default: `i32`, or
`f64` (`types.primitive`). -/
partial def settleNumbers (t : Ty) : B Unit := do
  match ← shallow t with
  | .var i =>
    match (← get).vkinds[i]! with
    | .int => discard <| unify (.var i) (.int "i32")
    | .float => discard <| unify (.var i) (.float 64)
    | .any | .evidence => pure ()
  | .tuple ps | .adt _ ps => for p in ps do settleNumbers p
  | .array e _ | .slice e => settleNumbers e
  | _ => pure ()

/-- A `Range` whose ends nothing has fixed yet steps by its ends' type
(`ops.range`: each integer type implements `Iterator` for a `Range` of it),
which the loop's body or the default fixes later. -/
partial def unsettledRange (r : Ty) : B (Option Ty) := do
  let some k := (← read).w.lang.get? "range" | return none
  match ← shallow r with
  | .adt k' [t] =>
    if k' != k then return none
    match ← shallow t with
    | .var i => return (if (← get).vkinds[i]! matches .int then some (.var i) else none)
    | _ => return none
  | _ => return none

/-- What a `for` loop's call of `Iterator::next` returns, `Option` of the
item, kept by the loop's `in` (`ops.for.iter`). -/
partial def recordNext (n : Nat) (item : Ty) : B Unit := do
  let f ← file
  let w := (← read).w
  let some inTok := f.child n "In" | return
  let some key := w.lang.get? "iterator" | return
  let some i := ((w.traitMembers[key]?).getD #[]).find? (fun i => w.fns[i]!.name == "next") | return
  if let .adt k _ := w.fns[i]!.ret then record inTok (.adt k [item])

/-- The output and residual of a carrier type: its `Output` and `Residual`
under the designated `std::ops::Try` (`ops.try.trait`); `none` where the
type does not implement it. -/
private partial def tryParts (carrier : Ty) : B (Except String (Option (Ty × Ty))) := do
  let cx ← read
  let some key := cx.w.lang.get? "try" | return .error "missing standard Try"
  let carrier ← zonk carrier
  let sc ← scope
  let bs ← bounds
  let member := (Queries.protocolMember cx.w sc bs key · carrier)
  return do
    let some out ← member "Output" | return none
    let some res ← member "Residual" | return none
    return some (out, res)

/-- Whether nothing more is to be said of a type: not known here, or an
error already reported. -/
private partial def unsaid (t : Ty) : B Bool := do
  match ← shallow t with
  | .unknown | .error => return true
  | _ => return false

/-- `e?`: the operand's output, its residual passed to the innermost try
block's carrier or else the function's result, which must take the same
residual (`ops.try`, `ops.try.residual`, `ops.try.control`). -/
partial def tryExpr (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let operand := (f.nodes n)[0]!
  let t ← expr operand none
  settleNumbers t
  let t ← zonk t
  if ← unsaid t then return .unknown
  let .ok parts ← tryParts t | return .unknown
  let some (out, res) := parts | do
    report "P0225" operand
    return .error
  -- what `branch` returns, `Branch<Output, Residual>`, kept by the `?`
  let w := (← read).w
  if let (some q, some key) := (f.child n "Question", w.lang.get? "try") then
    if let some i := ((w.traitMembers[key]?).getD #[]).find? (fun i => w.fns[i]!.name == "branch") then
      if let .adt k _ := w.fns[i]!.ret then record q (.adt k [out, res])
      modify fun st => { st with calls := (n, w.fns[i]!) :: st.calls }
  let dest ← match (← get).tryTargets with
    | d :: _ => pure d
    | [] => do
      modify fun st => { st with escapingTry := st.escapingTry.orElse fun _ => some n }
      pure (← read).sig.ret
  unless ← unsaid dest do
    match ← tryParts dest with
    | .ok none => report "P0225" n
    | .ok (some (_, destRes)) =>
      unless ← unify res destRes do report "P0200" n
    | .error _ => pure ()
  expect n out exp
  return out

/-- `try { body }`: of the carrier type expected of it, whose output the
body gives; its `?`s go to it (`ops.try.block`, `ops.try.target`). -/
partial def tryBlock (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let body := (f.nodes n).find? (fun c => f.kind c == "Block")
  let checkBody (target : Ty) (out : Option Ty) : B Unit := do
    modify fun s => { s with tryTargets := target :: s.tryTargets }
    if let some b := body then discard <| expr b out
    modify fun s => { s with tryTargets := s.tryTargets.tail }
  let carrier ← match exp with
    | some e => do
      let e ← zonk e
      match ← shallow e with
      | .var _ => pure none
      | _ => pure (some e)
    | none => pure none
  let some carrier := carrier | do
    report "P0287" n
    checkBody .error none
    return .error
  if ← unsaid carrier then
    checkBody carrier none
    return carrier
  match ← tryParts carrier with
  | .ok (some (out, _)) =>
    checkBody carrier (some out)
  | .ok none =>
    report "P0225" n
    checkBody .error none
  | .error _ => checkBody .unknown none
  return carrier

partial def forExpr (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let parts := f.nodes n
  let pat := parts.find? (fun c => isPatternKind (f.kind c))
  -- after the head: the body, then the `else` block
  let rest := parts.filter (fun c => some c != pat && !["Gives", "PermBinds"].contains (f.kind c))
  let head := rest[0]?
  let body := rest[1]?
  let els := rest[2]?
  let elem ← match head with
    | some h =>
      -- A borrowed head steps an existing mutable iterator in place.
      -- Conversions and lending scopes are always explicit.
      let borrowed := f.kind h == "RefExpr"
      let source := if borrowed then (f.nodes h)[0]! else h
      let r ← expr source none
      let ctx ← read
      let collected := match ← zonk r with
        | .adt key [item] =>
          if !borrowed && computesCode ctx.w ctx.sig && ctx.w.lang["macros.const_array"]? == some key
          then some item else none
        | _ => none
      if let some item := collected then
        if let some atIn := f.child n "In" then
          if let some option := ctx.w.lang["option"]? then record atIn (.adt option [item])
        pure item
      else if borrowed && (!f.has h "Mut" || !(← isPlaceExpr source) ||
          (← get).resultModes[source]? == some .val) then
        report "P0225" h
        pure .error
      else
        if borrowed then changeable source source
        if let some item ← unsettledRange r then
          recordNext n item
          pure item
        else
          settleNumbers r
          match ← iterationProjection (← zonk r) "iterator" "Item" with
          | .ok (some item) =>
            recordNext n item
            pure item
          | .ok none => report "P0225" h; pure .error
          | .error _ => pure .unknown
    | none => pure .unknown
  if let some p := pat then
    pattern p elem .val
    requireKept p (← resolvedType elem) true
    requireIrrefutable p elem
  if f.has n "Dollar" && computesCode (← read).w (← read).sig then
    let some branch := body | return .error
    let some exprKey := (← read).w.lang["macros.expr"]? | return .error
    let ty := Ty.adt exprKey [unit]
    let _ ← expr branch (some ty)
    return ty
  -- `for x # (st) in ..`: the step's proof (`ops.for.place`)
  bindProofNames (f.child n "PermBinds")
  let t ← loopValue n body els exp
  expect n t exp
  return t

/-- The right operand of a comparison in logical code, against the left
one's type: numbers meet at `Nat` or `Int`, anything else compares with its
own type. The right operand's type. -/
partial def logicCompare (site : Nat) (op : String) (lt : Ty) (r : Nat) : B Ty := do
  if op == "===" || op == "!==" then
    modify fun st => {st with equations := st.equations.push (site, lt)}
  if (← number lt).isSome then
    let rt ← expr r none
    if (← numbers lt rt).isNone then expect r rt (some lt)
    return rt
  let before := (← get).errors.size
  let rt ← expr r (some lt)
  -- Exact equality is intrinsic. Logical equivalence needs the selected
  -- relation, even if another trait in scope has the same spelling.
  if (op != "==" && op != "!=") || (← get).errors.size != before then return rt
  let left ← shallow lt
  match left, ← shallow rt with
  | .bool, _ | .ptr _, _ | .unknown, _ | .error, _ | _, .unknown | _, .error => return rt
  | _, _ => pure ()
  let cx ← read
  let project : Bool := match left with
    | .adt k _ => (cx.w.adts[k]?).any fun a => !hasClass cx.w a.file a.node "Logical"
    | .array .. | .slice _ | .str | .tuple _ => !cx.sig.logic
    | _ => false
  let mut carrier := left
  if project then
    if let some model := cx.w.lang.get? "model" then
      carrier ← resolvedType (.assoc model "M" [left])
  if (← logicMember site "logic.partial_equiv" [carrier, carrier]).isNone then
    report "P0206" site
  return rt

/-- A chain: each operand checked once, each link compared as it would be
alone; a `bool` in runtime code, a proposition in logical code. -/
partial def chain (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let (operands, links) := chainParts f n
  let some first := operands[0]? | return .unknown
  let mut lt ← expr first none
  -- after a link that is an error, the operands after it are typed alone:
  -- the chain is one error, at its first wrong link
  let mut wrong := false
  for i in [0:links.size] do
    let (op, key) := links[i]!
    let r := operands[i+1]!
    let before := (← get).errors.size
    if wrong then
      lt ← expr r none
    else if (← get).logic then
      lt ← logicCompare key op lt r
    else if op == "===" || op == "!==" then
      report "P0213" key
      lt ← expr r none
    else
      let rt ← expr r (some lt)
      modify fun st => {st with comparisons := st.comparisons.push (key,n,lt,op == "==" || op == "!=")}
      lt := rt
    wrong := wrong || (← get).errors.size > before
  let t := if (← get).logic then Ty.prop else Ty.bool
  expect n t exp
  return t

/-- A typed count can have any unsigned width. Only an unconstrained
integer needs the default count type (`ops.int.bits`). -/
partial def shiftCount (n : Nat) : B Unit := do
  let count ← expr n none
  if let .int name ← resolvedType count then
    if !isSignedInt name then return
  expect n count (some (.int "u32"))

/-- An operator where a number or a proposition of the logic is expected is
the logic's, on the models of what it reads. -/
partial def operatorExpr (exp : Option Ty) (check : B Ty) : B Ty := do
  let some e := exp | check
  match ← resolvedType e with
  | .nat | .logicInt | .prop => logical check
  | _ => check

partial def binary (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let parts := f.nodes n
  let op := operator f n
  let (l, r) := (parts[0]!, parts[1]!)
  if (← get).logic then
    -- the operators of logical code (`logic.prop.forms`, `logic.ops.total`)
    if ["&&", "||", "==>", "<==>"].contains op then
      let _ ← expr l (some .prop)
      let _ ← expr r (some .prop)
      expect n .prop exp
      return .prop
    if ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"].contains op then
      let lt ← expr l none
      let rt ← expr r none
      let (lt', rt') := (← shallow lt, ← shallow rt)
      if lt' == .error || rt' == .error then
        expect n .error exp
        return .error
      if lt' == .unknown || rt' == .unknown then
        expect n .unknown exp
        return .unknown
      -- on any other logical type, the operator is its trait's member
      -- (`ops.trait.logic`)
      if (← numbers lt rt).isNone then
        let item := match op with
          | "+" => "logic.sum" | "-" => "logic.difference" | "*" => "logic.product"
          | "/" => "logic.quotient" | "%" => "logic.remainder"
          | "&" => "logic.intersection" | "|" => "logic.union"
          | "^" => "logic.symmetric_difference"
          | "<<" => "logic.shift_left" | _ => "logic.shift_right"
        if let some t ← logicMember n item [lt, rt] then
          expect n t exp
          return t
      if (← modelPending lt') || (← modelPending rt') then
        expect n .unknown exp
        return .unknown
      let some t ← numbers lt rt | do
        report "P0206" n
        expect n .error exp
        return .error
      -- a result of arithmetic is not a numeral (`types.logical.snapshot.int`)
      if let .var i ← shallow t then
        modify fun s => { s with numerals := s.numerals.erase i }
      let t := if op == "-" && (match t with | .nat | .var _ => true | _ => false) then .logicInt else t
      expect n t exp
      return t
    if ["==", "!=", "<", "<=", ">", ">=", "===", "!=="].contains op then
      let lt ← expr l none
      let _ ← logicCompare n op lt r
      expect n .prop exp
      return .prop
  if ["===", "!==", "==>", "<==>"].contains op then
    -- the logic's operators (`logic.eq`)
    report "P0213" n
    let _ ← expr l none
    let _ ← expr r none
    return .error
  if ["==", "!=", "<", ">", "<=", ">="].contains op then
    let a ← expr l none
    let _ ← expr r (some a)
    let ctx ← read
    let eq := op == "==" || op == "!="
    let operand ← shallow a
    unless eq && (computingName ctx.w ctx.sig operand || (operand == .str && computesCode ctx.w ctx.sig)) do
      modify fun st => {st with comparisons := st.comparisons.push (n,n,a,eq)}
    let t := Ty.bool
    expect n t exp
    return t
  if ["&&", "||"].contains op then
    let _ ← expr l (some .bool)
    let _ ← expr r (some .bool)
    expect n .bool exp
    return .bool
  -- on a value of a generic type, its operator trait's member (`ops.trait`)
  let a ← expr l none
  if let some t ← boundedOperator n op false a #[r] then
    expect n t exp
    return t
  expect l a exp
  if !(← rightOperand n op a r) then return .error
  -- a difference of naturals can be negative
  if op == "-" && (← shallow a) == .nat then return .logicInt
  return a

/-- The right operand `r` of the operator `op`, or of the compound assignment
written with it, whose left operand has the type `a`; and whether the
operator is defined on `a` (`ops.int.bits`). -/
partial def rightOperand (n : Nat) (op : String) (a : Ty) (r : Nat) : B Bool := do
  let shift := ["<<", ">>"].contains op
  -- arithmetic and bits: both operands of one type
  if (expressionIndex (← read).w (← shallow a)).isSome then
    -- No arithmetic operator accepts an expression handle. Check the
    -- right operand independently to avoid a spurious mismatch.
    let _ ← expr r none
    report "P0206" n
    return false
  if shift then shiftCount r else let _ ← expr r (some a)
  let bits := ["&", "|", "^"].contains op
  let defined ← match ← shallow a with
    -- the logic's numbers have `+`, `-` and `*`
    | .nat | .logicInt => pure (["+", "-", "*"].contains op)
    | _ => numeric a bits (!shift && !bits)
  if !defined then report "P0206" n
  return defined

/-- An operator on a value of a type parameter or an associated type: a
call of its operator trait's member (`ops.trait`), found through the bounds
in scope as a method is, with the left operand, of type `a`, as the
receiver and `others` as the arguments. While building code, the two
operators for statement sequences select the concrete standard instance
and use the same member checks. -/
partial def boundedOperator (n : Nat) (op : String) (pre : Bool) (a : Ty) (others : Array Nat) :
    B (Option Ty) := do
  let w := (← read).w
  let some (iface, name) := operatorMember op pre | return none
  let a ← resolvedType a
  let abstract := match ← shallow a with
    | .param _ | .assoc .. => true
    | _ => false
  let mut candidates := #[]
  if abstract then
    candidates := (← boundMembers a name).filter fun (_, b) => isOpsTrait w b.key iface
  else
    unless (op == "+" || op == "+=") && computesCode w (← read).sig &&
        statementType w == some a do return none
    let #[inst] := w.instances.filter (fun i =>
      w.files[i.file]!.standard && i.application.receiver == a &&
      i.application.arguments == #[a] && isOpsTrait w i.application.key iface) | return none
    let app := inst.application
    for i in (w.traitMembers[app.key]?).getD #[] do
      if w.fns[i]!.name == name then candidates := candidates.push (i, app)
    if candidates.size != 1 then return none
  -- Check the RHS once. Probe each application in the same inference state.
  let mut rhs := none
  if candidates.size > 1 && others.size == 1 then
    let t ← expr others[0]! none
    rhs := some t
    let saved ← get
    candidates ← candidates.filterM fun (_, b) => do
      let some r := b.arguments[0]? | return false
      let ok ← unify t r
      set saved
      return ok
  if candidates.size != 1 then
    report "P0206" n
    if let some t := rhs then
      let _ ← unify t .unknown
    else
      for e in others do
        let t ← expr e none
        let _ ← unify t .unknown
    return some .error
  let (i, bound) := candidates[0]!
  let sig := w.fns[i]!
  let vs ← genericArguments n sig none
  for (v, t) in vs.toList.zip (bound.receiver :: bound.arguments.toList) do
    let _ ← unify v t
  if let some (.mut, _) := sig.receiver then changeable ((← file).nodes n)[0]! n
  for (e, p) in others.toList.zip sig.params.toList do
    if let some t := rhs then
      expect e t (some (p.ty.subst vs))
    else
      let _ ← expr e (some (p.ty.subst vs))
  if !sig.generics.isEmpty then
    modify fun st => {st with requirements := st.requirements.push (n, sig, vs)}
  let ret := sig.ret.subst vs
  if abstract then return some ret
  return some (← resolvedType ret)

/-- What a type leads to by `Deref`, or by `DerefMut` where `iface` says so
(`ops.deref`): a type parameter by its bounds, any other type by an
implementation. -/
partial def leadOf (t : Ty) (iface : String := "Deref") (name : String := "deref") : B Lead := do
  let w := (← read).w
  let t ← zonk (← resolvedType t)
  match t with
  | .unknown | .error | .never => return .unknown
  | .var i => return (if (← get).vkinds[i]! == .any then .undetermined else .none)
  | .param _ | .assoc .. =>
    let bound := (← boundMembers t name).find? fun (_, b) => isOpsTrait w b.key iface
    match bound with
    | some (m, b) => return .to m (#[b.receiver] ++ b.arguments) none
    | none => return .none
  | _ =>
    let mut found := none
    for inst in w.instances do
      match headAt inst.application.receiver t with
      | none => continue
      | some (at_, settled) =>
        if !isOpsTrait w inst.application.key iface then continue
        if !settled then return .undetermined
        found := some (inst, at_)
    let some (inst, at_) := found | return .none
    let some (_, members) := w.traitMembers.toList.find? (isOpsTrait w ·.1 iface) | return .none
    let some m := members.find? (w.fns[·]!.name == name) | return .none
    let target := (implAssociatedValue w inst "Target").bind fun value => do
      guard (paramsIn at_ value)
      return value.subst ((Array.range inst.generics.size).map fun i => at_[i]?.getD .unknown)
    return .to m #[t] target

/-- The steps from a value of the type `from_`, which `n` writes or leaves
out, by the members of `Deref` that `leadOf` found: the type of the place
that the last one yields. -/
partial def stepTo (n : Nat) (from_ : Ty) (leadings : Array Leading) : B Ty := do
  let mut froms := #[]
  let mut t := from_
  for (member, application, target) in leadings do
    let sig := (← read).w.fns[member]!
    let vs ← genericArguments n sig none
    for (v, a) in vs.toList.zip application.toList do
      let _ ← unify v a
    froms := froms.push t
    t ← resolvedType (target.getD (sig.ret.subst vs))
    modify fun st => { st with
      requirements := st.requirements.push (n, sig, vs)
      calls := (n, sig) :: st.calls }
  let made := (froms, t)
  modify fun st => { st with steps := st.steps.insert n made }
  let site := stepSite (← file) n
  if site != n then record site t
  return t

/-- Whether a place is changed through the steps at `n`, each of which then
takes `DerefMut` (`ops.deref`). -/
partial def stepChanges (n : Nat) : B Bool := do
  let some (froms, _) := (← get).steps[n]? | return true
  for from_ in froms.reverse do
    match ← leadOf from_ "DerefMut" "deref_mut" with
    | .to member application _ =>
      let sig := (← read).w.fns[member]!
      let vs ← genericArguments n sig none
      for (v, t) in vs.toList.zip application.toList do
        let _ ← unify v t
      modify fun st => { st with requirements := st.requirements.push (n, sig, vs) }
    | .none =>
      let f ← file
      let code := if from_ matches .static _ then "P0228" else "P0225"
      report code ((((f.child n "DotStar").orElse fun _ => f.child n "Star").orElse fun _ => f.child n "Dot").getD n)
      return false
    | _ => pure ()
  return true

/-- The way one type further, or with its end set. -/
partial def further (way : Way) : B Way := do
  if way.stop.isSome then return way
  match ← leadOf way.types.back! with
  | .to member application target =>
    let sig := (← read).w.fns[member]!
    let to ← zonk (← resolvedType (target.getD (sig.ret.subst application)))
    if way.types.contains to || way.steps.size == maxSteps then
      return { way with stop := some .endless }
    return { way with
      types := way.types.push to
      steps := way.steps.push (member, application, some to) }
  | .undetermined => return { way with stop := some .undetermined }
  | .none | .unknown => return { way with stop := some .last }

/-- The way up to the first type that `fits`, and whether there is one. -/
partial def wayTo (way : Way) (fits : Ty → B Bool) : B (Way × Bool) := do
  if ← fits way.types.back! then return (way, true)
  let next ← further way
  if next.stop.isSome then return (next, false)
  wayTo next fits

/-- Makes the steps of a way up to its type `at_`, which is returned. -/
partial def goTo (n : Nat) (way : Way) (at_ : Nat) : B Ty := do
  if at_ == 0 then return way.types[0]!
  stepTo n way.types[0]! (way.steps.extract 0 at_)

/-- Reports a way with no end, on which nothing was found, or a first type
that has to be known. True if it is so. -/
partial def noEnd (n base : Nat) (way : Way) : B Bool := do
  match way.stop with
  | some .undetermined =>
    if !way.steps.isEmpty then return false
    report "P0334" base
    return true
  | some .endless =>
    report "P0225" (((← file).child n "Ident").getD n)
    return true
  | _ => return false

/-- Whether brackets index a type itself, by some type of index. -/
partial def isIndexed (t : Ty) (range : Bool) : B Bool := do
  let w := (← read).w
  match t with
  | .adt .. => return !range && w.instances.any fun inst =>
      isOpsTrait w inst.application.key "Index" && (headAt inst.application.receiver t).isSome
  | .param _ | .assoc .. =>
    return !range && (← boundMembers t "index").any fun (_, b) => isOpsTrait w b.key "Index"
  | _ => return true

/-- What `x[i]` indexes (`ops.deref.auto`): the first type with brackets of
its own, from the type `base` of `x` on. A range is a part of an array or a
slice only. None if an error is reported. -/
partial def indexedType (n : Nat) (base : Ty) (range : Bool) : B (Option Ty) := do
  if (← get).logic then return some base
  let base ← zonk (← resolvedType base)
  let (way, found) ← wayTo { types := #[base] } (isIndexed · range)
  if !found then
    if ← noEnd n ((← file).nodes n)[0]! way then return none
  return some (← goTo n way (way.types.size - 1))

/-- Whether a type has a field of this name, visible here or not. A type
that is not known yet may have one. -/
partial def namesField (w : World) (t : Ty) (name : String) : Bool :=
  match t with
  | .tuple _ | .var _ => true
  | .adt k _ => ((w.adts[k]?).map fun a => a.fields.any (·.name == name)).getD true
  | _ => false

/-- Whether a type has a field that is visible here. -/
partial def hasField (t : Ty) (name : String) : B Bool := do
  let c ← read
  match t with
  | .tuple ts => return (name.toNat? >>= (ts[·]?)).isSome
  | .adt k _ =>
    let some a := c.w.adts[k]? | return true
    return a.fields.any fun fl => fl.name == name && visibleFrom c.w fl.vis a.file c.fi
  | .static _ | .param _ | .assoc .. | .var _ => return false
  | _ => return true

/-- Whether the bounds of a method, or of the implementation that gives it,
hold for a receiver of the type `t`. What is not known counts as held: the
call then reports it. -/
partial def methodHolds (t : Ty) (choice : Nat × Option Nat) : B Bool := do
  let w := (← read).w
  let sig := w.fns[choice.1]!
  let fails := fun (classes : List (Ty × Queries.Asked)) (required : Array TraitApplication) => do
    match Queries.checkRequirements w (← scope) (← bounds) classes required with
    | .ok (some _) => return true
    | _ => return false
  if let some j := choice.2 then
    let candidate := w.instances[j]!
    if let .ok (classes, required) := Queries.comparisonPrerequisites w (← scope) candidate t then
      return !(← fails classes required)
    let goal := candidate.application
    return !goal.arguments.isEmpty || !(← fails [] #[{ goal with receiver := t }])
  let some owner := sig.owner | return true
  let some (at_, true) := headAt owner t | return true
  for i in [:sig.generics.size] do
    let g := sig.generics[i]!
    let some t := at_[i]? | continue
    if g.kind != .type then continue
    let tf := w.files[sig.file]!
    let copy := g.copyClass || copyBound w sig.file g
    let discard := !genericMaybeLinear tf g
    let send := !(g.maybeLocal || markedSend tf g.boundNodes)
    if ← fails [(t, {copy, discard, send})] #[] then return false
  let vs := (Array.range sig.generics.size).map fun i => (at_[i]?).getD (.var 0)
  for b in sig.bounds do
    if !([b.receiver] ++ b.arguments.toList).all (paramsIn at_) then continue
    let goal := { b with receiver := b.receiver.subst vs, arguments := b.arguments.map (·.subst vs) }
    if ← fails [] #[goal] then return false
  return true

/-- Whether a type has a method that can be called on a value of it here:
visible, and with bounds that hold (`ops.deref.dot`). -/
partial def hasMethod (at_ : Nat) (t : Ty) (name : String) (holds := true) : B Bool := do
  let c ← read
  if ["lend", "lend_mut", "acquire", "release"].contains name then return true
  let usable := fun (choice : Nat × Option Nat) => do
    let sig := c.w.fns[choice.1]!
    if sig.receiver.isNone || !visibleFrom c.w sig.vis sig.visFile c.fi then return false
    if holds then methodHolds t choice else return true
  match t with
  | .param _ | .assoc .. =>
    if (← boundMembers t name).any fun (i, _) => c.w.fns[i]!.receiver.isSome then return true
    (← concreteMembers at_ t name #[] #[]).anyM usable
  | .adt key _ =>
    if unknownTraitMaySupply c.w t then return true
    (← concreteMembers at_ t name ((c.w.methods[key]?).getD #[]) ((c.w.ifaceMethods[key]?).getD #[])).anyM usable
  | .static _ => (← concreteMembers at_ t name (ownMethods c.w t name).1 (ownMethods c.w t name).2).anyM usable
  | .var _ => return false
  | _ => return true

/-- The type that `t` leads to, without the step (`ops.deref`). -/
partial def leadsTo (t : Ty) : B (Option Ty) := do
  let way ← further { types := #[t] }
  return way.types[1]?

/-- The method `name` of `target` that a receiver written
`self: Ref<k, Self>` makes a method of `Ref` (`ops.deref.dot`), for a
receiver of the type `t` that leads to `target`. -/
partial def writtenMethod (at_ : Nat) (t target : Ty) (name : String) : B (Option MethodChoice) := do
  let c ← read
  let w := c.w
  let .adt key _ := t | return none
  let choices : Array MethodChoice ← match target with
    | .param _ | .assoc .. =>
      pure ((← boundMembers target name).map fun (i, b) => {member := i, bound := some b})
    | _ =>
      pure ((← concreteMembers at_ target name (ownMethods w target name).1 #[]).map fun (i, j) => {member := i, instance_ := j})
  return choices.find? fun choice =>
    let sig := w.fns[choice.member]!
    let sameHead := match sig.writtenReceiver with
      | some (.adt head args) => head == key && receiverMayMatch w (.adt head args) t
      | _ => false
    sig.receiver.isSome && !sig.logic && visibleFrom w sig.vis sig.visFile c.fi && sameHead

/-- `v[i]` on a type that is neither an array nor a slice: a call of its
`Index` or, where the place is changed, `IndexMut` accessor, by a `usize`
or by what a type parameter's bound says (`ops.index.trait`). -/
partial def elementAccessor (n : Nat) (base : Ty) (i : Nat) (exp : Option Ty) : B (Option Ty) := do
  let w := (← read).w
  let (iface, name) := if (← get).changedPlaces.contains n then ("IndexMut", "index_mut")
    else ("Index", "index")
  let base ← resolvedType base
  let (member, application) ← match ← shallow base with
    -- Even an unsolved receiver has an Index::Output projection.
    -- Its argument is usize until a bound supplies another type.
    | .unknown | .error | .never => return none
    | .param _ | .assoc .. =>
      let candidates := (← boundMembers base name).filter fun (_, b) => isOpsTrait w b.key iface
      let #[(m, bound)] := candidates | return none
      pure (m, #[bound.receiver] ++ bound.arguments)
    | _ =>
      let some (_, members) := w.traitMembers.toList.find? (isOpsTrait w ·.1 iface) | return none
      let some m := members.find? (w.fns[·]!.name == name) | return none
      pure (m, #[base, .int "usize"])
  let sig := w.fns[member]!
  let vs ← genericArguments n sig none
  for (v, t) in vs.toList.zip application.toList do
    let _ ← unify v t
  for p in sig.params do
    let _ ← expr i (some (p.ty.subst vs))
  modify fun st => {st with requirements := st.requirements.push (n, sig, vs)}
  let t ← resolvedType (sig.ret.subst vs)
  expect n t exp
  return some t

/-- Marks the place `place`, and the places it is a part of, as changed:
their elements are found by `IndexMut` (`ops.index.trait`). -/
partial def changesPlace (place : Nat) : B Unit := do
  let f ← file
  modify fun st => { st with changedPlaces := st.changedPlaces.insert place }
  if ["FieldExpr", "IndexExpr", "DerefExpr", "ParenExpr"].contains (f.kind place) then
    if let some inner := (f.nodes place)[0]? then changesPlace inner

/-- Whether an operator on integers is defined on a type: and on `bool`
for the bit operators, and on floats for arithmetic (`ops.int.bits`). -/
partial def numeric (t : Ty) (bool : Bool) (float : Bool) : B Bool := do
  match ← shallow t with
  | .int _ | .unknown | .error | .param _ => return true
  | .bool => return bool
  | .float _ => return float
  | .var i =>
    match (← get).vkinds[i]! with
    | .float => return float
    | _ => return true
  | _ => return false

private partial def availableMethodBounds (actual : Ty) : B (Array TraitApplication) := do
  let w := (← read).w
  let actual ← zonk actual
  let mut available := (← bounds) ++ (← opaqueBound actual).1
  if let .assoc owner member arguments := actual then
    let declared := (w.associatedBounds[(owner,member)]?).getD #[]
    available := available ++ declared.map fun b => {b with
      receiver := b.receiver.subst arguments.toArray
      arguments := b.arguments.map (·.subst arguments.toArray)}
  let .ok bounds := Queries.methodBounds w (← scope) available | return #[]
  return bounds.filter (·.receiver == actual)

private partial def abstractComparison (actual : Ty) (names : List String) : B Bool := do
  let w := (← read).w
  return (← availableMethodBounds actual).any fun b =>
    (comparisonTraitName w (.item b.key)).any names.contains

/-- Check the prerequisites of a matching comparison implementation. -/
partial def implements (key : String) (actual : Ty) (names : List String) : B Bool := do
  let cx ← read
  let receiver ← zonk actual
  for (name, candidate) in cx.w.comparisonIfaces[key]?.getD #[] do
    if !names.contains name then continue
    let .ok (args, required) := Queries.comparisonPrerequisites cx.w (← scope) candidate receiver | continue
    let mut pending := #[]
    let mut valid := true
    for goal in required do
      if (← availableMethodBounds goal.receiver).contains goal then continue
      if let some comparison := comparisonTraitName cx.w (.item goal.key) then
        unless goal.arguments.isEmpty && (← hasComparison goal.receiver [comparison]) do
          valid := false
          break
      else pending := pending.push goal
    if valid then
      if let .ok none := Queries.checkRequirements cx.w (← scope) (← bounds) args pending then return true
  return false

partial def hasComparison (t : Ty) (names : List String) : B Bool := do
  match ← shallow t with
  | .int _ | .bool | .char | .ptr _ => return true
  | .float _ => return names.contains "cmp.partial_eq" || names.contains "cmp.partial_ord"
  | .str => return names.contains "cmp.partial_eq" || names.contains "cmp.eq"
  | t@(.param _) | t@(.assoc ..) | t@(.opaqueTy ..) => abstractComparison t names
  | .someType .. => return false
  | .unknown | .error | .var _ | .never => return true
  -- logical values are compared in the logic, not at run time
  | .indexConst _ | .number _ | .nat | .logicInt | .prop | .proof | .arrow .. | .snap _ => return false
  -- a trait value implements no comparison (`gen.any.no-impl`)
  | .any .. | .hidden .. | .hiddenValue _ | .trait .. | .equal .. | .bound .. => return false
  -- function pointers are not compared (`fn.pointer.limits`)
  | .fnPtr .. | .lent .. | .entry .. => return false
  -- A handle compares by a selected library implementation. Looking
  -- through it here would accept comparisons without that dictionary.
  | t@(.static _) =>
    let w := (← read).w
    let receiver ← zonk t
    for name in names do
      let some key := w.lang.get? name | continue
      let goal : TraitApplication := {key, receiver, arguments := #[]}
      if let .ok none := Queries.checkRequirements w (← scope) (← bounds) [] #[goal] then
        return true
    return false
  -- std ships tuple comparisons for `()` and 1 to 12 components only (gen.std.tuple-impl).
  | .tuple ts => if ts.length > 12 then return false else ts.allM (hasComparison · names)
  | .array elem _ | .slice elem => hasComparison elem names
  | .adt k args => implements k (.adt k args) names

partial def hasEq (t : Ty) : B Bool := hasComparison t ["cmp.partial_eq","cmp.eq"]

partial def hasOrd (t : Ty) : B Bool := hasComparison t ["cmp.partial_ord","cmp.ord"]

partial def prefixExpr (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let op := ((f.children n).find? (fun c => f.isToken c)).map f.text |>.getD ""
  let inner := (f.nodes n)[0]!
  let isIntLit := f.kind inner == "Lit" && ((f.children inner).any fun c => f.kind c == "Int")
  if (← get).logic && op == "!" then
    let t ← expr inner none
    -- on an `Int`, `!` is its complement (`ops.trait.logic`)
    if let some num ← number t then
      if (← shallow num) == .nat then
        report "P0206" n
        expect n .error exp
        return .error
      if let .var _ ← shallow num then let _ ← unify num .logicInt
      expect n .logicInt exp
      return .logicInt
    -- on any other logical type, its trait's member
    let known := match ← shallow t with
      | .prop | .bool | .var _ | .unknown | .error => false
      | _ => true
    if known then
      if let some r ← logicMember n "logic.complement" [t] then
        expect n r exp
        return r
    if ← modelPending (← shallow t) then
      expect n .unknown exp
      return .unknown
    -- on a `bool`, `!` is its negation, a `bool`
    if (← shallow t) == .bool then
      expect n .bool exp
      return .bool
    expect inner t (some .prop)
    expect n .prop exp
    return .prop
  if (← get).logic && op == "-" && !isIntLit then
    let t ← expr inner none
    let t' ← shallow t
    if t' == .unknown || t' == .error then
      expect n t exp
      return t
    -- on any other logical type, its trait's member (`ops.trait.logic`)
    if (← number t).isNone then
      if let some r ← logicMember n "logic.negation" [t] then
        expect n r exp
        return r
    if ← modelPending t' then
      expect n .unknown exp
      return .unknown
    let some num ← number t | do
      report "P0206" n
      expect n .error exp
      return .error
    if let .var _ := num then let _ ← unify num .logicInt
    expect n .logicInt exp
    return .logicInt
  match op with
  | "-" =>
    -- a negative number is one literal
    let t ← if f.kind inner == "Lit" then literal inner exp true else expr inner none
    -- on a value of a generic type, its operator trait's member (`ops.trait`)
    if f.kind inner != "Lit" then
      if let some r ← boundedOperator n "-" true t #[] then
        expect n r exp
        return r
      expect inner t exp
    match ← shallow t with
    -- a negated numeral may be a bounded integer (`types.logical.snapshot.int`)
    | .int _ | .var _ | .snap (.int _) =>
      modify fun s => { s with negations := s.negations.push (n, t) }
      return t
    | .float _ | .unknown | .error | .param _ | .logicInt => return t
    | _ =>
      report "P0206" n
      return .error
  | "!" =>
    let t ← expr inner none
    if let some r ← boundedOperator n "!" true t #[] then
      expect n r exp
      return r
    expect inner t exp
    match ← shallow t with
    | .int _ | .bool | .var _ | .unknown | .error | .param _ => return t
    | _ =>
      report "P0206" n
      return .error
  | _ => expr inner exp

partial def cast (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let parts := f.nodes n
  let target := readTy (← read).w (← scope) parts[1]!
  applies parts[1]! target
  let e := parts[0]!
  -- a number written directly under `as`, with no suffix, takes the type it
  -- is converted to
  let bare := f.kind e == "Lit" &&
    ((f.children e)[0]?.map (fun t => f.kind t == "Int" && (suffix (f.text t)).isNone)).getD false
  if bare && isInt target then
    let _ ← expr e (some target)
  else
    let src ← expr e none
    let source ← shallow src
    -- T13 preserves the existing char-to-u32 exception (`text.char`).
    let character := source == .char && target == .int "u32"
    let fromOk ← match source with
      | .int _ | .unknown | .error | .param _ => pure true
      | .var i => pure ((← get).vkinds[i]! != .float)
      | _ => pure false
    let toOk := match target with
      | .int _ | .unknown | .error | .param _ => true
      | _ => false
    if !(character || (fromOk && toOk)) then report "P0206" n
  expect n target exp
  return target

private partial def variableSplice (n : Nat) : B Bool := do
  let f ← file
  if f.kind n != "Splice" then return false
  let some code := (f.nodes n)[0]? | return false
  let st ← get
  let some (.adt key [_]) := st.captures[n]? <|> (st.exprs.reverse.find? (·.1 == code)).map Prod.snd | return false
  return (← read).w.lang["macros.var"]? == some key

/-- Whether an expression is a place (`values.place`), and if it is, the
local it is rooted in, if any. A call is a place when the function returns
by `&` or `&mut`, or when this stage does not know it; a method call always
is (choice 6). -/
partial def placeRoot (n : Nat) : B (Option (Option Nat)) := do
  let f ← file
  let w := (← read).w
  match f.kind n with
  | "Splice" => return if ← variableSplice n then some none else none
  | "PathExpr" =>
    match (pathToks f n).back? with
    | some last => match ← nameOf last with
      | .loc d _ => return some (some d)
      | .item key => return (if w.kinds[key]? == some "StaticItem" then some none else none)
      | .unresolved => return some none
      | _ => return none
    | none => return none
  -- a step yields a place, also from a value (`ops.deref`)
  | "FieldExpr" | "IndexExpr" | "DerefExpr" =>
    let root ← placeRoot (f.nodes n)[0]!
    return (if (← get).steps.contains n then some root.join else root)
  | "ParenExpr" | "WithPerms" | "ByExpr" => placeRoot (f.nodes n)[0]!
  -- what a method call selects is known once it is checked
  | "MethodCall" => return (if (← get).resultModes[n]? == some .val then none else some none)
  | "CallExpr" =>
    if (← get).resultModes[n]? == some .val then return none
    let callee := (f.nodes n)[0]!
    if f.kind callee == "PathExpr" then
      if let some last := (pathToks f callee).back? then
        if let .item key := ← nameOf last then
          if let some i := w.fnOf[key]? then
            return (if w.fns[i]!.retMode == .val then none else some none)
    return some none
  | "TupleExpr" =>
    for p in f.nodes n do
      if (← placeRoot p).isNone then return none
    return some none
  | _ => return none

/-- A single explicit result borrow yields a place. Its type and the
origin of the place are separate obligations. -/
partial def borrowableResult (n : Nat) : B Bool := do
  let f ← file
  match f.kind n with
  | "PathExpr" => return true
  | "MethodCall" | "CallExpr" =>
    match (← get).resultModes[n]? with
    | some mode => return mode != .val
    | none => return (← placeRoot n).isSome
  | "Lit" => return (f.child n "Str").any fun tok =>
      (f.text tok).startsWith "\"" || (f.text tok).startsWith "r\""
  | _ => return false

/-- One component of a tuple of places an accessor yields, in the mode its
signature gives it (`fn.accessor.one`): a place, or a borrow of one in
that mode. -/
partial def yieldedComponent (p : Nat) (exp : Option Ty) (mode : Mode) : B Ty := do
  let f ← file
  if f.kind p == "RefExpr" then
    let place := (f.nodes p)[0]!
    if f.has p "Mut" then changesPlace place
    let t ← exprR place exp false
    let written := if f.has p "Mut" then Mode.mut else .shr
    checkYieldedPlace place (written == .mut && mode == .mut)
    if written != mode then report "P0202" p
    record p t
    return t
  if mode == .mut then changesPlace p
  let t ← exprR p exp false
  if t != .never && t != .error then checkYieldedPlace p (mode == .mut)
  return t

partial def checkYieldedPlace (place : Nat) (mutable : Bool) : B Unit := do
  let base := resultBase (← file) place
  if (← stepsTo place).isEmpty && !(← borrowableResult base) then report "P0220" place
  else if mutable then
    if (← get).resultModes[base]? == some .shr then report "P0210" place
    else changeable place place

/-- An expression that names a place, as the compiler's `is_place`. -/
partial def isPlaceExpr (e : Nat) : B Bool := do
  let f ← file
  match f.kind e with
  | "Lit" => return (f.child e "Str").any fun t =>
      (f.text t).startsWith "\"" || (f.text t).startsWith "r\""
  | "PathExpr" => return true
  -- a part of a value is a value (`values.place.fresh`)
  | "FieldExpr" | "IndexExpr" | "DerefExpr" | "ParenExpr" | "WithPerms" | "ByExpr" =>
    -- and a step yields a place, also from a value (`ops.deref`)
    if (← get).steps.contains e then return true
    match (f.nodes e)[0]? with
    | some i => isPlaceExpr i
    | none => return false
  | "Splice" | "CallExpr" | "MethodCall" => return (← placeRoot e).isSome
  | _ => return false

/-- Whether a place is a field of an object of foreign code, or inside one. -/
partial def inObject (place : Nat) : B Bool := do
  let f ← file
  let some base := (f.nodes place)[0]? | return false
  if !["FieldExpr", "IndexExpr", "ParenExpr", "WithPerms", "ByExpr"].contains (f.kind place) then
    return false
  if f.kind place == "FieldExpr" then
    if let some (_, t) := (← get).exprs.reverse.find? (·.1 == base) then
      if let .adt key _ ← shallow t then
        if (((← read).w.adts[key]?).map (·.foreignObject)).getD false then return true
  inObject base

/-- A place changed: assigned, or borrowed by `&mut`. It is changed only
through `mut` or `&mut` (`values.local`, `P0210`). -/
partial def changeable (place : Nat) (at_ : Nat) : B Unit := do
  let f ← file
  -- a field of an object of foreign code is for contracts alone
  -- (`foreign.object.fields`)
  if (← read).w.foreignObjects && (← inObject place) then
    report "P0333" place
    return
  if f.kind place == "Lit" && (f.child place "Str").isSome then
    report "P0210" place
    return
  let base := resultBase f place
  -- nothing in a static is written (`static.read`)
  if f.kind base == "PathExpr" then
    if let some last := (pathToks f base).back? then
      if let .item key ← nameOf last then
        if (← read).w.kinds[key]? == some "StaticItem" then
          report "P0228" base
          return
  let steps ← stepsTo place
  for step in steps do
    if !(← stepChanges step) then return
  -- the place behind a constant is one behind a copy of it (`ops.deref`)
  if !steps.isEmpty && f.kind base == "PathExpr" && (← placeRoot base).isNone then
    report "P0210" place
    return
  if (← get).resultModes[base]? == some .shr then
    report "P0210" at_
    return
  match ← placeRoot place with
  | some (some d) =>
    -- a guard only tests (`ops.match.order`)
    let path ← placePath place
    if (← get).guarded.any (fun (g, held) => g == d && (held.isPrefixOf path || path.isPrefixOf held)) then
      report "P0243" place
      return
    match (← get).locals[d]? with
    | some l => if !(l.mutable || l.later) then report "P0210" at_
    | none => pure ()
  | _ => pure ()

/-- `p` after `by`: `_`, a strategy, or a proof term about operands
that have names in logic (`ops.by`, `P0323`, `P0324`). -/
partial def byCheck (e : Nat) (p : Option Nat) : B Unit := do
  let f ← file
  let target := throughParens f e
  let owes ← byOwes target
  if owes != 0 then report "P0323" target
  if let some p := p then
    let strategy ← evidence p
    if !strategy && f.kind p != "Hole" then
      if owes == 0 then
        let operands := if f.kind target == "CastExpr" then #[(f.nodes target)[0]!]
          else if f.kind target == "ProveExpr" then #[] else f.nodes target
        let steps := (← get).steps
        if steps.contains target then report "P0324" operands[0]!
        else if let some bad := operands.find? (fun o => !byNamed f steps o) then report "P0324" bad

partial def assign (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let parts := f.nodes n
  let op := operator f n
  let place := parts[0]!
  changesPlace place
  let a ← expr place none
  -- A variable splice names a place. Its identity and the mutability
  -- of the active binding are known only during placement.
  if (← placeRoot place).isNone then
    report "P0220" n
    let _ ← expr parts[1]! (some .unknown)
    expect n unit exp
    return unit
  changeable place n
  if (heldObject (← read).w false (← zonk a)).isSome then report "P0263" place
  -- on a value of a generic type, its `OpAssign` trait's member
  -- (`ops.trait.assign`)
  if op != "=" then
    if let some _ ← boundedOperator n op false a #[parts[1]!] then
      expect n unit exp
      return unit
  if op == "=" then
    let _ ← expr parts[1]! (some a)
  else
    let _ ← rightOperand n (op.dropEnd 1).toString a parts[1]!
  expect n unit exp
  return unit

/-- One argument, or one part of it, for a parameter of mode `m`: a value, or
a borrow of a place in that mode (`values.modes.call-site`). Its type. -/
partial def lentPlace (g : Nat) (m : Mode) (exp : Option Ty) : B Ty := do
  let f ← file
  let ctx ← read
  let source := f.kind g == "FieldExpr" && computesCode ctx.w ctx.sig &&
    (f.child g "Ident").any (fun i => f.text i == "source")
  let (written, inner) :=
    if f.kind g == "RefExpr" then
      (if f.has g "Mut" then Mode.mut else .shr, (f.nodes g)[0]!)
    else if m == .shr && exp == some .str && (source || (f.kind g == "Lit" && (f.child g "Str").isSome)) then
      (.shr, g)
    else (.val, g)
  -- a name that is a borrow, or a call that returns by one, is passed as it
  -- is (`refs.reborrow`)
  let bare := written == .val && m != .val
  if written == .mut || (bare && m == .mut) then changesPlace inner
  let t ← expr inner exp
  let held ← if bare then borrowedMode inner else pure none
  let written := if held.any (fun h => h == m || m == .shr) then m else written
  if written != m then report "P0202" g
  if written == .mut && m == .mut then changeable inner g
  -- only a place is borrowed (`P0220`)
  if f.kind g == "RefExpr" && !(← isPlaceExpr inner) then report "P0220" inner
  return t

/-- One argument against a parameter of mode `m` and type `t`: a value, a
place, or a tuple of places, each lent in the parameter's mode
(`values.place.tuple`). -/
partial def paramArg (g : Nat) (m : Mode) (t : Ty) : B Unit := do
  let f ← file
  let parts := f.nodes g
  if m == .val && erasedIndex (← read).w t then
    let _ ← lentPlace g m none
    return
  if m == .val || f.kind g != "TupleExpr" || !parts.any (f.kind · == "RefExpr") then
    let _ ← lentPlace g m (some t)
    return
  let expected : List (Option Ty) := match t with
    | .tuple ts => if ts.length == parts.size then ts.map some else parts.toList.map fun _ => none
    | _ => parts.toList.map fun _ => none
  let ts ← (parts.toList.zip expected).mapM fun (p, e) => lentPlace p m e
  let whole := Ty.tuple ts
  expect g whole (some t)
  record g whole

/-- The arguments of a call against the parameters, each with its mode
(`values.modes.call-site`). -/
partial def args (n : Nat) (params : Array (Mode × Ty)) : B Unit := do
  let f ← file
  -- a use of a macro holds its arguments after its name (`macro.use.call`)
  let some given := (if f.kind n == "BangExpr" then some (((f.nodes n).extract 1).filter (fun c => f.kind c != "MacroOption"))
    else (f.child n "Args").map f.nodes) | return
  if given.size != params.size then report "P0201" n
  for i in [0:given.size] do
    let g := given[i]!
    match params[i]? with
    | some (m, t) => paramArg g m t
    | none =>
      let inner := if f.kind g == "RefExpr" then (f.nodes g)[0]! else g
      let _ ← expr inner (some .unknown)

/-- A type with no parameter or unknown part: one a declaration fixes
whatever its caller. -/
partial def groundTy : Ty → Bool
  | .int _ | .float _ | .bool | .char | .str | .never | .nat | .logicInt | .prop => true
  | .adt _ args | .tuple args | .assoc _ _ args => args.all groundTy
  | .array t _ | .slice t => groundTy t
  | _ => false


/-- `f(..) # (..)`: what is written for each entry of `f`'s `needs`, in
order or by label. A proof entry takes a proof; which proposition it proves
is the kernel's (`fn.contract`). -/
partial def contractArgs (n call : Nat) (s : FnSig) : B Unit := do
  let f ← file
  let df := (← read).w.files[s.file]!.src
  let some needs := df.child s.node "Needs" | return
  let entries := (df.nodes needs).filter (df.kind · == "ContractItem")
  if entries.isEmpty then return
  if let some list := f.child n "Args" then
    if (f.nodes list).size != entries.size then report "P0201" list; return
  let some slots := contractSlots f df n entries | return
  for (entry, slot) in entries.toList.zip slots.toList do
    let some g := slot | continue
    -- a unit entry takes `()`, or borrows a place, in its mode
    -- (`fn.contract.unit`)
    let written := ((df.child entry "RefType").orElse (fun _ => df.child entry "TupleType"))
    if let some t := written then
      let (m, ty) := modeTy (← read).w { file := s.file, generics := #[], selfTy := none } t
      if ty == .tuple [] then
        let (given, inner) :=
          if f.kind g == "RefExpr" then (if f.has g "Mut" then Mode.mut else .shr, (f.nodes g)[0]!)
          else (.val, g)
        if given != m then report "P0202" g
        let _ ← expr inner (some (.tuple []))
        if given == .mut && m == .mut then changeable inner g
        continue
    -- any other typed entry takes a value or a borrow of its type, at
    -- the call's type arguments (`fn.contract.entries`); `_` is left to
    -- lookup
    let path := written.bind fun t => if df.kind t == "RefType" then (df.nodes t)[0]? else none
    let path := (path.orElse fun _ => df.child entry "PathType").filter (df.kind · == "PathType")
    if path.isSome && !(proofAnnotation df entry).isSome then
      if f.kind g == "Hole" then continue
      let annotation := (df.child entry "RefType").getD path.get!
      let vs := (((← get).requirements.reverse.find? (·.1 == call)).map (·.2.2)).getD #[]
      let sc : TyScope := { file := s.file, generics := s.generics, selfTy := s.owner, traitContext := s.traitContext }
      let (m, t) := modeTy (← read).w sc annotation
      paramArg g m (t.subst vs)
      continue
    if !(proofAnnotation df entry).isSome then continue
    let inner := if f.kind g == "RefExpr" then (f.nodes g)[0]! else g
    if f.kind g == "RefExpr" then report "P0202" g
    let _ ← expr inner (some .proof)

/-- `p(..) # (..)` through a function pointer whose type needs `needs`: one
for each entry, in order, as its entries have no names. -/
partial def pointerArgs (n : Nat) (needs : List Ty) : B Unit := do
  let f ← file
  if let some named := f.child n "NamedPerms" then report "P0224" named; return
  let some list := f.child n "Args" | return
  let given := (f.nodes list).toList
  if given.length != needs.length then report "P0201" list; return
  for (g, t) in given.zip needs do
    if f.kind g == "Hole" then continue
    let (m, t) := lentMode t
    let _ ← paramArg g m t

/-- The arguments of a call this stage does not know: each against a type
not known, which a number then takes. -/
partial def unknownArgs (n : Nat) : B Unit := do
  let f ← file
  let some given := (if f.kind n == "BangExpr" then some (((f.nodes n).extract 1).filter (fun c => f.kind c != "MacroOption"))
    else (f.child n "Args").map f.nodes) | return
  for g in given do
    let inner := if f.kind g == "RefExpr" then (f.nodes g)[0]! else g
    let _ ← expr inner (some .unknown)

/-- A logical call must select a logical declaration. Check the arguments
independently on failure, without applying runtime passing modes. -/
partial def illegalRuntimeCall (n : Nat) (s : FnSig) : B Bool := do
  if s.logic || !(← get).logic || (← read).opening == some n then return false
  if ← callsUnreachable n then return false
  report "P0230" n
  uncheckedArgs n
  return true

/-- The parameters and the result of a measure of the type `t`
(`types.logical.size`, `types.snapshot.size`): of its values, or of what
one is made of for an equation, and a function to `Nat` for each type
parameter whose values it holds. A run-time type's are of snapshots. -/
partial def measureSignature (a : Adt) (t : Ty) (m : MeasureMember) : B (Array Ty × Ty) := do
  let w := (← read).w
  let .adt key args := t | return (#[], .unknown)
  let logical := hasClass w a.file a.node "Logical"
  let value := fun (t : Ty) => if logical then pure t else snapTy t
  let mut params ← match m with
    | .equation (some v) =>
      let payload := ((a.variants[v]?).map (·.2)).getD []
      payload.toArray.mapM fun t => value (t.subst args.toArray)
    | .equation none =>
      if logical then pure (a.fields.map (·.ty.subst args.toArray)) else pure #[← value t]
    | _ => pure #[← value t]
  for (arg, i) in args.zipIdx do
    if holdsParam w key i [] then
      params := params.push (.arrow (← value arg) .nat)
  return (params, match m with | .equation _ => .proof | _ => .nat)

/-- Whether the function `i` may be named in the file `fi`. -/
partial def reaches (w : World) (fi i : Nat) : Bool :=
  visibleFrom w w.fns[i]!.vis w.fns[i]!.visFile fi

/-- A type's members of a name: without those private to their module where
the compiler has one of that name to give. -/
partial def pastPrivate (key name : String) (found : Array Nat) : B (Array Nat) := do
  let cx ← read
  if (measureMember cx.w key name).isNone then return found
  return found.filter (reaches cx.w cx.fi)

/-- The measure `name` of the type `key`, unless a member of its own has the
name; an equation about a struct is visible where its fields are. -/
partial def measureOf (key : String) (written : Option Ty) (last : Nat) :
    B (Option (Ty × Array Ty × Ty)) := do
  let cx ← read
  let some a := cx.w.adts[key]? | return none
  let logical := hasClass cx.w a.file a.node "Logical"
  let some m := measureMember cx.w key ((← file).text last) | return none
  if m == .equation none then
    if let some fl := a.fields.find? (fun fl => !visibleFrom cx.w fl.vis a.file cx.fi) then
      checkVisibility fl.vis a.file last
  let t ← match written with
    | some t => pure t
    | none => pure (Ty.adt key (← a.generics.toList.mapM fun _ => fresh))
  return some (t, ← measureSignature a t m)

partial def callSig (n : Nat) (s : FnSig) (receiver : Bool) (exp : Option Ty)
    (application : Array Ty := #[]) : B Ty := do
  if let some (.adt key _) := s.owner then
    let ctx ← read
    if (ctx.w.lang["macros.stmts"]? == some key || ctx.w.lang["macros.var"]? == some key) &&
        !computesCode ctx.w ctx.sig then
      report "P0271" n
      return .error
  rememberCallMode n s.retMode
  modify fun st => { st with calls := (n, s) :: st.calls }
  if ← illegalRuntimeCall n s then return .unknown
  let vs ← callTypes n s
  for (v,t) in vs.toList.zip application.toList do let _ ← unify v t
  let ps := s.params.map fun p => (p.mode, p.ty.subst vs)
  let ps := if receiver then
      match s.receiver, s.writtenReceiver <|> s.owner with
      | some (m, _), some o => #[(m, o.subst vs)] ++ ps
      | _, _ => ps
    else ps
  args n ps
  if !s.generics.isEmpty then
    -- Forgetting an expression's index never supplies a named type for
    -- a generic helper, even when the helper ignores the expression.
    let ctx ← read
    if computesCode ctx.w ctx.sig && computesCode ctx.w s then
      if (← vs.mapM zonk).any (erasedIndex ctx.w) then report "P0271" n
    modify fun st => {st with requirements := st.requirements.push (n,s,vs)}
  let t := s.ret.subst vs
  expect n t exp
  return t

/-- Short generic member paths use only declared evidence. Repeated evidence
for one application is one candidate; desired result types do not select it. -/
partial def boundMembers (actual : Ty) (name : String) : B (Array (Nat × TraitApplication)) := do
  let w := (← read).w
  let bounds ← availableMethodBounds actual
  let mut candidates := #[]
  for bound in bounds do
    for i in (w.traitMembers[bound.key]?).getD #[] do
      if w.fns[i]!.name == name && !candidates.contains (i,bound) then
        candidates := candidates.push (i,bound)
  return candidates

/-- Whether `n` calls std's `unreachable` (lang item `unreachable`). -/
partial def callsUnreachable (n : Nat) : B Bool := do
  let f ← file
  if f.kind n != "CallExpr" then return false
  let some callee := (f.nodes n)[0]? | return false
  if f.kind callee != "PathExpr" then return false
  let some last := (pathToks f callee).back? | return false
  let some lang := (← read).w.lang.get? "unreachable" | return false
  match ← nameOf last with
  | .item key => return key == lang
  | _ => return false

/-- The arguments of a call not checked against anything. -/
partial def uncheckedArgs (n : Nat) : B Unit := do
  let f ← file
  let some a := f.child n "Args" | return
  for g in f.nodes a do
    let inner := if f.kind g == "RefExpr" then (f.nodes g)[0]? else some g
    if let some e := inner then
      let t ← expr e none
      let _ ← unify t .unknown

/-- A trait value built from one argument (`gen.any.construct`): the
argument is checked against the body with a witness still to be found for
each binder; the witnesses are checked against the bounds when the body's
types are known (`anyWitnesses`). -/
partial def constructAny (n callee : Nat) (any : Option Ty) (exp : Option Ty) : B Ty := do
  let t ← constructed n callee any
  expect n t exp
  return t

partial def constructed (n callee : Nat) (any : Option Ty) : B Ty := do
  let f ← file
  let args := ((f.child n "Args").map f.nodes).getD #[]
  let some any := any | do
    report "P0254" callee
    uncheckedArgs n
    return .error
  let any ← resolvedType any
  let .any binders body := any | do
    -- a malformed type was reported where it is written
    uncheckedArgs n
    return .error
  if args.size != 1 then
    report "P0201" ((f.child n "Args").getD n)
    uncheckedArgs n
    return any
  let ws ← binders.toArray.mapM (fun _ => fresh)
  let _ ← expr args[0]! (some (body.instantiate ws))
  modify fun st => { st with constructions := st.constructions.push (n, any, ws) }
  return any

/-- The trait's member that `<T as Tr>::f` names, where something says that
`T` implements `Tr`, or an error. -/
partial def qualifiedMember (n : Nat) : B (Option QualifiedMember) := do
  let f ← file
  let w := (← read).w
  let ts := (f.nodes n).filter (fun c => isType (f.kind c))
  let some receiver := ts[0]? | return none
  let some traitPath := ts[1]? | return none
  let some last := (segments f traitPath).1.back? | return none
  let tok := (f.child n "Ident").getD n
  let .item key ← nameOf last | do
    report "P0203" tok
    return none
  if onlyUsing w key (f.text tok) then
    report "P0229" tok
    return none
  let sc := (← scope)
  for (code,pos) in typeErrors w (← read).fi receiver (some sc) do report code pos
  let written := readTy w sc receiver
  applies receiver written
  let some arguments ← traitArguments w sc key traitPath (segments f traitPath).2 | return none
  -- an implementation is found for what a projection stands for:
  -- `ModelOf<u32>` is `Nat`. A bound may name the projection itself
  let receiver ← projectionsResolved written
  let app : TraitApplication := {key,receiver,arguments}
  -- Model is total on type parameters. This is the same implicit
  -- evidence that makes ModelOf<T> well formed without T : Model.
  let total := w.lang.get? "model" == some key && arguments.isEmpty &&
    match receiver with
    | .param i => sc.generics[i]?.any (·.kind == .type)
    | _ => false
  let explicit := total || (← bounds).contains app || (← bounds).contains {app with receiver := written}
  let parameters := traitGenerics w key
  let ordinary (args : Array Ty) :=
    (parameters.zip args).toList.filterMap fun (param, arg) =>
      if param.kind == .logical then none else some arg
  -- Keep the written projection for declared evidence. For concrete
  -- selection use the type it denotes in the current implementation.
  let actual ← resolvedType receiver
  let candidates := (Array.range w.instances.size).filter fun j =>
    let inst := w.instances[j]!
    inst.application.key == key && receiverMayMatch w
      (.tuple (inst.application.receiver :: ordinary inst.application.arguments))
      (.tuple (actual :: ordinary arguments))
  let members := ((w.traitMembers[key]?).getD #[]).filter fun i => w.fns[i]!.name == f.text tok
  -- A parameter has its model bound implicitly. A concrete type without
  -- a written implementation has its structural model (types.logical.model).
  let implicitModel := w.lang.get? "model" == some key &&
    (candidates.isEmpty || (match receiver with | .param _ => true | _ => false))
  let inherited := !explicit && candidates.size != 1 &&
    (implicitModel ||
      ((candidates.size > 1 || !(← bounds).isEmpty) &&
        Queries.qualifiedEvidence w sc (← bounds) app (candidates.size > 1)))
  -- a member of a trait the receiver, known exactly, does not implement:
  -- the missing implementation is the error (as `check.rs` does)
  if members.size == 1 && !explicit && !inherited && candidates.isEmpty &&
      knownExactly receiver then
    report "P0225" ts[0]!
    return none
  if members.size != 1 || (!explicit && !inherited && candidates.size != 1) then
    report (if candidates.size > 1 then "P0219" else "P0203") tok
    return none
  let selected := if explicit || candidates.size != 1 then none else candidates[0]?
  return some {declared := members[0]!, tok, actual := #[receiver] ++ arguments, selected}

partial def call (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let callee := (f.nodes n)[0]!
  let w := (← read).w
  -- `P(e, ..)`: a declared proposition at its arguments
  if f.kind callee == "PathExpr" then
    if let some (key, of) ← propNamed callee then
      applyProp n callee key of (((f.child n "Args").map f.nodes).getD #[])
      expect n .prop exp
      return .prop
  if f.kind callee == "QualifiedExpr" then
    let some m ← qualifiedMember callee | do
      unknownArgs n
      return .error
    let sig := w.fns[m.declared]!
    checkVisibility sig.vis sig.visFile m.tok
    return ← callSig n sig true exp m.actual
  if f.kind callee == "PathExpr" then
    let toks := pathToks f callee
    let some last := toks.back? | return .error
    -- a trait value's constructor (`gen.any.construct`): `Any<..>`, an
    -- alias of a trait value type, or bare `Any`, which takes the
    -- expected trait value type
    let anyExpected ← match exp with
      | some e => do
        let e ← shallow e
        pure (match e with | .any .. => some e | _ => none)
      | none => pure none
    let constructed : Option (Option Ty) ← match ← nameOf last with
      | .builtin "any" "Any" =>
        if (segments f callee).2.isSome then pure (some (some (readTy.anyTy w (← scope) callee [])))
        else pure (some anyExpected)
      | .item key =>
        if traitValueAlias w key 33 then pure (some (some (readTy.pathTy w (← scope) callee [])))
        else pure none
      | _ => pure none
    if let some any := constructed then return ← constructAny n callee any exp
    match ← nameOf last with
    | .loc d "nested" =>
      if let some i := w.localFns[keyOf w.files[(← read).fi]! d]? then return ← callSig n w.fns[i]! false exp
    | .item key =>
      -- Only the logical alignment and range queries admit unsized types.
      if ["mem.size_of", "mem.align_of", "layout.size", "layout.count", "layout.log"].any
          (fun tag => w.lang.get? tag == some key) then
        for arg in argNodes f (segments f callee).2 do
          if unsizedType w (readTy w (← scope) arg) then report "P0263" arg
      -- A proof uses the logical query from the runtime layout
      -- operation's contract. Resolve aliases by declaration identity.
      if (← get).logic then
        for (runtime, logical) in [("mem.size_of", "layout.size"), ("mem.align_of", "layout.align")] do
          if w.lang.get? runtime == some key then
            if let some query := w.lang.get? logical then
              if let some i := w.fnOf[query]? then return ← callSig n w.fns[i]! false exp
      if w.kinds[key]? == some "MacroItem" then
        -- A macro is used as `m!(..)`.
        report "P0274" callee
        unknownArgs n
        return .error
      if let some i := w.fnOf[key]? then
        if computesCode w w.fns[i]! && !computesCode w (← read).sig then
          report "P0271" last
          return .error
        return ← callSig n w.fns[i]! false exp
      if let some a := (w.adts[key]?).filter (·.tuple) then
        -- `Name(e, ..)`: a tuple struct built by position (`types.struct.tuple.literal`)
        let mexp ← modelExpected exp
        let (vs, model) ← builtArguments callee key a.generics mexp
        let given := ((f.child n "Args").map f.nodes).getD #[]
        if given.size != a.fields.size then report "P0205" ((f.child n "Args").getD n)
        for (g, i) in given.zipIdx do
          match a.fields[i]? with
          | none => let _ ← expr g none
          | some fl =>
            checkVisibility fl.vis a.file g
            if fl.logical then let _ ← expr g none
            else
              let u := fl.ty.subst vs
              let _ ← expr g (some (← partModel model u))
        let t := match model, mexp with
          | some _, some e => e
          | _, _ => Ty.adt key vs.toList
        expect n t exp
        return t
      if w.adts.contains key then
        -- a struct is built with `S { .. }`, not called (`P0209`)
        report "P0209" last
        unknownArgs n
        return .error
    | .variant key v =>
      if let some a := w.adts[key]? then
        let mexp ← modelExpected exp
        let (vs, model) ← builtArguments callee key a.generics mexp (functions := exp)
        let payload := (a.variants[v]?.map (·.2)).getD []
        -- a variant of a structural model holds its parts' models
        let parts ← payload.mapM fun u => do
          let u := u.subst vs
          partModel model u
        let mut bad := false
        if let some al := f.child n "Args" then
          for g in f.nodes al do
            if f.kind g == "RefExpr" then
              -- what a variant holds is a value (`values.second-class`)
              report "P0211" g
              bad := true
        if bad then
          if let some al := f.child n "Args" then
            let given := f.nodes al
            if given.size != payload.length then report "P0201" n
            for (g, u) in given.toList.zip (parts ++ List.replicate given.size .unknown) do
              if f.kind g == "RefExpr" then
                let _ ← expr (f.nodes g)[0]! none
                record g .error
              else let _ ← expr g (some u)
          let t := match model, mexp with
            | some _, some e => e
            | _, _ => Ty.adt key (vs.toList.map fun _ => Ty.error)
          expect n t exp
          return t
        args n (parts.toArray.map fun t => (Mode.val, t))
        let t := match model, mexp with
          | some _, some e => e
          | _, _ => Ty.adt key vs.toList
        expect n t exp
        return t
      let given := ((f.child n "Args").map f.nodes).getD #[]
      if let some t ← armWithoutProof n (.variant key v) given then
        expect n t exp
        return t
    | .member =>
      -- `Type::f(..)`: a declared associated function; a primitive's
      -- concrete trait implementations participate in the same lookup.
      if toks.size >= 2 then
        let qualifier := toks[toks.size - 2]!
        if let .item key ← nameOf qualifier then
          if w.kinds[key]? == some "TraitItem" then
            if onlyUsing w key (f.text last) then
              report "P0229" last
              return .error
            let some member := ((w.traitMembers[key]?).getD #[]).find?
                (fun i => w.fns[i]!.name == f.text last) | do
              report "P0203" last
              unknownArgs n
              return .error
            let sig := w.fns[member]!
            if sig.receiver.isNone then
              report "P0203" last
              unknownArgs n
              return .error
            let parts := (f.nodes callee).filter (fun c => f.kind c == "PathSeg")
            let segment := parts[toks.size - 2]!
            let sc := (← scope)
            let some arguments ← traitArguments w sc key segment (f.child segment "GenericArgs") | do
              unknownArgs n
              return .error
            checkVisibility sig.vis sig.visFile last
            -- The ordinary argument checker fixes Self from the explicit
            -- receiver. The function's requirements then check the evidence.
            let receiver ← fresh
            return ← callSig n sig true exp (#[receiver] ++ arguments)
      if toks.size == 2 then
        if f.text last == "from" then
          if let .builtin "prim" "char" := ← nameOf toks[0]! then
            checkBuiltinArgs n
            args n #[(.val, .int "u32")]
            expect n .char exp
            return .char
        if f.text last == "from_bits" then
          if let .builtin "prim" name := ← nameOf toks[0]! then
            if name == "f32" || name == "f64" then
              checkBuiltinArgs n
              let r := Ty.float (if name == "f32" then 32 else 64)
              args n #[(.val, .int (if name == "f32" then "u32" else "u64"))]
              expect n r exp
              return r
        let sc : TyScope ← scope
        let abstractReceiver : Option Ty := match ← nameOf toks[0]! with
          | .loc d "generic" | .loc d "hidden" => sc.generics.findIdx? (·.decl == d) |>.map Ty.param
          | .selfType => match sc.selfTy with
            | some t@(.param _) | some t@(.assoc ..) => some t
            | _ => none
          | _ => none
        if let some receiver := abstractReceiver then
          if let some segment := ((f.nodes callee).filter (fun c => f.kind c == "PathSeg"))[0]? then
            if (f.child segment "GenericArgs").isSome || (f.child segment "ValueArgs").isSome then
              report "P0201" segment
              unknownArgs n
              return .error
          let candidates ← boundMembers receiver (f.text last)
          if candidates.isEmpty then
            let all : Array (Nat × Option Nat) ← concreteMembers last receiver (f.text last) #[] #[] true
            let extra := all.filter fun choice =>
              choice.2.any fun j => w.instances[j]!.application.receiver matches .param _
            if let #[choice] := extra then return ← associatedConcreteCall n last receiver choice exp
            report (if extra.isEmpty then "P0203" else "P0219") last
            unknownArgs n
            return .error
          if candidates.size != 1 then
            report (if candidates.isEmpty then "P0203" else "P0219") last
            unknownArgs n
            return .error
          let (i,app) := candidates[0]!
          let sig := w.fns[i]!
          checkVisibility sig.vis sig.visFile last
          return ← callSig n sig true exp (#[app.receiver] ++ app.arguments)
      -- Use the same candidates for Self::f and an explicitly named
      -- scalar carrier. A logical primitive has no nominal item key.
      if toks.size == 2 then
        let sc ← scope
        let concreteReceiver := match ← nameOf toks[0]! with
          | .selfType => sc.selfTy
          | .builtin "logical" "Nat" => some Ty.nat
          | .builtin "logical" "Int" => some Ty.logicInt
          | .builtin "prim" "bool" => some Ty.bool
          | .builtin "prim" "char" => some Ty.char
          | .builtin "prim" "str" => some Ty.str
          | .builtin "prim" "f32" => some (Ty.float 32)
          | .builtin "prim" "f64" => some (Ty.float 64)
          | _ => none
        -- `Static<str>::f`: an argument that is left out is inferred
        let builtIn : Option (Ty → Ty) := match ← nameOf toks[0]! with
          | .builtin "mem" "Ptr" => some .ptr
          | .builtin "mem" "Static" => some .static
          | _ => none
        if let some make := builtIn then
          let written := ((f.nodes callee).filter (fun c => f.kind c == "PathSeg"))[0]?.bind (f.child · "GenericArgs")
          let given := argNodes f written
          let target ← match given[0]? with
            | some a => pure (readTraitArgument w sc none a)
            | none => fresh
          let receiver := make target
          let (own,legacy) := ownMethods w receiver (f.text last)
          let candidates ← concreteMembers last receiver (f.text last) own legacy true
          if let some i := oneTraitMember w candidates then
            checkVisibility w.fns[i]!.vis w.fns[i]!.visFile last
            return ← callSig n w.fns[i]! true exp #[receiver]
          if candidates.size != 1 then
            report (if candidates.isEmpty then "P0203" else "P0219") last
            unknownArgs n
            return .error
          return ← associatedConcreteCall n last receiver candidates[0]! exp
        if let some receiver := concreteReceiver then
          if let some segment := ((f.nodes callee).filter (fun c => f.kind c == "PathSeg"))[0]? then
            if (f.child segment "GenericArgs").isSome || (f.child segment "ValueArgs").isSome then
              report "P0201" segment
              unknownArgs n
              return .error
          let (own,legacy) := ownMethods w receiver (f.text last)
          let own ← match receiver with
            | .adt key _ => pastPrivate key (f.text last) own
            | _ => pure own
          let candidates ← concreteMembers last receiver (f.text last) own legacy true
          if let some i := oneTraitMember w candidates then
            checkVisibility w.fns[i]!.vis w.fns[i]!.visFile last
            return ← callSig n w.fns[i]! true exp #[receiver]
          if candidates.isEmpty then
            if let .adt key _ := receiver then
              if let some (_, params, ret) ← measureOf key (some receiver) last then
                -- which type it is about, for the stages after this one
                record callee receiver
                args n (params.map fun t => (.val, t))
                expect n ret exp
                return ret
          if candidates.isEmpty && unknownTraitMaySupply w receiver then
            unknownArgs n
            return .unknown
          if candidates.size != 1 then
            report (if candidates.isEmpty then "P0203" else "P0219") last
            unknownArgs n
            return .error
          return ← associatedConcreteCall n last receiver candidates[0]! exp
      if toks.size ≥ 2 then
        if let .builtin "prim" integer ← nameOf toks[toks.size - 2]! then
          if intNames.contains integer then
            let own := (w.intMethods[integer]?).getD #[]
            let legacy := (w.intIfaceMethods[integer]?).getD #[]
            let candidates ← concreteMembers last (.int integer) (f.text last) own legacy true
            if let some i := oneTraitMember w candidates then
              checkVisibility w.fns[i]!.vis w.fns[i]!.visFile last
              return ← callSig n w.fns[i]! true exp #[.int integer]
            if candidates.size > 1 then
              report "P0219" last
              unknownArgs n
              return .error
            if let some choice := candidates[0]? then
              return ← associatedConcreteCall n last (.int integer) choice exp
            -- a member of `Model`, which every type meets (`types.logical.model`)
            if let some i := modelTraitMember w (f.text last) then
              checkVisibility w.fns[i]!.vis w.fns[i]!.visFile last
              return ← callSig n w.fns[i]! true exp #[.int integer]
            if ["truncate", "try_from", "narrow"].contains (f.text last) then
              unsupported "integer conversion method declarations await the conversion/generic work"
              unknownArgs n
              return .unknown
            if !["lend", "lend_mut", "acquire", "release"].contains (f.text last) then
              report "P0203" last
              unknownArgs n
              return .error
        let owner ← match ← nameOf toks[toks.size - 2]! with
          | .item key => pure (some key)
          | .selfType => match (← read).sig.owner with
            | some (.adt k _) => pure (some k)
            | _ => pure none
          | _ => pure none
        if let some key := owner then
          let name := f.text last
          let qualifier ← qualifierType callee key
          let own ← pastPrivate key name ((w.methods[key]?).getD #[])
          if let some i := own.find? (fun i => w.fns[i]!.name == name) then
            if let some written := qualifier then
              return ← associatedConcreteCall n last written (i, none) exp
            checkVisibility w.fns[i]!.vis w.fns[i]!.visFile last
            return ← callSig n w.fns[i]! true exp
          -- a member of a trait the type implements
          if let some a := w.adts[key]? then
            let receiver ← match qualifier with
              | some written => pure written
              | none => pure (Ty.adt key (← a.generics.toList.mapM fun _ => fresh))
            let candidates ← concreteMembers last receiver name #[] ((w.ifaceMethods[key]?).getD #[])
            if candidates.size == 1 then
              return ← associatedConcreteCall n last receiver candidates[0]! exp
            if let some i := oneTraitMember w candidates then
              checkVisibility w.fns[i]!.vis w.fns[i]!.visFile last
              return ← callSig n w.fns[i]! true exp #[receiver]
            -- members of different traits stay ambiguous (`mod.method.clash`)
            if candidates.size > 1 then
              report "P0219" last
              unknownArgs n
              return .error
            -- a member of `Model`, which every type meets (`types.logical.model`)
            if candidates.isEmpty then
              if let some i := modelTraitMember w name then
                checkVisibility w.fns[i]!.vis w.fns[i]!.visFile last
                return ← callSig n w.fns[i]! true exp #[receiver]
              -- the measure of its values (`types.logical.size`)
              if let some (_, params, ret) ← measureOf key (some receiver) last then
                -- which type it is about, for the stages after this one
                record callee receiver
                args n (params.map fun t => (.val, t))
                expect n ret exp
                return ret
              if !unknownTraitMaySupply w receiver &&
                  !["lend", "lend_mut", "acquire", "release"].contains name then
                report "P0203" last
                unknownArgs n
                return .error
      if ["lend", "lend_mut", "acquire", "release"].contains (f.text last) then
        unsupported "universal place-method signatures are not represented"
      unknownArgs n
      return .unknown
    | _ => pure ()
  -- something this stage does not know how to call: a closure, a function
  -- pointer, a function of `std` still to be written
  let ty ← expr callee none
  -- a parameter of a proof closure, written without its type, is a
  -- hypothesis where it is applied: a function would need its type
  if (← get).logic then
    if let .var i ← shallow ty then
      if ← (← get).hypotheses.anyM (fun h => return (← shallow h) == .var i) then
        let _ ← unify ty .proof
  match ← shallow ty with
  -- a proof of a `forall` applied to values: a proof of its body at them,
  -- whose proposition the kernel finds (`logic.prop.forall`)
  | .proof =>
    let was := (← get).logic
    modify fun st => { st with logic := true }
    -- each argument is a term, its type as found: a number nothing fixes
    -- is a `Nat` (`types.logical`); `_` is a proof, of a premise
    -- (`logic.hole`), and so is a closure that is no function of the logic
    if let some a := f.child n "Args" then
      for g in f.nodes a do
        let _ ← expr g (if f.kind g == "Hole" || proves f g then some .proof else none)
    modify fun st => { st with logic := was }
    expect n .proof exp
    return .proof
  -- through a function pointer (`fn.pointer.call`)
  | .fnPtr ps r _ =>
    if (← get).logic then
      report "P0206" callee
      unknownArgs n
      return .error
    modify fun st => { st with pointerCalls := st.pointerCalls.push (n, ps) }
    args n ((ps.filter (fun p => !(p matches .entry ..))).toArray.map lentMode)
    expect n r exp
    return r
  | .int _ | .float _ | .bool | .char | .str | .tuple _ | .array .. | .adt .. | .ptr _ | .static _ =>
    report "P0209" ((pathToks f callee).back?.getD callee)
    unknownArgs n
    return .error
  -- a function of the logic applied to terms: each argument at its
  -- parameter's type, one at a time (`logic.fn.closure`)
  | .arrow .. =>
    let args := match f.child n "Args" with
      | some a => f.nodes a
      | none => #[]
    let mut fty := ty
    for i in [0:args.size] do
      match ← shallow fty with
      | .arrow p r =>
        let was := (← get).logic
        modify fun st => { st with logic := true }
        let _ ← expr args[i]! (some p)
        modify fun st => { st with logic := was }
        fty := r
      | _ =>
        report "P0201" args[i]!
        for g in args.extract i args.size do
          let _ ← expr g (some .unknown)
        return .error
    expect n fty exp
    return fty
  | _ =>
    unknownArgs n
    return .unknown

/-- The member of one trait that several same-named candidates each
implement, at the trait's different arguments (`impl Truncate<u8> for u16`,
`impl Truncate<i8> for u16`): a call of the name is a call of that member,
whose arguments choose the implementation (`mod.method.clash`). None where
an inherent method or a second trait is among them. -/
partial def oneTraitMember (w : World) (cands : Array (Nat × Option Nat)) : Option Nat := do
  guard (cands.size > 1)
  let keys ← cands.toList.mapM fun (_, j) => j.map (w.instances[·]!.application.key)
  let k ← keys.head?
  guard (keys.all (· == k))
  return cands[0]!.1

/-- An accessible inherent method takes precedence over trait methods; with
none, trait methods take precedence over inaccessible inherent ones
(`mod.method.clash`). `associated`: a path call, which may name a method
without a receiver. -/
partial def preferInherent (w : World) (fi : Nat) (associated : Bool)
    (cands : Array (Nat × Option Nat)) : Array (Nat × Option Nat) :=
  let inherent := fun (c : Nat × Option Nat) => c.2.isNone && !w.fns[c.1]!.implementsTrait
  let visibleInherent := fun (c : Nat × Option Nat) =>
    let sig := w.fns[c.1]!
    inherent c && visibleFrom w sig.vis sig.visFile fi && (associated || sig.receiver.isSome)
  if cands.any visibleInherent then cands.filter visibleInherent
  else if cands.any (!inherent ·) then cands.filter (!inherent ·)
  else cands

/-- An implementation of a trait that the program does not have may supply
any member, by a default body that nothing shows. The trait's name is the
mistake, and a call of such a member is not a second one. -/
partial def unknownTraitMaySupply (w : World) (receiver : Ty) : Bool :=
  match receiver with
  | .adt key _ => ((w.ifaceReceivers[key]?).getD #[]).any fun (h, members) =>
      members.isNone && receiverMayMatch w h receiver
  | _ => false

/-- Whether a trait can be named from the file `fi`. One that cannot is in
scope nowhere there (`mod.method.outside`). -/
partial def traitNameable (w : World) (fi : Nat) (key : String) : Bool :=
  match w.locate key with
  | some (declFile, n) =>
    visibleFrom w (visibility w.files[declFile]!.src n) declFile fi
  | none => true

/-- The functions `name` of the `impl` blocks of a type, and those of its
implementations of traits that the program does not have. A list by the type
alone also holds other names. -/
partial def ownMethods (w : World) (t : Ty) (name : String) : Array Nat × Array Nat :=
  match t with
  | .adt key _ => ((w.methods[key]?).getD #[], (w.ifaceMethods[key]?).getD #[])
  | .int integer => ((w.intMethods[integer]?).getD #[], (w.intIfaceMethods[integer]?).getD #[])
  | .ptr _ => (w.ptrMethods, w.ptrIfaceMethods)
  | .static _ => (w.staticMethods, w.staticIfaceMethods)
  | .array .. => (w.sequenceMethods.getD (true, name) #[], #[])
  | .slice _ => (w.sequenceMethods.getD (false, name) #[], #[])
  | _ => (w.scalarMethods.getD t.text #[], #[])

/-- A concrete call exposes the trait declaration, including default members.
Ordinary methods and trait applications share one ambiguity check, where an
accessible ordinary method takes precedence over trait methods
(`mod.method.clash`); a method call needs one with a receiver. A method of a
trait that cannot be named here is a candidate only when there is no other,
for the call to say that it is not visible. -/
partial def concreteMembers (at_ : Nat) (actual : Ty) (name : String) (own : Array Nat)
    (legacy : Array Nat) (associated : Bool := false)
    (eligible : Nat → Bool := fun _ => true) : B (Array (Nat × Option Nat)) := do
  let w := (← read).w
  let mut out := #[]
  let mut hidden := none
  for i in own ++ legacy do
    let sig := w.fns[i]!
    -- the trait's own declaration, below, stands for these
    if sig.implementedTrait.isSome then continue
    if sig.name == name && eligible i && sig.owner.all (fun h => receiverMayMatch w h actual) then
      out := out.push (i,none)
  for j in [:w.instances.size] do
    let inst := w.instances[j]!
    if !receiverMayMatch w inst.application.receiver actual then continue
    let nameable := traitNameable w (← read).fi inst.application.key
    for i in (w.traitMembers[inst.application.key]?).getD #[] do
      if w.fns[i]!.name == name && eligible i then
        if nameable then out := out.push (i,some j)
        else if hidden.isNone then hidden := some (i,some j)
  if out.isEmpty then return hidden.toArray
  -- Loose examples also permit a fallback to unimported traits. A
  -- lexical declaration, import or bound takes precedence over it.
  if out.size > 1 then
    let f ← file
    let pos := f.elems[at_]!.start
    let bs ← bounds
    let visible := out.filter fun (_,j) => j.all fun j =>
      let key := w.instances[j]!.application.key
      bs.any (fun b => b.key == key && b.receiver == actual) ||
        f.methodScopes.any fun ((lo,hi), tr) => tr == key && lo ≤ pos && pos < hi
    if !visible.isEmpty then out := visible
  let choices := preferInherent w (← read).fi associated out
  if choices.size > 1 && choices.any (fun c => c.2.any fun j =>
      w.instances[j]!.application.receiver matches .param _) then
    return ← choices.filterM (methodHolds actual)
  return choices

/-- The type `Box<u32, A>` of a path `Box<u32, A>::f` through the item `key`,
where the path writes its arguments. -/
partial def qualifierType (path : Nat) (key : String) : B (Option Ty) := do
  let f ← file
  let segs := (f.nodes path).filter (f.kind · == "PathSeg")
  if segs.size < 2 then return none
  let some written := f.child segs[segs.size - 2]! "GenericArgs" | return none
  writtenData written key

/-- The type of the declaration `key` at the arguments `written`. -/
partial def writtenData (written : Nat) (key : String) : B (Option Ty) := do
  let f ← file
  let w := (← read).w
  let some a := w.adts[key]? | return none
  let given := argNodes f (some written)
  let required := (a.generics.filter (·.default.isNone)).size
  if given.size > a.generics.size || given.size < required then report "P0201" written
  for (g, node) in a.generics.zip given do
    if g.kind == .const then
      for (code, pos) in countErrors w (← read).fi node (some (← scope)) do report code pos
    else if g.kind == .type then
      for (code, pos) in typeErrors w (← read).fi node (some (← scope)) do report code pos
  return some (readTy.adtTy w (← scope) key (some written) [])

/-- The type arguments that a path to a struct or to a variant names: after
the type, as in `Option<u8>::Some`, or at the end, as in `Some<u8>`. `Self`
has those of the type that it stands for. -/
partial def namedArguments (path : Nat) (key : String) : B (Option (Array Ty)) := do
  let f ← file
  let segs := (f.nodes path).filter (f.kind · == "PathSeg")
  let named ← match segs.back?.bind (f.child · "GenericArgs") with
    | some written => writtenData written key
    | none => qualifierType path key
  let isSelf := (pathToks f path).any (f.kind · == "SelfUpper")
  let named ← if named.isNone && isSelf then pure (← scope).selfTy else pure named
  let some (.adt of args) := named | return none
  return if of == key then some args.toArray else none

/-- `adtArguments` of what a path builds, where the path may name the
arguments itself. If it names none, the type `functions` that is expected
gives them where one is a function pointer (`functionArguments`). -/
partial def builtArguments (path : Nat) (key : String) (gens : Array Generic)
    (exp : Option Ty) (functions : Option Ty := none) : B (Array Ty × Option View) := do
  let (args, model) ← adtArguments key gens exp
  let some named ← namedArguments path key
    | if model.isNone then
        let args := (← functionArguments key functions).getD args
        applies path (.adt key args.toList)
        return (args, none)
      return (args, model)
  -- one that isn't known here is what it is used as
  if model.isNone then
    let args := (named.zip args).map fun (t, arg) => if t == .unknown then arg else t
    applies path (.adt key args.toList)
    return (args, none)
  let mut same := true
  for (t, arg) in named.zip args do
    if same then same ← unify t arg
  if !same then report "P0200" path
  return (args, model)

/-- A type path fixes the implementation receiver without supplying a value
receiver; any `self` parameter remains an explicit first call argument. -/
partial def associatedConcreteCall (n tok : Nat) (rt : Ty) (choice : Nat × Option Nat)
    (exp : Option Ty) : B Ty := do
  let w := (← read).w
  let sig := w.fns[choice.1]!
  checkVisibility sig.vis sig.visFile tok
  if let some j := choice.2 then
    modify fun st => { st with selections := st.selections.insert n j }
    let inst := w.instances[j]!
    let is ← instantiate inst.generics
    let app := inst.application
    let _ ← unify (app.receiver.subst is) rt
    return ← callSig n sig true exp ((#[app.receiver] ++ app.arguments).map (·.subst is))
  let vs ← instantiate sig.generics
  if let some selfTy := sig.owner then
    let _ ← unify (selfTy.subst vs) rt
  return ← callSig n sig true exp vs

partial def concreteCall (n recv : Nat) (rt : Ty) (choice : Nat × Option Nat)
    (exp : Option Ty) : B Ty :=
  selectedCall n recv rt rt {member := choice.1, instance_ := choice.2} exp

/-- The call `n` of the method `choice` of the type `of`, on a receiver of
the type `rt`: `of` itself, or a type that leads to it. -/
partial def selectedCall (n recv : Nat) (rt of : Ty) (choice : MethodChoice)
    (exp : Option Ty) : B Ty := do
  let f ← file
  let w := (← read).w
  let sig := w.fns[choice.member]!
  rememberCallMode n sig.retMode
  modify fun st => { st with calls := (n, sig) :: st.calls }
  let tok := (f.child n "Ident").getD n
  checkVisibility sig.vis sig.visFile tok
  if sig.receiver.isNone then
    unknownArgs n
    report "P0203" tok
    return .error
  if ← illegalRuntimeCall n sig then return .unknown
  let vs ← callTypes n sig
  if let some bound := choice.bound then
    for (v,t) in vs.toList.zip (bound.receiver :: bound.arguments.toList) do
      let _ ← unify v t
  else if let some j := choice.instance_ then
    modify fun st => { st with selections := st.selections.insert n j }
    let inst := w.instances[j]!
    let is ← instantiate inst.generics
    let app := inst.application
    let _ ← unify (app.receiver.subst is) of
    for (v,t) in vs.toList.zip (app.receiver :: app.arguments.toList) do
      let _ ← unify v (t.subst is)
  else if let some selfTy := sig.owner then
    let owner := match of, sig.writtenReceiver with
      | .snap t, some (.snap _) => t
      | _, _ => of
    match selfTy with
    | .array .. | .slice _ => expect recv owner (some (selfTy.subst vs))
    | _ => let _ ← unify (selfTy.subst vs) owner
  if let some written := sig.writtenReceiver then expect recv rt (some (written.subst vs))
  if let some (.mut, _) := sig.receiver then changedReceiver n recv
  args n (sig.params.map fun p => (p.mode,p.ty.subst vs))
  if !sig.generics.isEmpty then
    modify fun st => {st with requirements := st.requirements.push (n,sig,vs)}
  let result := sig.ret.subst vs
  expect n result exp
  return result

/-- The receiver of the call `n` of a method that takes `&mut self`, and
the step that the call leaves out before it. -/
partial def changedReceiver (n recv : Nat) : B Unit := do
  if (← get).steps.contains n then
    if !(← stepChanges n) then return
    let f ← file
    let base := resultBase f recv
    if f.kind base == "PathExpr" && (← placeRoot base).isNone then
      report "P0210" recv
      return
  changeable recv recv

/-- The type of `x` where `recv` is `model!(x)` of a declared model. -/
partial def modelOperandOf (recv : Nat) : B (Option Ty) := do
  let f ← file
  if f.kind recv == "ParenExpr" then
    match f.nodes recv with
    | #[inner] => return ← modelOperandOf inner
    | _ => return none
  if !(← get).logic then return none
  match (← get).modelOperand with
  | some (at_, t) => return if at_ == recv then some t else none
  | none => return none

/-- `x.m(..)` (`ops.deref.auto`): the first type that has the method, from
that of `x` on. A type has those whose receiver is written with it too, of a
type further on. Where none has one, the first with a method whose bounds do
not hold is the one meant, and its call says which. -/
partial def methodCall (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let recv := (f.nodes n)[0]!
  let rt ← expr recv none
  -- Start an explicit model capture on the declared type too.
  let rt := (← modelOperandOf recv).getD rt
  let rt ← zonk (← resolvedType rt)
  let name := ((f.children n).find? (fun c => f.kind c == "Ident")).map f.text |>.getD ""
  let w := (← read).w
  -- The library can read the element snapshots of an array or text
  -- from the place itself, or from an explicit snapshot in logic code.
  if name == "element_snapshots" && w.files[(← read).fi]!.standard &&
      (f.child n "Args").any (fun a => (f.nodes a).isEmpty) then
    let logical := (← get).logic
    let owner := match rt with
      | .snap inner => if logical then inner else rt
      | _ => rt
    let element := match owner with
      | .array t _ => some t
      | .str => some (Ty.int "u8")
      | _ => none
    if let some t := element then
      let some list := w.lang["list"]? | return .unknown
      let result := Ty.adt list [← snapTy t]
      expect n result exp
      return result
  if (name == "require" || name == "require_with") && computesCode w (← read).sig then
    if let .adt key _ := rt then
      let field := w.lang["macros.field"]? == some key
      if field || (expressionIndex w rt).any (erasedIndex w) then
        checkBuiltinArgs n
        if name == "require_with" then
          let some key := w.lang["macros.name"]? | report "P0271" n; return .error
          args n #[(.val, .adt key [])]
        else args n #[]
        if let some target := exp then
          if !field && expressionWitness w target then return target
          if field && (fieldEvidence w target).isSome then
            modify fun st => { st with fieldRequests := st.fieldRequests.push n }
            return target
        report "P0271" n
        return .error
  if (← get).logic || (← hasMethod n rt name) then return ← methodOn n recv rt name exp
  let mut way ← further { types := #[rt] }
  let mut i := 0
  while i < way.types.size do
    let here := way.types[i]!
    -- any other type has what it has: no step leaves it
    let leaves := here matches .adt .. | .param _ | .assoc .. | .static _ | .var _
    if !leaves || (← hasMethod n here name) then
      return ← methodOn n recv (← goTo n way i) name exp
    let mut j := i + 1
    repeat
      if j == way.types.size then way ← further way
      if j ≥ way.types.size then break
      if let some choice := ← writtenMethod n here way.types[j]! name then
        let receiver ← goTo n way i
        return ← selectedCall n recv receiver way.types[j]! choice exp
      j := j + 1
    i := i + 1
  for k in [:way.types.size] do
    if ← hasMethod n way.types[k]! name (holds := false) then
      return ← methodOn n recv (← goTo n way k) name exp
  if ← noEnd n recv way then
    unknownArgs n
    return .error
  methodOn n recv (← goTo n way (way.types.size - 1)) name exp

/-- One search in the receiver table of `logic.method.lookup`. Filter before
inherent precedence. An ambiguous search, like a successful one, commits
the call to this type. -/
partial def logicMethod (n recv : Nat) (owner : Ty) (name : String)
    (form : Option Bool) (exp : Option Ty) (wrongForm : Bool := false) : B (Option Ty) := do
  let cx ← read
  let w := cx.w
  let snapshot := fun i => w.fns[i]!.writtenReceiver.any (fun t => t matches .snap _ | .bool)
  let eligible := fun i =>
    let sig := w.fns[i]!
    sig.logic && sig.receiver.isSome && form.all (· == snapshot i) &&
      visibleFrom w sig.vis sig.visFile cx.fi
  let mut choices : Array MethodChoice := #[]
  if owner matches .param _ | .assoc .. | .opaqueTy .. then
    for (i,b) in ← boundMembers owner name do
      if eligible i then choices := choices.push {member := i, bound := some b}
  if choices.isEmpty then
    let (own,legacy) := ownMethods w owner name
    let cs ← concreteMembers n owner name own legacy false eligible
    if let some i := oneTraitMember w cs then
      choices := #[{member := i}]
    else
      choices := cs.map fun (i,j) => {member := i, instance_ := j}
  if choices.isEmpty then return none
  if wrongForm || choices.size > 1 then
    unknownArgs n
    report (if wrongForm then "P0203" else "P0219") (((← file).child n "Ident").getD n)
    return some .error
  let some choice := choices[0]? | return none
  let actual ← if snapshot choice.member then snapTy owner else pure owner
  return some (← selectedCall n recv actual owner choice exp)

/-- Try the receiver's declarations first. Explicit captures constrain
the search, whereas a plain or final place can supply either form. -/
partial def logicalDot (n recv : Nat) (rt : Ty) (name : String)
    (exp : Option Ty) : B (Option Ty) := do
  if let .snap t := rt then
    return ← logicMethod n recv t name (some true) exp
  let f ← file
  let source := f.kind (throughParens f recv)
  -- For bool and logical types both captures supply the same value.
  let explicit := source == "ModelExpr" && (← snapTy rt) != rt
  if let some ty ← logicMethod n recv rt name (if explicit then some false else none) exp then
    return some ty
  -- Keep built-in sequence and float operations on their original types.
  match rt with
  | .array .. | .slice _ | .str => if ["len", "update", "splice"].contains name then return none
  | .float _ => if name == "to_bits" then return none
  | _ => pure ()
  let w := (← read).w
  let some model := w.lang.get? "model" | return none
  let some m := modelMember w model | return none
  let projected ← resolvedType (.assoc model m [rt])
  if projected != rt then
    if let some ty ← logicMethod n recv projected name (some false) exp then return ty
  if explicit then
    return ← logicMethod n recv rt name (some true) exp (wrongForm := true)
  return none

/-- The call `n` of a method on the receiver or its dereference. -/
partial def methodOn (n recv : Nat) (rt : Ty) (name : String) (exp : Option Ty) : B Ty := do
  let f ← file
  let w := (← read).w
  if (← get).logic then
    if let some ty ← logicalDot n recv rt name exp then return ty
  let hasLength := match ← shallow rt with
    | .array .. | .slice _ | .str => true
    | _ => false
  if (← get).logic && (name == "update" || name == "splice") then
    let element := match ← shallow rt with
      | .slice e | .array e _ => some e
      | _ => none
    if let some elem := element then
      checkBuiltinArgs n
      if name == "update" then args n #[(.val, .nat), (.val, elem)]
      else args n #[(.val, .nat), (.val, .nat), (.val, .slice elem)]
      expect n rt exp
      return rt
  if hasLength && name == "len" && ((f.child n "Args").map (fun a => (f.nodes a).isEmpty)).getD false then
    checkBuiltinArgs n
    let result := Ty.int "usize"
    expect n result exp
    return result
  if let .snap (.int width) := ← shallow rt then
    if name == (if signed width then "as_int" else "as_nat") then
      checkBuiltinArgs n
      args n #[]
      let result := if signed width then Ty.logicInt else Ty.nat
      expect n result exp
      return result
  if name == "to_bits" then
    -- Snapshot projection preserves all IEEE bits and the word bound.
    if let .snap (.float w) := ← shallow rt then
      if w == 32 || w == 64 then
        checkBuiltinArgs n
        args n #[]
        let r := Ty.snap (.int (if w == 32 then "u32" else "u64"))
        expect n r exp
        return r
    if let .float w := ← shallow rt then
      checkBuiltinArgs n
      args n #[]
      let r := Ty.int (if w == 32 then "u32" else "u64")
      expect n r exp
      return r
  let abstract := match ← shallow rt with
    | .param _ | .assoc .. | .opaqueTy .. => true
    | _ => false
  if abstract then
    let candidates ← boundMembers rt name
    let tok := (f.child n "Ident").getD n
    -- Bound methods take precedence over extension methods.
    if candidates.isEmpty then
      let extra := (← concreteMembers n rt name #[] #[]).filter fun (_, j) =>
        j.any fun j => w.instances[j]!.application.receiver matches .param _
      if let #[choice] := extra then return ← concreteCall n recv rt choice exp
      unknownArgs n
      report (if extra.isEmpty then "P0203" else "P0219") tok
      return .error
    if candidates.size != 1 then
      unknownArgs n
      report "P0219" tok
      return .error
    let (i,bound) := candidates[0]!
    return ← selectedCall n recv rt rt {member := i, bound := some bound} exp
  let sequence := match ← shallow rt with
    | .array .. => some true
    | .slice _ => some false
    | _ => none
  -- A sequence can implement a trait just as a tuple can. Filter on
  -- the whole receiver, including its element type and array length.
  if let some array := sequence then
    let own := w.sequenceMethods.getD (array, name) #[]
    let candidates ← concreteMembers n (← zonk rt) name own #[]
    if let some i := oneTraitMember w candidates then
      return ← concreteCall n recv rt (i, none) exp
    if candidates.size > 1 then
      report "P0219" ((f.child n "Ident").getD n)
      unknownArgs n
      return .error
    if let some choice := candidates[0]? then
      return ← concreteCall n recv rt choice exp
  let primitive := match ← shallow rt with
    | .int _ | .bool | .char | .str | .float _ | .tuple _ | .ptr _ | .static _ => true
    | _ => false
  if primitive then
    let actual ← zonk rt
    let (own,legacy) := match actual with
      | .ptr _ | .static _ => ownMethods w actual name
      | .int integer => (((w.intMethods[integer]?).getD #[]), ((w.intIfaceMethods[integer]?).getD #[]))
      | _ => (#[],#[])
    let candidates ← concreteMembers n actual name own legacy
    if let some i := oneTraitMember w candidates then
      return ← concreteCall n recv rt (i, none) exp
    if candidates.size > 1 then
      report "P0219" ((f.child n "Ident").getD n)
      unknownArgs n
      return .error
    match candidates[0]? with
    | some choice => return ← concreteCall n recv rt choice exp
    | none =>
      if ["truncate", "try_from", "narrow"].contains name then
        unsupported "integer conversion method declarations await the conversion/generic work"
        unknownArgs n
        return .unknown
      if ["lend", "lend_mut", "acquire", "release"].contains name then
        unsupported "universal place-method signatures are not represented"
        unknownArgs n
        return .unknown
      unknownArgs n
      report "P0203" ((f.child n "Ident").getD n)
      return .error
  match ← adtOf rt with
  | some (a, _) =>
    let actual ← zonk rt
    let candidates ← concreteMembers n actual name
      ((w.methods[a.key]?).getD #[]) ((w.ifaceMethods[a.key]?).getD #[])
    if let some i := oneTraitMember w candidates then
      return ← concreteCall n recv rt (i, none) exp
    if candidates.size > 1 then
      report "P0219" ((f.child n "Ident").getD n)
      unknownArgs n
      return .error
    match candidates[0]? with
    | some choice => concreteCall n recv rt choice exp
    | none =>
      unknownArgs n
      if ["lend", "lend_mut", "acquire", "release"].contains name then
        unsupported "universal place-method signatures are not represented"
        return .unknown
      if unknownTraitMaySupply w actual then return .unknown
      if ((w.ifaceReceivers[a.key]?).getD #[]).any (fun (h,members) =>
          receiverMayMatch w h actual && members.all (·.contains name)) then
        unsupported "applicable trait default/member dispatch is not compared yet"
        return .unknown
      -- a method the type does not have (`P0203`)
      if let some tok := (f.children n).find? (fun c => f.kind c == "Ident") then report "P0203" tok
      return .error
  | none =>
    if ["lend", "lend_mut", "acquire", "release"].contains name then
      unsupported "universal place-method signatures are not represented"
    else if (← shallow rt) matches .snap _ | .array .. | .slice _ | .str then
      unknownArgs n
      report "P0203" ((f.child n "Ident").getD n)
      return .error
    -- a receiver whose type is not found yet: what it is will not be known
    if let .var _ := ← shallow rt then let _ ← unify rt .unknown
    unknownArgs n
    -- Propagate a failed receiver to a still open result argument.
    if (← shallow rt) == .error then
      expect n .error exp
      return .error
    return .unknown

/-- The field operand is evaluated as code. Inside the quote both
receivers project the same abstract type for a given binding. -/
partial def projectField (hole : Nat) (receiver : Ty) : B Ty := do
  let ctx ← read
  let f ← file
  let invalid : B Ty := do
    report "P0271" hole
    return .error
  let some operand := f.child hole "PathExpr" | return ← invalid
  let t ← zonk (← expr operand none)
  let some evidence := fieldEvidence ctx.w t | return ← invalid
  unless ← unify receiver evidence.subject do return ← invalid
  return ← openWitness hole operand t

partial def fieldOf (n : Nat) : B Ty := do
  let f ← file
  let recv := (f.nodes n)[0]!
  let rt ← expr recv none
  let rt ← resolvedType rt
  if let some hole := (f.nodes n)[1]? then
    if f.kind hole == "Splice" then return ← projectField hole rt
  let some tok := (f.children n).find? (fun c => f.kind c == "Ident" || f.kind c == "Int") | return .error
  let name := f.text tok
  let ctx ← read
  if name == "ty" && computesCode ctx.w ctx.sig then
    if let .adt key _ := rt then
      if ctx.w.lang["macros.struct"]? == some key || ctx.w.lang["macros.field"]? == some key then
        let some ty := ctx.w.lang["macros.type"]? | return .error
        return .adt ty []
  if name == "fields" && computesCode ctx.w ctx.sig then
    if let .adt key [_] := rt then
      if ctx.w.lang["macros.struct"]? == some key then
        let some array := ctx.w.lang["macros.const_array"]? | return .error
        let some field := ctx.w.lang["macros.field"]? | return .error
        return .adt array [.adt field []]
  if name == "source" && computesCode ctx.w ctx.sig && (expressionIndex ctx.w rt).isSome then
    return .str
  let rt ← zonk rt
  -- the first type that has the field, from that of `x` on. Where none has
  -- one that is visible here, the first with one that is not is the one
  -- meant (`ops.deref.auto`)
  if !(← get).logic && !(← hasField rt name) then
    let (way, found) ← wayTo { types := #[rt] } (hasField · name)
    let w := (← read).w
    let last := way.types.size - 1
    let named := way.types.findIdx? (namesField w · name)
    if found && namesField w way.types[last]! name then
      return ← fieldAt (← goTo n way last) name tok
    if let some hidden := named then
      return ← fieldAt (← goTo n way hidden) name tok
    if !found then
      if ← noEnd n recv way then return .error
    return ← fieldAt (← goTo n way last) name tok
  fieldAt rt name tok

/-- The field `name`, written at `tok`, of a type. -/
partial def fieldAt (rt : Ty) (name : String) (tok : Nat) : B Ty := do
  -- a field of a structural model is the field's model
  let view ← modelView rt
  let rt ← match view with
    | some (k, ts, _) => pure (Ty.adt k ts)
    | none => shallow rt
  match rt with
  | .tuple ts =>
    match name.toNat? >>= (ts[·]?) with
    | some t => return t
    | none =>
      report "P0203" tok
      return .error
  | .adt k as =>
    match (← read).w.adts[k]? with
    | some a =>
      match a.fields.find? (·.name == name) with
      | some fl =>
        checkVisibility fl.vis a.file tok
        let t := fl.ty.subst as.toArray
        if let some (_, _, v) := view then return ← partModel (some v) t
        return t
      | none =>
        report "P0203" tok
        return .error
    | none => return .unknown
  | .unknown | .error | .var _ => return .unknown
  -- the fields of a standard type declared by rule are not this stage's
  | .ptr _ => return .unknown
  | _ =>
    report "P0203" tok
    return .error

partial def structLit (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let w := (← read).w
  let some path := f.child n "PathExpr" | return .error
  let some last := (pathToks f path).back? | return .error
  let key ← match ← nameOf last with
    | .item key => pure (some key)
    | .selfType => match (← read).sig.owner with
      | some (.adt k _) => pure (some k)
      | _ => pure none
    | _ => pure none
  let fields (fty : String → Option Ty) : B Unit := do
    for fi in f.nodes n do
      if f.kind fi != "FieldInit" then continue
      let some tok := f.child fi "Ident" | continue
      match (f.nodes fi)[0]? with
      | some e => let _ ← expr e (fty (f.text tok))
      | none => pure ()
  let notStruct : B Ty := do
    fields (fun _ => some .unknown)
    let t ← match ← nameOf last with
      | .unresolved => pure Ty.error
      | .item _ => pure Ty.error
      | _ => pure Ty.unknown
    expect n t exp
    return t
  let some key := key | notStruct
  if w.lang["macros.name"]? == some key || w.lang["macros.error"]? == some key ||
      w.lang["macros.type"]? == some key || w.lang["macros.var"]? == some key ||
      w.lang["macros.trait"]? == some key ||
      (w.lang["macros.stmts"]? == some key && (w.adts[key]?).map (·.file) != some (← read).fi) then
    report "P0271" last
    return .error
  let some a := w.adts[key]? | notStruct
  if a.kind != "StructItem" then
    -- an enum or union is built by a variant (`P0209`)
    report "P0209" last
    fields (fun _ => some .unknown)
    return .error
  if a.foreignObject then
    -- only foreign code makes one (`foreign.object.foreign`)
    report "P0333" n
    fields (fun _ => some .unknown)
    return .error
  let mexp ← modelExpected exp
  let (vs, model) ← builtArguments path key a.generics mexp
  let mut seen : Std.HashMap String Unit := {}
  for fi in f.nodes n do
    if f.kind fi != "FieldInit" then continue
    let some tok := f.child fi "Ident" | continue
    let name := f.text tok
    if seen.contains name then report "P0205" tok
    seen := seen.insert name ()
    if !(a.fields.any (·.name == name)) then report "P0205" tok
    if let some fl := a.fields.find? (·.name == f.text tok) then checkVisibility fl.vis a.file tok
    let fty := ((a.fields.find? (·.name == f.text tok)).map (·.ty.subst vs)).getD .unknown
    let fty ← if fty != .unknown then partModel model fty else pure fty
    match (f.nodes fi)[0]? with
    | some e => let _ ← expr e (some fty)
    | none =>
      -- `Point { x }`: the local of the name
      match ← nameOf tok with
      | .loc d _ =>
        if let some l := (← get).locals[d]? then
          if !(← unify l.ty fty) then report "P0200" tok
      | _ => pure ()
  -- Erasure never supplies a field: logical witnesses, proofs and
  -- permissions have exactly the same explicit-presence requirement (T6).
  if a.fields.any (fun fl => !seen.contains fl.name) then report "P0205" n
  let t := match model, mexp with
    | some _, some e => e
    | _, _ => Ty.adt key vs.toList
  expect n t exp
  return t

partial def checkTypeMatch (site : Nat) (ty : Ty) : B Unit := do
  let ctx ← read
  if let .adt key [] ← resolvedType ty then
    if ctx.w.lang["macros.type"]? == some key && computesCode ctx.w ctx.sig then
      report "P0271" site

/-- What a `match` or a `let` link takes apart: `&e` and `&mut e` hold `e`
in that mode, a place through a local held by `&` or `&mut` is held in that
mode, anything else is held by value. -/
partial def scrutineeOf (scrut : Option Nat) : B (Ty × Mode) := do
  let f ← file
  let some s := scrut | return (.unknown, .val)
  if f.kind s == "RefExpr" then
    let mode := if f.has s "Mut" then Mode.mut else .shr
    if mode == .mut then changesPlace (f.nodes s)[0]!
    let some i := (f.nodes s)[0]? | return (.unknown, mode)
    let t ← expr i none
    if mode == .mut then changeable i s
    checkTypeMatch s t
    return (t, mode)
  -- a place reached through a local held by `&` or `&mut` is matched in
  -- that mode (`ops.pat.modes`)
  let t ← expr s none
  checkTypeMatch s t
  return (t, ← heldMode (some s) .val)

/-- How a scrutinee's value is held: through a local held by `&` or `&mut`,
in that mode (`ops.pat.modes`, `ops.pat.linear`). -/
partial def heldMode (scrut : Option Nat) (mode : Mode) : B Mode := do
  let some s := scrut | return mode
  if mode != .val || !(← isPlaceExpr s) then return mode
  -- the place that a step yields is no part of the local's
  if !(← stepsTo s).isEmpty then return .val
  match ← placeRoot s with
  | some (some d) => return (((← get).locals[d]?).map (·.mode)).getD .val
  | _ => return .val

/-- `let p = e` and a `let` link: `p` consumes `e` when `e` is a value, or a
place it moves a part out of. -/
partial def requireConsumedKept (value : Option Nat) (mode : Mode) (p : Nat) (t : Ty) : B Unit := do
  let some e := value | return
  if (← heldMode (some e) mode) != .val then return
  requireKept p t (!(← isPlaceExpr e))

/-- A condition that is one `let` link can fail (`ops.pat.refutable`);
`if h: c` names a proof of `c` (`ops.match.named`; the grammar keeps `let`
links out of a named condition). -/
partial def conditionLinks (n : Nat) (cond : Nat) : B Unit := do
  let f ← file
  if f.kind cond == "LetExpr" then
    if let some p := (f.nodes cond).find? (fun c => isPatternKind (f.kind c)) then
      if let some (_, t) := (← get).linkTypes.reverse.find? (·.1 == cond) then
        requireRefutable p t
  let some h := f.child n "Ident" | return
  modify fun s => { s with locals := s.locals.insert h { ty := .proof, mode := .val, mutable := false } }
  let mut links := [cond]
  while true do
    match links with
    | [] => break
    | c :: rest =>
      links := rest
      if f.kind c == "LetExpr" then
        if let some e := (f.nodes c).find? (fun x => !isPatternKind (f.kind x)) then namedLetValue h e
      else if f.kind c == "BinExpr" then
        links := (f.nodes c).toList.reverse ++ links

/-- A named `let` proves its value has the pattern's shape, so the value
must be a place (`ops.match.named.let`). -/
partial def namedLetValue (h e : Nat) : B Unit := do
  let f ← file
  let inner := if f.kind e == "RefExpr" then ((f.nodes e)[0]?).getD e else e
  if !(← isPlaceExpr inner) then report "P0244" h

/-- A pattern of logical code (`logic.matches`): logical values are not
borrowed and have no slices. -/
partial def logicalPattern (p : Nat) : B Unit := do
  let f ← file
  let k := f.kind p
  let string := k == "LitPat" && (f.children p).any (f.kind · == "Str")
  if ["SlicePat", "RefPat", "WitnessPat"].contains k || (k == "IdentPat" && f.has p "Mut") || string then
    report "P0246" p
    return
  for c in f.nodes p do
    if f.kind c == "FieldPat" then
      for g in f.nodes c do
        if isPatternKind (f.kind g) then logicalPattern g
    else if isPatternKind (f.kind c) then logicalPattern c

/-- `matches!(e, p)` and `matches!(e, p if g)` (`logic.matches`,
`ops.matches`): a proposition in logical code, a `bool` at run time. A
run-time place is matched where it is, its bindings shared borrows; `p`
must be able to fail. -/
partial def matchesForm (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let parts := f.nodes n
  let logic := (← get).logic
  let t ← match parts[0]? with
    | some e => expr e none
    | none => pure .unknown
  checkTypeMatch n t
  if let some p := parts[1]?.filter (fun p => isPatternKind (f.kind p)) then
    if logic then logicalPattern p
    let place ← match parts[0]? with
      | some e => if logic then pure false else isPlaceExpr e
      | none => pure false
    pattern p t (if place then .shr else .val)
    requireRefutable p t
  let result := if logic then Ty.prop else .bool
  if let some g := parts[2]? then
    let _ ← expr g (some result)
  expect n result exp
  return result

partial def matchExpr (n : Nat) (exp : Option Ty) (res : Bool) : B Ty := do
  let f ← file
  let parts := f.nodes n
  let scrut := parts[0]!
  let (st, mode) ← scrutineeOf (some scrut)
  let inner := if f.kind scrut == "RefExpr" then ((f.nodes scrut)[0]?).getD scrut else scrut
  let place ← isPlaceExpr inner
  let scrutRoot ← match ← placeRoot inner with
    | some (some d) => if place then pure (some d) else pure none
    | _ => pure none
  let held ← heldMode (some scrut) mode
  let mut result : Option Ty := exp
  let mut found : Option Ty := none
  for arm in parts.extract 1 parts.size do
    if f.kind arm != "MatchArm" then continue
    let ap := f.nodes arm
    let pat := ap[0]?.filter (fun p => isPatternKind (f.kind p))
    if let some p := pat then
      let outer := (← get).armScope
      let matched := (← get).matched
      modify fun st => { st with armScope := some arm, matched := some scrut }
      pattern p st mode
      modify fun st => { st with armScope := outer, matched }
    -- `h: p =>` (`ops.match.named`)
    let rest := ap.extract 1 ap.size
    if let some h := f.child arm "Ident" then
      namedArm h pat (if rest.size == 2 then rest[0]? else none) st place
    -- a guard, then the body
    if rest.size == 2 then
      let outer := (← get).guarded
      let path ← placePath inner
      let mut guarded := (scrutRoot.map (·, path)).toArray
      if let some p := pat then guarded := guarded ++ (binderToks f p).map (·, [])
      modify fun s => { s with guarded }
      let _ ← expr rest[0]! (some .bool)
      modify fun s => { s with guarded := outer }
    if let some body := rest.back? then
      let t ← exprR body result res
      if let some p := pat then
        if ← takesProof p then proofGivesValue body t
      endOpened arm t body
      if (← shallow t) != .never && found.isNone then
        found := some t
        if result.isNone then result := some t
  if ← checkArms n st (parts.extract 1 parts.size) then
    let some key := (← read).w.lang["macros.expr"]? | return .error
    let empty := Ty.adt key [unit]
    expect n empty result
    found := some empty
  -- Ownership checks outstanding obligations in the other arms at exit.
  if held == .val then
    let pats := (parts.extract 1 parts.size).filterMap fun arm =>
      if f.kind arm == "MatchArm" then (f.nodes arm)[0]?.filter (fun p => isPatternKind (f.kind p)) else none
    for p in pats do
      requireKept p st (!place)
  return found.getD .never

/-- A pattern against the type of what it matches, binding its names with
the mode the value is held by. -/
partial def pattern (n : Nat) (t : Ty) (mode : Mode) : B Unit := do
  let f ← file
  let w := (← read).w
  if ["WitnessPat", "BindPat", "TupleStructPat", "PathPat"].contains (f.kind n) then
    if ← proofPattern n t then return
  match f.kind n with
  | "MacroPat" =>
    if (placedPat w w.files[(← read).fi]! n).isNone then report "P0272" n
    else expect n .bool (some t)
  | "IdentPat" =>
    if let some site := f.child n "Splice" then
      if mode != .val || !computesCode w (← read).sig then
        report "P0271" site
        return
      let _ ← expr site (some t)
      return
    let some tok := f.child n "Ident" | return
    let declare : B Unit := do
      let l : Local := { ty := t, mode, mutable := f.has n "Mut" || mode == .mut }
      modify fun s => { s with locals := s.locals.insert tok l }
      for sub in f.nodes n do pattern sub t mode
    match ← nameOf tok with
    | .item key =>
      -- a constant matched against
      if let some ct := w.values[key]? then
        if !(← unify ct t) then report "P0200" n
    | .variant key _ =>
      if let some a := w.adts[key]? then
        -- a variant of a structural model is matched at that model
        let (vs, model) ← adtArguments key a.generics (some t)
        if model.isNone && !(← unify (.adt key vs.toList) t) then report "P0200" n
    -- a later alternative's name for the first's local (`ops.pat.or`):
    -- the same type in each
    | .loc d _ =>
      if d == tok then declare
      else if let some first := (← get).locals[d]? then
        if !(← unify first.ty t) then report "P0200" tok
    | _ => declare
  | "WildPat" | "RestPat" => pure ()
  | "ParenPat" | "OrPat" => for s in patternsIn f n do pattern s t mode
  | "BindPat" =>
    -- `x @ p` (`ops.pat.bind`); a proof's arm is `proofPattern`'s
    let subs := patternsIn f n
    let some first := subs[0]? | return
    let binds ← match f.child first "Ident" with
      | some tok => do
        match ← nameOf tok with
        | .unresolved | .loc .. => pure true
        | _ => pure false
      | none => pure true
    pattern first t mode
    if binds then
      if let some sub := subs[1]? then pattern sub t mode
  | "RangePat" =>
    -- integers or characters, each end of the scrutinee's type (`ops.pat.range`)
    let ranged := match ← shallow t with
      | .int _ | .char | .nat | .logicInt | .var _ | .unknown | .error => true
      | _ => false
    for e in patternsIn f n do pattern e (if ranged then t else .unknown) mode
    if !ranged then report "P0200" n
  | "SlicePat" =>
    -- the parts of an array or a slice; `rest @ ..` binds those under `..`
    -- (`ops.pat.slice`)
    let subs := patternsIn f n
    let rest := subs.find? (isRestPart f)
    let parts := subs.filter (fun s => !isRestPart f s)
    let (elem, len) ← match ← shallow t with
      | .array e k => pure (e, k.count)
      | .slice e => pure (e, none)
      | .unknown | .error | .var _ =>
        for s in parts do pattern s .unknown mode
        return
      | _ =>
        report "P0200" n
        return
    if let some k := len then
      if (rest.isNone && parts.size != k) || parts.size > k then report "P0201" n
    for s in parts do pattern s elem mode
    if let some r := rest then
      if f.kind r == "BindPat" then
        if let some namePat := (f.nodes r).find? (fun c => f.kind c == "IdentPat") then
          if let some tok := f.child namePat "Ident" then
            let rt := match len, mode with
              | some k, .val => Ty.array elem (.number (k - parts.size))
              | _, _ => Ty.slice elem
            let l : Local := { ty := rt, mode, mutable := f.has namePat "Mut" || mode == .mut }
            modify fun s => { s with locals := s.locals.insert tok l }
  | "LitPat" =>
    let negative := f.has n "Minus"
    let lt ← literal n (some t) negative
    if negative then
      modify fun s => { s with negations := s.negations.push (n, lt) }
  | "TuplePat" =>
    let subs := f.nodes n
    match ← shallow t with
    | .tuple ts =>
      if ts.length != subs.size then report "P0200" n
      for (p, u) in subs.toList.zip ts do pattern p u mode
    | .var _ =>
      let parts ← subs.mapM (fun _ => fresh)
      let _ ← unify t (.tuple parts.toList)
      for (p, u) in subs.toList.zip parts.toList do pattern p u mode
    | _ => for p in subs do pattern p .unknown mode
  | "TupleStructPat" | "PathPat" | "StructPat" => patternOf n t mode
  | k => unsupported k

/-- A trait value taken apart (`gen.any.destructure`): each hidden type a
new generic parameter, in scope to the end of the block or arm, with what
its bound gives it; the payload is the body with the new types in place. -/
partial def anyPattern (p : Nat) (t : Ty) (mode : Mode) (alias : Option String) : B Unit := do
  let f ← file
  let w := (← read).w
  let subs := (f.nodes p).filter (fun c => isPatternKind (f.kind c))
  let mut any ← resolvedType t
  if !(match any with | .any .. => true | _ => false) then
    -- an alias with no parameters names its type
    let named : Option Ty := alias.bind fun key => do
      let (fi, node) ← w.locate key
      let af := w.files[fi]!.src
      guard (af.child node "Generics").isNone
      let body ← (af.nodes node).find? (fun c => isType (af.kind c))
      return readTy w {file := fi, generics := #[], selfTy := none} body
    match named with
    | some named@(.any ..) =>
      expect p named (some t)
      any := named
    | _ =>
      match any with
      | .unknown | .error => pure ()
      | _ => report "P0200" p
      for s in subs do pattern s .unknown mode
      return
  let .any binders body := any | return
  let names : Option (Array Nat) := (f.child p "AnyNames").map fun a =>
    (f.children a).filter (fun c => f.kind c == "Ident" || f.kind c == "Underscore")
  if let some ns := names then
    if ns.size != binders.length then report "P0201" ((f.child p "AnyNames").getD p)
  let scopeNode := ((← get).armScope <|> (← get).lexicalBlock).getD p
  let opened ← openBinders p scopeNode any binders names
  let payload := body.instantiate opened
  match subs.toList with
  | [s] => pattern s payload mode
  | _ =>
    report "P0201" p
    for s in subs do pattern s .unknown mode

partial def patternOf (n : Nat) (t : Ty) (mode : Mode) : B Unit := do
  let f ← file
  let w := (← read).w
  match f.kind n with
  | "TupleStructPat" | "PathPat" =>
    let toks := ((f.children n).toList.takeWhile (fun c => f.isToken c)).filter
      (fun c => f.kind c == "Ident")
    -- the parts; `::<..>` names nothing here (`syntax.any.pattern`)
    let subs := (f.nodes n).filter (fun c => isPatternKind (f.kind c))
    let anyAt : Option (Option String) ← match toks.getLast? with
      | some last => do
        match ← nameOf last with
        | .builtin "any" "Any" => pure (some none)
        | .item key => pure (if traitValueAlias w key 33 then some (some key) else none)
        | _ => pure none
      | none => pure none
    if let some alias := anyAt then return ← anyPattern n t mode alias
    match toks.getLast? with
    | some last =>
      -- The parts before `..` match the first values, those after it the
      -- last ones; a part beyond the values binds nothing.
      let named := (subs.filter (fun p => f.kind p != "RestPat")).size
      let rest := subs.any (fun p => f.kind p == "RestPat")
      let before := (subs.toList.takeWhile (fun p => f.kind p != "RestPat")).length
      let positional (payload : List Ty) (vs : Array Ty) (model : Option View) : B Unit := do
        for (p, i) in subs.zipIdx do
          if f.kind p == "RestPat" then continue
          let slot := if i < before then some i
            else if payload.length + i >= subs.size then some (payload.length + i - subs.size) else none
          if let some u := slot.bind (payload[·]?) then
            -- a part of a structural model is the part's model
            let u := u.subst vs
            let u ← if u != .unknown then partModel model u else pure u
            pattern p u mode
      let wrong (len : Nat) : Bool := named != len && (!rest || named > len)
      match ← nameOf last with
      | .variant key v =>
        match w.adts[key]? with
        | some a =>
          let (vs, model) ← adtArguments key a.generics (some t)
          if model.isNone && !(← unify (.adt key vs.toList) t) then report "P0200" n
          let payload := (a.variants[v]?.map (·.2)).getD []
          if f.kind n == "TupleStructPat" &&
              ((payload.isEmpty && !subs.isEmpty) || wrong payload.length) then report "P0201" n
          if f.kind n == "PathPat" && !payload.isEmpty then report "P0201" n
          positional payload vs model
        | none => for p in subs do pattern p .unknown mode
      | .item key =>
        match (w.adts[key]?).filter (·.tuple) with
        | some a =>
          -- `Name(p, ..)`: a tuple struct taken apart by position
          let (vs, model) ← adtArguments key a.generics (some t)
          if model.isNone && !(← unify (.adt key vs.toList) t) then report "P0200" n
          for fl in a.fields do checkVisibility fl.vis a.file last
          if wrong a.fields.size then report "P0205" n
          positional (a.fields.toList.map fun fl => if fl.logical then Ty.unknown else fl.ty) vs model
        -- another item matched by position: a constant's value, or no
        -- value, already reported; its parts bind nothing
        | none =>
          if let some ct := w.values[key]? then expect n ct (some t)
      | _ => for p in subs do pattern p .unknown mode
    | none => for p in subs do pattern p .unknown mode
  | "StructPat" =>
    let toks := ((f.children n).toList.takeWhile (fun c => f.isToken c)).filter
      (fun c => f.kind c == "Ident")
    let knownFields ← match toks.getLast? with
      | some last => match ← nameOf last with
        | .item key => match w.adts[key]? with
          | some a =>
            if a.foreignObject then report "P0333" n; return
            let (vs, model) ← adtArguments key a.generics (some t)
            if model.isNone && !(← unify (.adt key vs.toList) t) then report "P0200" n
            for fp in f.nodes n do
              if let some tok := f.child fp "Ident" then
                if let some fl := a.fields.find? (·.name == f.text tok) then checkVisibility fl.vis a.file tok
            let fields ← a.fields.mapM fun fl => do
              let u := fl.ty.subst vs
              return (fl.name, ← partModel model u)
            pure (some fields)
          | none => pure none
        -- a variant's payload is positional (`types.enum`)
        | .variant .. => do report "P0205" n; pure none
        | _ => pure none
      | none => pure none
    let fields := knownFields.getD #[]
    let mut seen : Std.HashMap String Unit := {}
    for fp in f.nodes n do
      if f.kind fp != "FieldPat" then continue
      let some tok := f.child fp "Ident" | continue
      let name := f.text tok
      if knownFields.isSome then
        if seen.contains name then report "P0205" tok
        if !(fields.any (·.1 == name)) then report "P0205" tok
      seen := seen.insert name ()
      let ft := ((fields.find? (·.1 == f.text tok)).map (·.2)).getD .unknown
      match (f.nodes fp)[0]? with
      | some p => pattern p ft mode
      | none =>
        let l : Local := { ty := ft, mode, mutable := mode == .mut }
        modify fun s => { s with locals := s.locals.insert tok l }
    if knownFields.isSome && !f.has n "RestPat" && fields.any (fun fl => !seen.contains fl.1) then
      report "P0205" n
  | k => unsupported k

end

/-! ## Each function -/

/-- Whether a body is written `{ .. }`, to come (`mod.std.pending`). -/
def toCome (f : SFile) (b : Nat) : Bool :=
  match (f.nodes b).toList with
  | [s] =>
    let e := if f.kind s == "ExprStmt" then (f.nodes s)[0]? else some s
    match e with
    | some e => f.kind e == "RangeExpr" && (f.nodes e).isEmpty
    | none => false
  | _ => false

/-- Whether a signature contains an ADT indexed by logical values. -/
def signatureHasLogicalIndices (w : World) (s : FnSig) : Bool :=
  hasLogicalIndices w s.ret || s.params.any (fun p => hasLogicalIndices w p.ty)

/-- A logical declaration with a permission contract has a statement body. -/
private def hasPermissionContract (w : World) (s : FnSig) : Bool := Id.run do
  let isAlive : Ty → Bool := fun t => match t with
    | .adt "Alive" [_] => true
    | _ => false
  if isAlive s.ret || s.params.any (fun p => isAlive p.ty) then return true
  let tf := w.files[s.file]!
  let f := tf.src
  for kind in ["Needs", "Gives"] do
    let some clause := f.child s.node kind | continue
    for item in f.nodes clause do
      if f.kind item != "ContractItem" then continue
      let path := (f.child item "PathType").orElse fun _ => do
        f.child (← f.child item "RefType") "PathType"
      let some path := path | continue
      let some last := (segments f path).1.back? | continue
      if let some (.item key) := tf.names[last]? then
        if w.kinds[key]? == some "PermItem" then return true
  return false

/-- The measure of `#[decreases(e)]` (`logic.fn.total`). -/
def decreasesMeasure (f : SFile) (n : Nat) : Option Nat :=
  ((f.nodes n).filter (f.kind · == "Attr")).findSome? fun a =>
    (f.nodes a).find? fun c => f.kind c != "Decidable" && f.kind c != "ReprAlign"

/-- `open` where proof search could see no body (`logic.fn.open`): on a
declaration without a body that is not a trait's member, and on a fn with
a measure. A recursive call in the body is found
when the body is checked (`openRecursion`). -/
def openMarkErrors (w : World) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for s in w.fns do
    if !s.isOpen then continue
    let f := w.files[s.file]!.src
    let some mark := f.child s.node "OpenMark" | continue
    if (!(f.has s.node "Block") && s.traitOwner.isNone) ||
        (decreasesMeasure f s.node).isSome then
      out := out.push (s.file, mark)
  return out

private def hasTypedDeedPort (s : FnSig) : Bool :=
  let isToken : Ty → Bool := fun t => match t with
    | .adt "Share" [_] => true
    | _ => false
  s.params.any (fun p => isToken p.ty) || match s.ret with
    | .tuple parts => parts.any isToken
    | ty => isToken ty

/-- A type's outermost constructor, as `logic.unfold.context` compares
them: none for a parameter or a projection. `ModelOf<S<..>>` for a runtime
struct or enum with its structural model is that model's own constructor
(`types.logical.model`, RFC 0044 T6); a replaced model is a projection. -/
def unfoldHead (w : World) : Ty → Option String
  | .adt k _ => some ("adt " ++ k)
  | .tuple ts => some s!"tuple {ts.length}"
  | .array .. => some "array"
  | .slice _ => some "slice"
  | .ptr _ => some "ptr"
  | .static _ => some "static"
  | .snap _ => some "snap"
  | .fnPtr _ _ ext => some s!"fn {ext}"
  | t@(.assoc ..) => match structuralSource w t with
    | some (.adt k _) => some ("model " ++ k)
    | _ => none
  | .param _ | .var _ | .unknown | .error | .never | .arrow .. | .proof => none
  | t => some t.text

/-- Whether file `here` is in the module of file `ancestor` or a module
inside it. -/
def inModuleOf (w : World) (ancestor here : Nat) : Bool :=
  let a := w.files[ancestor]!
  let h := w.files[here]!
  a.pkg == h.pkg && a.src.dirs.isPrefixOf h.src.dirs

/-- Whether this declaration may open the body `unfold!` names at call `c`
(`logic.unfold.lookup`, `.helpers`, `.defaults`, `.generic`): a free logic
function from its module or a descendant; an implementation's member only
from a member of an implementation for the same type constructor, in the
implementation's module or a descendant, and only where the implementation
is known and supplies the member. An `open` fn's body is opened anywhere, a
member's where its implementation is known and supplies it
(`logic.fn.open`). -/
def unfoldAccess (w : World) (s : FnSig) (c : Nat) (callee : FnSig)
    (selected : Option Nat) : B Unit := do
  -- the body of an `open` fn is part of its interface (`logic.fn.open`)
  if callee.isOpen && (callee.owner.isSome || callee.traitOwner.isNone) then return
  let here := (← read).fi
  let impl? : Option (Option String × Nat) ← match callee.traitOwner, callee.owner with
    | none, none =>
      if !inModuleOf w callee.file here then report "P0250" c
      pure none
    | some tr, _ =>
      let args := ((← get).requirements.find? (·.1 == c)).map (·.2.2) |>.getD #[]
      let receiver ← match selected.map (w.instances[·]!), callee.bounds[0]? with
        | some inst, _ => pure (some inst.application.receiver)
        | none, some b => some <$> zonk (b.receiver.subst args)
        | none, none => pure none
      match receiver.bind (unfoldHead w) with
      | none => report "P0250" c; pure none
      | some head =>
        let found := match selected with
          | some j => some w.instances[j]!
          | none => w.instances.find? fun i => i.application.key == tr &&
              unfoldHead w i.application.receiver == some head
        match found with
        | none => pure none
        | some inst =>
          if !supplies w inst callee.name then report "P0250" c; pure none
          else if callee.isOpen then pure none
          else if (w.lang.get? "bytes.into" == some tr && callee.name == "bytes") ||
              (w.lang.get? "bytes.try" == some tr && ["valid", "reads"].contains callee.name) ||
              (w.lang.get? "bytes.zero" == some tr && callee.name == "zero") then
            -- Only the fixed byte definitions have field-based visibility.
            if let .adt key _ := inst.application.receiver then
              if let some a := w.adts[key]? then
                if a.fields.any (fun field => !visibleFrom w field.vis a.file here) then
                  report "P0250" c
            pure none
          else pure (some (some head, inst.file))
    | none, some t => pure (some (unfoldHead w t, callee.file))
  let some (head, file) := impl? | return
  let mine := if s.traitOwner.isNone then s.owner.bind (unfoldHead w) else none
  if !(head.isSome && mine == head) then report "P0250" c
  else if !inModuleOf w file here then report "P0250" c

/-- `open` on a fn whose body calls it (`logic.fn.recursive`,
`logic.fn.open`): a call of its own declaration, or, in an
implementation's member, of its trait's member at the implementation's
type. -/
def openRecursion (w : World) (s : FnSig) : B Unit := do
  if !s.isOpen then return
  let f := w.files[s.file]!.src
  let some mark := f.child s.node "OpenMark" | return
  -- a measure says it is recursive, reported with the declaration
  if (decreasesMeasure f s.node).isSome then return
  for (c, callee) in (← get).calls do
    if callee.file == s.file && callee.node == s.node then
      report "P0283" mark; return
    let (some tr, some owner) := (s.implementedTrait, s.owner) | continue
    if callee.traitOwner != some tr || callee.name != s.name then continue
    let args := ((← get).requirements.find? (·.1 == c)).map (·.2.2) |>.getD #[]
    let receiver ← match callee.bounds[0]? with
      | some b => some <$> zonk (b.receiver.subst args)
      | none => pure none
    let head := receiver.bind (unfoldHead w)
    if head.isSome && head == unfoldHead w owner then
      report "P0283" mark; return

/-- What each implementation a requirement is met by asks beyond its bounds
holds at the arguments it is used at: what its bounds fix,
`impl<I: Tr<N = U>> ..`, and that a `Closed` parameter's is closed. -/
partial def implConditionsHold (goal : TraitApplication) : Nat → B Bool
  | 0 => return true
  | fuel+1 => do
    let w := (← read).w
    let receiver ← resolvedType goal.receiver
    let arguments ← goal.arguments.mapM resolvedType
    let actual := receiver :: arguments.toList
    for j in w.instances do
      if j.application.key != goal.key || j.application.arguments.size != arguments.size then continue
      let pattern := j.application.receiver :: j.application.arguments.toList
      let some sub := (pattern.zip actual).foldlM (fun sub (p, a) => matchTy p a sub)
          (Array.replicate j.generics.size none) | continue
      let mut sub := sub
      let sc : TyScope := {file := j.file, generics := j.generics, selfTy := some j.application.receiver,
                           traitContext := some j.application}
      let bindings := declarationEqualities w sc j.node
      -- a parameter the head doesn't name is what the first binding that
      -- can fix it says (`core.check.impl.founded`)
      for _ in bindings do
        for e in bindings do
          let .param p := e.value | continue
          if sub[p]? == some none &&
              (parameterNames e.projection).all (fun q => (sub[q]?.join).isSome) then
            sub := sub.set! p (some (← resolvedType (e.projection.subst (sub.map (·.getD .unknown)))))
      let args := sub.map (·.getD .unknown)
      for (g, a) in j.generics.zip args do
        if g.closed && !(← openNames a).isEmpty then return false
      for e in bindings do
        let p ← resolvedType (e.projection.subst args)
        let v ← resolvedType (e.value.subst args)
        if !(← unify p v) then return false
      for b in declarationBounds w sc j.node do
        let b := {b with receiver := b.receiver.subst args, arguments := b.arguments.map (·.subst args)}
        if !(← implConditionsHold b fuel) then return false
      return true
    return true

/-- A type a destructure introduced, hidden again (`gen.any.construct`,
`gen.any.keys`): only under the traits of the bound it was destructured
with and their supertraits, and the open names the trait value type it
came from mentions stay visible. -/
def rehidden (w : World) (n : Nat) (visible : Array (Ty × Bool)) (h from_ : Ty) (b : Nat) : B Unit := do
  let .any fromBinders _ := from_ | return
  let allowed := match fromBinders[b]? with
    | some (.hidden entries _) => entries.foldl (fun acc e => match e with
      | Ty.trait k _ => supertraits w k acc
      | _ => acc) #[]
    | _ => #[]
  if let .hidden entries _ := h then
    if entries.any (fun e => match e with | .trait k _ => !allowed.contains k | _ => false) then
      report "P0225" n
      return
  if (← openNames from_).any (fun k => !visible.contains k) then report "P0225" n

/-- What a witness may hide (`gen.any.closed`, `gen.any.keys`): a type
witness mentions no open type parameter, and every open logical name it
mentions is mentioned by the trait value type; a logical witness is
closed. Whether any was reported. -/
def closedWitnesses (n : Nat) (any : Ty) (binders : List Ty) (ws : Array Ty) : B Bool := do
  let before := (← get).errors.size
  let visible ← openNames any
  let world := (← read).w
  for (h, w) in binders.zip ws.toList do
    -- a type a destructure introduced, hidden again
    if let .param i := w then
      if let some (_, from_, b, _, _) := (← get).openedAt.find? (·.1 == i) then
        rehidden world n visible h from_ b
        continue
    let open_ ← openNames w
    if let .hiddenValue _ := h then
      if !open_.isEmpty then report "P0225" n
      continue
    if open_.any (·.2) then
      report "P0225" n
      continue
    if open_.any (fun k => !visible.contains (k.1, false)) then report "P0225" n
  return (← get).errors.size > before

/-- Whether `ws`, hidden in the trait value type or `Some` type `any`
whose binders are `binders`, meet their bounds (`gen.any.construct`,
`gen.some.hide`), each failure reported at `n`. A `Some` hides a type
where the code is made, so what it may name is not limited
(`gen.some.hide`). -/
def hiddenWitnesses (w : World) (n : Nat) (any : Ty) (binders : List Ty) (ws : Array Ty) : B Unit := do
  let mut classes : List (Ty × Queries.Asked) := []
  let mut required : Array TraitApplication := #[]
  let mut fixed : Array (Ty × Ty) := #[]
  for (h, i) in binders.zipIdx do
    let .hidden entries flags := h | continue
    classes := classes ++ [(ws[i]!, ({copy := flags &&& hiddenCopy != 0, discard := flags &&& hiddenLinear == 0, send := flags &&& hiddenLocal == 0} : Queries.Asked))]
    for e in entries do
      match e with
      | .trait key args =>
        required := required.push {key, receiver := ws[i]!, arguments := (args.map (·.instantiate ws)).toArray}
      | .equal p v => fixed := fixed.push (p.instantiate ws, v.instantiate ws)
      | _ => pure ()
  -- what may be hidden at all comes first
  if (match any with | .any .. => true | _ => false) then
    if ← closedWitnesses n any binders ws then return
  match Queries.checkRequirements w (← scope) (← bounds) classes required with
  | .ok (some _) => report "P0225" n; return
  | .ok none => pure ()
  | .error _ => unsupported "generic call requirements use unrepresented metadata"; return
  for (p, v) in fixed do
    if !(← unify (← resolvedType p) v) then report "P0225" n

/-- Each trait value built in the body, its witnesses against the
binders' bounds where it is built (`gen.any.construct`): the traits with
their arguments, the associated types the bound fixes, `Copy`, and
`Discard` unless the bound has `?Discard`. -/
def anyWitnesses (w : World) : B Unit := do
  let f ← file
  for (n, any, ws) in (← get).constructions do
    let ws ← ws.mapM fun t => do resolvedType (← zonk t)
    let .any binders _ := any | continue
    -- an argument already reported, or a witness nothing fixed
    if ws.any (fun t => match t with | .var _ | .unknown | .error => true | _ => false) ||
        (← get).errorNodes.any (fun pos => n ≤ pos && pos < f.elems[n]!.next) then continue
    hiddenWitnesses w n any binders ws

/-- Whether a type holds something not understood here. -/
partial def unclearTy : Ty → Bool
  | .unknown | .error | .var _ => true
  | .tuple ts | .adt _ ts | .assoc _ _ ts => ts.any unclearTy
  | .array e _ | .slice e | .ptr e | .static e | .snap e => unclearTy e
  | .arrow a b => unclearTy a || unclearTy b
  | _ => false

/-- Whether an argument in `t` is not what the declaration it is given to
asks for. Types in the state were looked at before. -/
partial def failedApplication (w : World) (sc : TyScope) (declared : Array TraitApplication)
    (t : Ty) : StateM (List Ty) Bool := do
  let parts := match t with
    | .tuple ts | .adt _ ts | .assoc _ _ ts => ts
    | .array e _ | .slice e | .ptr e | .static e | .lent e _ | .entry e _ => [e]
    | .arrow a b => [a, b]
    | .fnPtr ps r _ => r :: ps
    | _ => []
  if parts.isEmpty || (← get).contains t then return false
  modify (t :: ·)
  let mut failed := false
  for p in parts do
    if ← failedApplication w sc declared p then failed := true
  if failed then return true
  if let .static target := t then
    return Queries.literalType w (Queries.literalParams w sc) target == some false
  let .adt key args := t | return false
  let some a := w.adts[key]? | return false
  return (Queries.nominalRequirements w sc declared a args.toArray) matches .ok (some _)

/-- Whether a struct, enum or union in the type is given, for a parameter
that it or an implementation meeting its bounds bounds `Closed`, a type that
mentions an open name (`gen.any.closed`). -/
private partial def unclosedApplication (w : World) (t : Ty) : B Bool := do
  if let .adt key args := t then
    if let some a := w.adts[key]? then
      for (g, arg) in a.generics.zip args.toArray do
        if g.closed && !(← openNames arg).isEmpty then return true
      -- the implementations that meet its bounds ask theirs: its methods
      -- and its destructor run them
      if w.implConditions then
        let sc : TyScope := {file := a.file, generics := a.generics, selfTy := none}
        for b in boundsOf w sc do
          let b := {b with receiver := b.receiver.subst args.toArray,
                           arguments := b.arguments.map (·.subst args.toArray)}
          if !(← implConditionsHold b 16) then return true
  let parts := match t with
    | .tuple parts | .adt _ parts | .assoc _ _ parts => parts
    | .array a _ | .slice a | .ptr a | .static a | .snap a | .lent a _ | .entry a _ => [a]
    | .arrow a b => [a, b]
    | .fnPtr params result _ => result :: params
    | _ => []
  parts.anyM (unclosedApplication w)

/-- The types that the body writes and makes values of, now that their
arguments are known: each argument meets the bounds of the parameter that
it is given for (`core.check.instance`). An implementation's own type needs
no check here: its header is asked about it. -/
def bodyApplications (w : World) : B Unit := do
  if Queries.whereUnrepresented w (← scope) (← read).sig.node then return
  let mut visited := (← read).sig.owner.toList
  for (n, t) in (← get).applied do
    let t ← resolvedType (← zonk t)
    if unclearTy t then continue
    let (failed, seen) := (failedApplication w (← scope) (← bounds) t).run visited
    visited := seen
    if failed || (← unclosedApplication w t) then report "P0225" n

/-- Each argument for a parameter bounded `Closed` mentions no open name
(`gen.any.closed`). So does each for an `extern fn` whose address is taken,
which is compiled for each choice (`foreign.callback.generic`). -/
def closedArguments (n : Nat) (callee : FnSig) (arguments : Array Ty) : B Unit := do
  let df := (← read).w.files[callee.file]!.src
  let address := (← file).kind n != "CallExpr" &&
    (df.has callee.node "Extern" || isImported df callee.node)
  for (g, a) in callee.generics.zip arguments do
    if (g.closed || address) && !(← openNames a).isEmpty then report "P0225" n

namespace Founded

/-- What the checks below read many times, read once: each trait's
requirements, each implementation's bounds, and the implementations of
each trait. -/
structure Tables where
  traits : Std.HashMap String (Array TraitApplication)
  bounds : Array (Array TraitApplication)
  byTrait : Std.HashMap String (Array Nat)
  /-- the type parameters of each implementation that only a binding fixes -/
  fixed : Array (Array (Nat × Ty)) := #[]

/-! ### Limits of the search under projected bounds
(`core.check.impl.founded.limit`) -/

def boundLimit : Nat := 16384
def depthLimit : Nat := 128
def sizeLimit : Nat := 1024

/-- The number of names and parameters written in a type. -/
partial def typeSize : Ty → Nat
  | .tuple ts | .adt _ ts | .assoc _ _ ts => ts.foldl (fun n t => n + typeSize t) 1
  | .array e _ | .slice e | .ptr e | .static e | .snap e | .lent e _ => 1 + typeSize e
  | .arrow a b => 1 + typeSize a + typeSize b
  | .fnPtr ps r _ => ps.foldl (fun n t => n + typeSize t) (1 + typeSize r)
  | _ => 1

/-- Whether a type names an associated type. -/
partial def namesAssociated : Ty → Bool
  | .assoc .. => true
  | .tuple ts | .adt _ ts => ts.any namesAssociated
  | .array e _ | .slice e | .ptr e | .static e | .snap e | .lent e _ => namesAssociated e
  | .arrow a b => namesAssociated a || namesAssociated b
  | .fnPtr ps r _ => ps.any namesAssociated || namesAssociated r
  | _ => false

/-- Whether a type of a head names an associated type. The structural model
of a struct or enum is a type of its own there (RFC 0072), and what is inside
it is held to the same rule. -/
partial def headNamesAssociated (w : World) : Ty → Bool
  | t@(.assoc ..) => (structuralSource w t).all fun s =>
    -- a union's model is its snapshot, not a type of its own
    -- (`types.logical.model.structural`)
    (match s with
      | .adt k _ => (w.adts[k]?).any (·.kind == "UnionItem")
      | _ => false) || headNamesAssociated w s
  | .tuple ts | .adt _ ts | .trait _ ts | .hidden ts _ => ts.any (headNamesAssociated w)
  | .array e _ | .slice e | .ptr e | .static e | .snap e | .lent e _ | .entry e _ | .hiddenValue e | .equal _ e => headNamesAssociated w e
  | .arrow a b => headNamesAssociated w a || headNamesAssociated w b
  | .fnPtr ps r _ | .any ps r => ps.any (headNamesAssociated w) || headNamesAssociated w r
  | _ => false

/-- A bound is projected if it names an associated type, or a parameter
that only a binding fixes (`core.check.impl.founded`). -/
def projectedBound (fixed : Array (Nat × Ty)) (b : TraitApplication) : Bool :=
  (b.receiver :: b.arguments.toList).any fun t =>
    namesAssociated t || (parameterNames t).any fun i => fixed.any (·.1 == i)

def substApp (args : Array Ty) (a : TraitApplication) : TraitApplication :=
  {a with receiver := a.receiver.subst args, arguments := a.arguments.map (·.subst args)}

mutual
/-- A type with each associated type replaced by the value the
implementation whose head matches gives it. Whether that implementation's
own bounds hold is a separate requirement (`core.check.impl.founded.assoc`). -/
partial def resolve (w : World) (tb : Tables) (s : FnSig) : Nat → Ty → Ty
  | 0, t => t
  | fuel+1, t =>
    let t := directProjection w s 65 t
    if !namesAssociated t then t else
    let go := resolve w tb s fuel
    match t with
    | .assoc key member ts =>
      let ts := ts.map go
      let value := (tb.byTrait.getD key #[]).findSome? fun j => do
        let args ← instanceArguments w tb s fuel j ts
        return (← implAssociatedValue w w.instances[j]! member).subst args
      match value with
      | some v => go v
      | none => .assoc key member ts
    | .adt n ts => .adt n (ts.map go)
    | .tuple ts => .tuple (ts.map go)
    | .ptr e => .ptr (go e)
    | .static e => .static (go e)
    | .snap e => .snap (go e)
    | .slice e => .slice (go e)
    | .array e n => .array (go e) n
    | .arrow a b => .arrow (go a) (go b)
    | .fnPtr ps r ext => .fnPtr (ps.map go) (go r) ext
    | .lent e m => .lent (go e) m
    | t => t

/-- The arguments at which the head of an implementation is `actual`, a
parameter that only a binding fixes at the associated type it stands for. -/
partial def instanceArguments (w : World) (tb : Tables) (s : FnSig) (fuel : Nat) (ix : Nat)
    (actual : List Ty) : Option (Array Ty) := do
  let j := w.instances[ix]!
  let pattern := j.application.receiver :: j.application.arguments.toList
  if pattern.length != actual.length then none
  let mut sub ← (pattern.zip actual).foldlM (fun sub (p, a) => matchTy p a sub)
    (Array.replicate j.generics.size none)
  for (i, projection) in tb.fixed.getD ix #[] do
    let known := sub.map (·.getD .unknown)
    sub := sub.set! i (some (resolve w tb s fuel (projection.subst known)))
  (sub.zip j.generics).mapM fun (t, g) =>
    t.orElse fun _ => if g.kind != .type then some .unknown else none
end

def normalApp (w : World) (tb : Tables) (s : FnSig) (a : TraitApplication) : TraitApplication :=
  {a with receiver := resolve w tb s 129 a.receiver,
          arguments := a.arguments.map (resolve w tb s 129)}

/-- Assume each bound and what its trait requires, in turn, normalized. -/
partial def assume (w : World) (tb : Tables) (s : FnSig) :
    List TraitApplication → Array TraitApplication → Array TraitApplication
  | [], out => out
  | b :: rest, out =>
    if out.contains b || out.size > 256 then assume w tb s rest out
    else
      let args := #[b.receiver] ++ b.arguments
      let more := (tb.traits.getD b.key #[]).toList.map (substApp args)
      assume w tb s (more.reverse ++ rest) (out.push (normalApp w tb s b))

/-- A search that counts the bounds it follows, and gives up past a limit. -/
structure SearchState where
  count : Nat := 0
  used : Option (List Nat) := none

abbrev Search := ExceptT Unit (StateM SearchState)

/-- Whether a requirement holds by single lookups: an assumed bound, or the
implementation whose head matches with its own bounds holding in turn.
`depth` is `none` until a projected bound is followed; from there every
bound counts, and `depth` is how many lie one under another
(`core.check.impl.founded.limit`). -/
partial def search (classes : TraitInstance → Array Ty → Bool) (w : World) (tb : Tables) (s : FnSig)
    (assumed : Array TraitApplication) (depth : Option Nat) (goal : TraitApplication) : Search Bool := do
  if metByEvery w goal.key then return true
  let goal := normalApp w tb s goal
  if assumed.contains goal then return true
  -- `Typed` by the type's structure, its parameters by what is assumed
  -- (`logic.typeid`)
  if isTyped w goal.key && goal.arguments.isEmpty then
    return match typedParts w goal.receiver with
      | some ps => ps.all fun p => assumed.contains { goal with receiver := p }
      | none => false
  let actual := goal.receiver :: goal.arguments.toList
  if depth.isSome && (actual.map typeSize).sum > sizeLimit then throw ()
  for ix in tb.byTrait.getD goal.key #[] do
    let some args := instanceArguments w tb s 129 ix actual | continue
    if !classes w.instances[ix]! args then continue
    let mut met := true
    for b in tb.bounds[ix]! do
      let under :=
        if depth.isSome || projectedBound (tb.fixed.getD ix #[]) b then some (depth.getD 0 + 1)
        else none
      if let some d := under then
        modify fun st => {st with count := st.count + 1}
        if (← get).count > boundLimit || d > depthLimit then throw ()
      if !(← search classes w tb s assumed under (substApp args b)) then
        met := false
        break
    if met then
      modify fun st => {st with used := st.used.map (ix :: ·)}
      return true
  return false

/-- The search's answer, with `none` where it goes past a limit. -/
def answer (classes : TraitInstance → Array Ty → Bool) (w : World) (tb : Tables) (s : FnSig)
    (assumed : Array TraitApplication) (goal : TraitApplication) : Option Bool :=
  ((search classes w tb s assumed none goal).run.run {}).1.toOption

def holdsWith (classes : TraitInstance → Array Ty → Bool) (w : World) (tb : Tables) (s : FnSig)
    (assumed : Array TraitApplication) (goal : TraitApplication) : Bool :=
  (answer classes w tb s assumed goal).getD false

def holds := holdsWith (fun _ _ => true)

/-- A tuple requires evidence for all components, and a `Merged` for both of
its sides. Primitive permissions without source declarations have no
implementation to look up. -/
partial def contractEvidence (w : World) (tb : Tables) (sc : TyScope) (s : FnSig)
    (key : String) (receiver : Ty) : Bool :=
  let selected := fun _ : Unit =>
    holdsWith (Queries.instanceClasses w sc s.bounds) w tb s (assume w tb s s.bounds.toList #[])
      {key, receiver}
  match receiver with
  | .tuple parts => parts.all (contractEvidence w tb sc s key)
  | .proof | .unknown | .error | .assoc .. => true
  | .adt k args =>
    -- each side of a `Merged`, as the parts of a tuple (`perm.merged`)
    if key == (w.lang.get? "fungible").getD "" && w.lang.get? "perm.merged" == some k then
      args.all (contractEvidence w tb sc s key)
    else (w.adts[k]?).isNone || selected ()
  | _ => selected ()

/-- Resolve a projection from declared bounds or the unique applicable
implementation. Keep the head substitution when reading the definition. -/
def project (w : World) (tb : Tables) (sc : TyScope) (s : FnSig)
    (available : Array TraitApplication) (key member : String) (receiver : Ty)
    (arguments : List Ty) : Option Ty := do
  let mut roots := available
  if let .assoc owner name args := receiver then
    roots := roots ++ (w.associatedBounds.getD (owner,name) #[]).map (substApp args.toArray)
  let assumed := assume w tb s roots.toList #[]
  if assumed.contains {key, receiver, arguments := arguments.toArray} then
    return .assoc key member (receiver :: arguments)
  let classes := Queries.instanceClasses w sc available
  let mut found := none
  for ix in tb.byTrait.getD key #[] do
    let inst := w.instances[ix]!
    let some args := instanceArguments w tb s 129 ix (receiver :: arguments) | continue
    if !classes inst args || !tb.bounds[ix]!.all (fun b =>
        holdsWith classes w tb s assumed (substApp args b)) then continue
    if found.isSome then return ← none
    found := some ((← implAssociatedValue w inst member).subst args)
  found

end Founded

/-- Logical equivalence uses the same implementation and prerequisite
tables as the checks at implementation headers. The enclosing trait can
also supply the relation directly through a declared prerequisite. -/
def relationEvidence (w : World) (tb : Founded.Tables) (caller callee : FnSig)
    (actual : Array Ty) : B (Option Bool) := do
  let some relation := callee.traitOwner | return none
  let runtime := w.lang.get? "cmp.partial_eq" == some relation
  if !runtime && w.lang.get? "logic.partial_equiv" != some relation then return none
  if callee.generics.size != 1 ||
      callee.generics[0]!.copyClass || !callee.equalities.isEmpty ||
      (w.files[callee.file]!.src.child callee.node "WhereClause").isSome then return none
  let #[goal] := callee.bounds | return none
  if goal.key != relation || goal.receiver != .param 0 || !goal.arguments.isEmpty then return none
  let #[receiver] := actual | return none
  let receiver ← resolvedType receiver
  match receiver with
  | .unknown | .error | .var _ => return none
  | _ => pure ()
  -- The explicit trait call in a derived method and a written equality
  -- use the same receiver evidence, including implementation prerequisites.
  if runtime then return some (← hasEq receiver)
  let goal := {goal with receiver}
  let assumed := Founded.assume w tb caller (← bounds).toList #[]
  if Founded.holds w tb caller assumed goal then return some true
  let some owner := caller.traitContext | return some false
  let inherited := Founded.assume w tb caller [owner] assumed
  return some (inherited.contains (Founded.normalApp w tb caller goal))

/-- Whether `part` is `t` or a type written in it. -/
partial def holdsType (part t : Ty) : Bool :=
  t == part || match t with
  | .tuple ts | .adt _ ts => ts.any (holdsType part)
  | .array e _ | .slice e | .lent e _ | .entry e _ => holdsType part e
  | .arrow a b => holdsType part a || holdsType part b
  | .fnPtr ps r _ => ps.any (holdsType part) || holdsType part r
  | _ => false

/-- The type whose derive wrote the implementation of `DecidableEq` that `s`
is in, with that type's declaration. -/
def derivedDecider (w : World) (s : FnSig) : Option (Ty × Adt) := do
  let decidable ← w.lang.get? "logic.decidable_eq"
  guard (s.implementedTrait == some decidable)
  -- the implementation for a type's model
  let own := match ← s.owner with
    | .assoc _ _ [t] => t
    | t => t
  let .adt k _ := own | none
  let a ← w.adts[k]?
  guard (derivesRelation w a.file a.node decidable)
  return (own, a)

/-- A derived `same` decides each field's equation by the implementation of
`DecidableEq` for the field's type (`gen.derive.decidable-eq`). A type with
itself inside a field has none yet. An equation elsewhere with no decider is
elaboration's to report. -/
def derivedEquations (w : World) (tb : Founded.Tables) (s : FnSig) : B Unit := do
  let some (own, a) := derivedDecider w s | return
  let some decidable := w.lang.get? "logic.decidable_eq" | return
  let equations := (← get).equations
  let parts := (a.fields.toList.filter (·.ty != .proof)).map (·.ty) ++ a.variants.toList.flatMap (·.2)
  if let some (n, _) := equations[0]? then
    if parts.any fun t => t != own && holdsType own t then report "P0225" n
  let assumed := Founded.assume w tb s (← bounds).toList #[]
  for (n, t) in equations do
    let t ← resolvedType t
    match t with
    | .nat | .logicInt | .int _ | .bool | .unknown | .error | .var _ => continue
    | _ => pure ()
    -- a runtime part is compared as its model
    let mut receiver := t
    if t matches .adt .. then
      if let some model := w.lang.get? "model" then
        if ← modelPending t then receiver ← resolvedType (.assoc model "M" [t])
    unless Founded.holds w tb s assumed {key := decidable, receiver, arguments := #[]} do
      report "P0225" n

/-- Whether a type holds `error` anywhere. -/
partial def holeTypeHasError : Ty → Bool
  | .error => true
  | .tuple ts | .adt _ ts | .trait _ ts | .hidden ts _ | .assoc _ _ ts => ts.any holeTypeHasError
  | .array t _ | .slice t | .hiddenValue t | .ptr t | .static t | .snap t | .lent t _ | .entry t _ => holeTypeHasError t
  | .arrow a b | .equal a b => holeTypeHasError a || holeTypeHasError b
  | .fnPtr ps r _ => ps.any holeTypeHasError || holeTypeHasError r
  | .any bs body => bs.any holeTypeHasError || holeTypeHasError body
  | _ => false

/-- Whether a statement may give a value of this type: `()`, `!`, a proof,
or a tuple of proofs (`ops.statement.value`). A type not known here may be
one, and a type parameter that may be linear is not discarded either way. -/
partial def mayBeIgnored (tf : TFile) (s : FnSig) (t : Ty) : B Bool := do
  match ← shallow t with
  | .never | .proof | .var _ | .unknown | .error => return true
  | .param i => return (s.generics[i]?).any (genericMaybeLinear tf)
  | .tuple ts => ts.allM (mayBeIgnored tf s)
  | _ => return false

/-- Whether `t` is, or may be, an unsized type of permissions, alone or as a
part of a tuple: a `Merged`, or an associated type `Needs` or `NeedsMut` that
is not known here (`perm.merged`). -/
partial def mayBeUnsized (w : World) : Ty → Bool
  | .tuple ts => ts.any (mayBeUnsized w)
  | .assoc _ member _ => member == "Needs" || member == "NeedsMut"
  | .adt key _ => w.lang.get? "perm.merged" == some key
  | _ => false

/-- Reports `t` at `n` where only a type that has values may stand
(`types.static`, `perm.merged`). -/
def sized (n : Nat) (t : Ty) : B Unit := do
  if mayBeUnsized (← read).w (← resolvedType t) then report "P0263" n

/-- Reports each unsized type argument of the types written in `t`; `seen`
holds the types gone through. -/
partial def sizedArguments (n : Nat) (seen : List Ty) (t : Ty) : B (List Ty) := do
  let parts (seen : List Ty) (ts : List Ty) := ts.foldlM (sizedArguments n) seen
  match t with
  | .array e _ | .slice e | .lent e _ | .entry e _ => sizedArguments n seen e
  | .arrow a b => parts seen [a, b]
  | .fnPtr ps r _ => parts seen (r :: ps)
  | .tuple ts | .assoc _ _ ts => if ts.isEmpty || seen.contains t then return seen else parts (t :: seen) ts
  | .adt key ts =>
    if ts.isEmpty || seen.contains t then return seen
    let before := (← get).errors.size
    let seen ← parts (t :: seen) ts
    let w := (← read).w
    if (← get).errors.size == before && w.lang.get? "perm.merged" != some key then
      for a in ts do sized n a
    return seen
  | _ => return seen

/-- What a signature takes and gives by value has a type with values
(`types.static`, `perm.merged`). -/
def signatureSized (w : World) (s : FnSig) (sc : TyScope) : BSt :=
  let f := w.files[s.file]!.src
  let ret := f.child s.node "Ret"
  let run : B Unit := do
    let mut seen := []
    for p in s.params do seen ← sizedArguments p.decl seen p.ty
    if let some r := ret then discard <| sizedArguments r seen s.ret
    for p in s.params do if p.mode == .val then sized p.decl p.ty
    for clause in ["Needs", "Gives"] do
      for item in contractItems f s.node clause do
        if (proofAnnotation f item).isSome then continue
        let some written := (f.nodes item).find? (fun c => isType (f.kind c)) | continue
        let (mode, ty) := modeTy w sc written
        if mode == .val then sized item ty
    if let some r := ret then if s.retMode == .val then sized r s.ret
  (run { w, fi := s.file, sig := s, sc }).run {} |>.2

/-- The types of a struct's fields and of what an enum's variants hold have
values (`types.static`, `perm.merged`). -/
def partsSized (w : World) (a : Adt) : BSt :=
  let f := w.files[a.file]!.src
  let sc : TyScope := { file := a.file, generics := a.generics, selfTy := none }
  let s : FnSig := {
    vis := 0, visFile := a.file, name := a.name, file := a.file, node := a.node,
    generics := a.generics, receiver := none, params := #[], ret := .tuple [],
    retMode := .val, logic := true, owner := none, bounds := boundsOf w sc }
  let nodes := fun list part =>
    (((f.child a.node list).map f.nodes).getD #[]).filter (f.kind · == part)
  let run : B Unit := do
    if a.kind == "StructItem" then
      let mut seen := []
      for (n, field) in (nodes "FieldList" "Field" ++ nodes "TupleFieldList" "TupleField").zip a.fields do
        seen ← sizedArguments n seen field.ty
        sized n field.ty
    for (n, (_, payload)) in (nodes "VariantList" "Variant").zip a.variants do
      for t in payload do sized n t
  (run { w, fi := a.file, sig := s, sc }).run {} |>.2

/-- What checking a body does once the body is walked: defaults, numbers
nothing fixed, comparisons, literals and call requirements. -/
def finishChecks (w : World) (tb : Founded.Tables) (s : FnSig) (sc : TyScope) : B Unit := do
  let f := w.files[s.file]!.src
  -- explicit parameters the body left unfixed take their defaults
  -- (`gen.param.default.call`)
  let pending := (← get).callDefaults
  let mut groups : Array (Nat × Array Nat) := #[]
  for k in [:pending.size] do
    if let .var i ← shallow pending[k]!.1 then
      if (← get).vkinds[i]! == .any then
        groups := match groups.findIdx? (·.1 == i) with
          | some g => groups.modify g fun (v, ms) => (v, ms.push k)
          | none => groups.push (i, #[k])
  for (i, members) in groups do
    let mut taken : Option Ty := none
    let mut clash : Option Nat := none
    for k in members do
      let some d := pending[k]!.2.1 | continue
      let d ← zonk d
      match taken with
      | none => taken := some d
      | some t => if t != d && clash.isNone then clash := some k
    match taken, clash with
    | some _, some k =>
      report "P0200" pending[k]!.2.2
      bind i .error
    | some t, none => discard <| unify (.var i) t
    | none, _ => pure ()
  -- numbers of logical code nothing fixed are `Nat`s, or `Int`s if
  -- negative (`types.logical`)
  for (t, negative) in (← get).logicLiterals do
    if let .var i ← shallow t then
      if (← get).vkinds[i]! == .int then bind i (if negative then .logicInt else .nat)
  -- numbers nothing fixed (`types.primitive`)
  let st ← get
  for i in [0:st.vars.size] do
    if st.vars[i]!.isNone then
      match st.vkinds[i]! with
      | .int => bind i (.int "i32")
      | .float => bind i (.float 64)
      | .any | .evidence => pure ()
  for (t, n) in (← get).contractResults do
    if let .var v ← shallow t then
      report "P0201" n
      bind v .error
  if let some key := w.lang.get? "fungible" then
    for (n, t, name) in (← get).closureNeeds do
      if Founded.contractEvidence w tb sc s key t then continue
      report "P0266" n
      modify fun st => { st with
        exprs := st.exprs.filter (·.1 != n)
        locals := name.elim st.locals st.locals.erase }
  -- `_` stands for a proof, or for the proposition expected, as in
  -- `assume!(_)` (`logic.hole`); where nothing says that a proof is
  -- expected, it stands for nothing (`types.tuple.dependent`)
  for (n, t, prove) in (← get).openHoles do
    let t ← zonk t
    -- a type in error is reported already; one type checking does not
    -- compute is checked where the proof is found
    if holeTypeHasError t || t == .unknown then continue
    match t with
    | .proof => pure ()
    | .prop => if prove then report "P0270" n
    | .var _ => report "P0270" n
    -- a value of another type (`logic.hole`)
    | _ => report (if prove then "P0270" else "P0200") n
  let exprs ← (← get).exprs.mapM fun (n, t) => do return (n, ← resolvedType t)
  let mut locals : Std.HashMap Nat Local := {}
  for (d, l) in (← get).locals.toList do
    let t ← resolvedType l.ty
    locals := locals.insert d { l with ty := t }
  modify fun st => { st with exprs, locals }
  -- a local that is no borrow holds a value (`foreign.object.foreign`)
  if w.foreignObjects && !s.logic then
    for (d, l) in locals.toList do
      if l.mode == .val && l.origin == .binding && (heldObject w false l.ty).isSome then
        report "P0263" d
  let mut failed : List Nat := []
  for (n, group, t, equality) in (← get).comparisons do
    if let .adt key [] ← zonk t then
      if w.lang["macros.type"]? == some key && computesCode w s then
        unless failed.contains group do report "P0206" n
        failed := group :: failed
        continue
    let ok ← if equality then hasEq t else hasOrd t
    -- a chain whose operands do not compare is one error
    if !ok && !failed.contains group then
      report "P0206" n
      failed := group :: failed
  derivedEquations w tb s
  for (n, t) in (← get).negations do
    if let some name := literalInt (← zonk t) then
      if !signed name then report "P0206" n
  for (n, t, magnitude, negative) in (← get).literals do
    if let some name := literalInt (← zonk t) then
      -- The unsigned-minus error already explains this invalid operand.
      if !(negative && !signed name) && !literalFits name magnitude negative w.pointerBits then
        report "P0207" n
  for (c, callee, selected) in (← get).unfolds do unfoldAccess w s c callee selected
  openRecursion w s
  bodyApplications w
  anyWitnesses w
  -- every entry of a pointer called here is `Fungible`
  -- (`fn.contract.find`)
  if let some key := w.lang.get? "fungible" then
    for (n, ps) in (← get).pointerCalls do
      for t in entriesOf ps false ++ entriesOf ps true do
        let t ← zonk (lentMode t).2
        if !Founded.contractEvidence w tb (← scope) s key t then
          report "P0266" n
  -- the open types already reported, or left to elaboration, which reads a
  -- logical argument, and any argument of a logic call, from the proofs
  -- given (`gen.infer.known`)
  let mut openKnown : List Nat := []
  for (_, callee, arguments) in (← get).requirements do
    for (g, t) in callee.generics.toList.zip arguments.toList do
      if callee.logic || g.kind == .logical then
        openKnown := openParts (← zonk t) ++ openKnown
  -- another error may be the reason a type is open
  let incomplete := !(← get).errorNodes.isEmpty
  -- a variable's own type says more than a later call that needs it
  if !s.logic && !incomplete then
    let sorted := (← get).locals.toList.mergeSort (·.1 ≤ ·.1)
    for (d, l) in sorted do
      let t ← resolvedType l.ty
      if t matches .var _ then continue
      let open_ := openParts t
      if open_.any (!openKnown.contains ·) then report "P0334" d
      openKnown := open_ ++ openKnown
  -- a variable has a type with values (`perm.merged`)
  for (d, l) in (← get).locals.toList do
    if l.origin == .binding then sized d l.ty
  if !s.logic then
    for (n, t) in (← get).ignored do
      if !(← mayBeIgnored w.files[s.file]! s t) && !(← linearTy t) then report "P0289" n
  for (n,callee,arguments) in (← get).requirements do
    let here := fun pos => n ≤ pos && pos < f.elems[n]!.next
    let st ← get
    let wrongMode := st.errorNodes.any here
    if wrongMode && (st.errorNodes.zip st.errors).any (fun (pos,e) => here pos && e.1 != "P0202") then
      continue
    let actual ← arguments.mapM zonk
    if !wrongMode && !callee.logic && !s.logic then
      let open_ := (callee.generics.toList.zip actual.toList).filterMap fun (g, t) =>
        match t with
        | .var i => if g.kind == .type then some i else none
        | _ => none
      if !open_.isEmpty then
        if !incomplete && open_.any (!openKnown.contains ·) then report "P0334" n
        openKnown := open_ ++ openKnown
        continue
    -- An ordinary type parameter is sized even if the argument was
    -- inferred from a borrow. A library query must not pass it by value.
    let mut badSize := false
    for (g, i) in callee.generics.toList.zipIdx do
      if g.kind != .type || !actual[i]?.any (unsizedType w) then continue
      let byValue := (callee.retMode == .val && callee.ret == .param i) ||
        callee.params.any (fun p => p.mode == .val && p.ty == .param i) ||
        (callee.receiver.any (·.1 == .val) && (callee.writtenReceiver <|> callee.owner) == some (.param i))
      let query := ["layout.align", "layout.fits", "bytes.fits", "bytes.value_size"].any fun tag =>
        ((w.lang.get? tag).bind fun key => w.fnOf[key]?).any fun k =>
          w.fns[k]!.file == callee.file && w.fns[k]!.node == callee.node
      let bytes := callee.bounds.any fun b =>
        b.receiver == .param i && ["bytes.into", "bytes.try", "bytes.from"].any fun tag =>
          w.lang.get? tag == some b.key
      -- A byte bound allows a sized layout assumption in an ordinary
      -- body. Other borrowed parameters keep their existing dispatch.
      if (!bytes || query || w.files[callee.file]!.standard) && !byValue then continue
      -- Correcting a borrow cannot make an unsized type admissible.
      -- Replace the mode error for this call, preserving other calls.
      if wrongMode then
        let keep := (st.errorNodes.zip st.errors).filter fun (pos,_) => !here pos
        modify fun old => {old with errorNodes := keep.map Prod.fst, errors := keep.map Prod.snd}
      report "P0263" n
      badSize := true
      break
    if badSize || wrongMode then continue
    if !callee.bounds.isEmpty || callee.traitOwner.isSome then
      modify fun st => { st with actuals := st.actuals.insert n actual }
    closedArguments n callee actual
    let valueNeeded := fun ((t, i) : Ty × Nat) =>
      (heldObject w (mayStandForObject w callee i) t).isSome
    if !callee.logic && actual.zipIdx.any valueNeeded then
      report "P0263" n
      continue
    -- and so has what a call gives for a type parameter
    for (g, t) in callee.generics.toList.zip actual.toList do
      if g.kind == .type && g.name != "Self" then sized n t
    if let some hasEvidence ← relationEvidence w tb s callee actual then
      unless hasEvidence do
        report (if f.isToken n || f.kind n == "BinExpr" then "P0206" else "P0225") n
      continue
    let required := callee.bounds.map (Founded.substApp actual)
    let mut verdict := Queries.callRequirements w (← scope) (← bounds) callee actual
    if let .error reason := verdict then
      if reason == Queries.implementationRequirements then
        -- the signature keeps no bound of the function's `where` clause,
        -- which may be on a type that is no parameter
        let written := (← bounds) ++ declarationBounds w (← scope) s.node
        let available := Founded.assume w tb s written.toList #[]
        let classes := Queries.instanceClasses w (← scope) (← bounds)
        let answers := required.map (Founded.answer classes w tb s available)
        if answers.contains none then
          report "P0288" n
          continue
        verdict := .ok ((answers.toList.findIdx? (· == some false)).map .bound)
    match verdict with
    | .ok (some _) => report "P0225" n
    | .ok none =>
      -- what the implementations it uses ask beyond their bounds holds
      if w.implConditions then
        for b in required do
          if !(← implConditionsHold b 16) then report "P0225" n
    | .error reason =>
      -- A logical member whose only requirement is its receiver trait
      -- can use the same implementation evidence as a header. The full
      -- query can be unavailable for unrelated members of that trait.
      let direct ← do
        let some key := callee.traitOwner | pure false
        let #[receiver] := actual | pure false
        let #[goal] := callee.bounds | pure false
        if !callee.logic || callee.generics.size != 1 || callee.generics[0]!.copyClass ||
            !callee.equalities.isEmpty || goal.key != key || goal.receiver != .param 0 ||
            !goal.arguments.isEmpty || (w.files[callee.file]!.src.child callee.node "WhereClause").isSome then
          pure false
        else
          let declared ← bounds
          let assumed := Founded.assume w tb s declared.toList #[]
          pure (Founded.holdsWith (Queries.instanceClasses w (← scope) declared)
            w tb s assumed {goal with receiver})
      unless direct do unsupported s!"generic call requirements use unrepresented metadata ({reason})"
    -- what the callee's bounds fix, `T: Tr<N = U>`, holds here
    for e in callee.equalities do
      let p ← resolvedType (e.projection.subst actual)
      let v ← resolvedType (e.value.subst actual)
      if !(← unify p v) then report "P0225" n

/-- Whether a value of a type may be used without being named: a proof,
which search may use (`names.unused`). -/
def implicitTy (_w : World) : Ty → Bool
  | .proof => true
  | _ => false

/-- RFC 0050 U2 (`names.unused`): the parameters and body bindings of a
function with a body that no reference in the declaration names, warned
of after the body's types are found; and (G5) each body binding named as a
variant of its enum type. A name beginning with `_` is left
alone, and so is a value that may be linear (its own error says it is
never consumed) or used implicitly. A trait fixes the parameters of its
members, declared there or in an implementation of it. -/
def unusedLocals : B Unit := do
  let cx ← read
  let (w, s) := (cx.w, cx.sig)
  let tf := w.files[s.file]!
  if tf.standard then return
  let f := tf.src
  -- Derived implementations and generated proof-field tests have
  -- prescribed parameters. A test may need only some earlier fields.
  let fixed := s.traitOwner.isSome || s.implementsTrait ||
    f.generatedFrom.any (· ≤ f.elems[s.node]!.start)
  let mut used : Std.HashSet Nat := {}
  for tok in [s.node:f.elems[s.node]!.next] do
    if let some (.loc d _) := tf.names[tok]? then
      if d != tok then used := used.insert d
  for (d, l) in (← get).locals.toList do
    let t ← resolvedType l.ty
    -- a pattern name that is also the matched enum's variant (G5), used or
    -- not
    if l.origin == .binding then
      if let .adt key _ := t then
        if let some a := w.adts[key]? then
          if a.kind == "EnumItem" && a.variants.any (·.1 == f.text d) then
            modify fun st => { st with warnings := st.warnings.push ("W0005", f.line d) }
            continue
    if (f.text d).startsWith "_" || used.contains d then continue
    let code := match l.origin with
      | .param => if fixed then none else some "W0002"
      | .binding => some "W0003"
      | .exempt | .permission => none
    let some code := code | continue
    let maybeLinear ← match t with
      | .param i => pure ((s.generics[i]?).any (genericMaybeLinear tf))
      | _ => linearTy t
    if maybeLinear || implicitTy w t then continue
    modify fun st => { st with warnings := st.warnings.push (code, f.line d) }

/-- The `where` bounds the signature's bounds imply, through their traits
and supertraits (`core.check.trait.acyclic`), whose receiver is not the bound's own receiver
(`PartialOrd`'s `where ModelOf<Self>: PartialOrder` under `T: PartialOrd`):
assumed in the body as written bounds are (`gen.trait.assoc-bound`). A
supertrait stays implied by its trait. -/
partial def impliedWhereBounds : B Unit := do
  let w := (← read).w
  let model := w.lang.get? "model"
  let mut seen := (← read).sig.bounds
  -- a stack, last pushed first, as in the compiler
  let mut todo := seen.toList.reverse
  let mut implied := #[]
  repeat
    let b :: rest := todo | break
    todo := rest
    -- a reported cycle of supertraits (`trait Tr<T>: Tr<(T, T)>`) is cut off
    if seen.size > 256 then break
    let args := #[b.receiver] ++ b.arguments
    for sup in traitRequirements w b.key do
      if some sup.key == model then continue
      -- a supertrait leads on to its own requirements; an implied bound's
      -- own are the solver's to read from its trait, and following them
      -- could go on without end (`where Self::Item: Tr`)
      let supertrait := sup.receiver == .param 0
      let mut app : TraitApplication :=
        {key := sup.key, receiver := sup.receiver.subst args, arguments := sup.arguments.map (·.subst args)}
      if !supertrait then
        app := {app with receiver := ← resolvedType app.receiver,
                         arguments := ← app.arguments.mapM resolvedType}
      if seen.contains app then continue
      seen := seen.push app
      if supertrait then todo := app :: todo
      else implied := implied.push app
  modify fun st => { st with implied }

/-- The first place of a result that has both places and values: a result is
one or the other, or a tuple all of one of them (`fn.accessor.one`). -/
def mixedResult (f : SFile) (decl : Nat) : Option Nat := do
  let result ← f.child decl "Ret"
  let parts ← match f.child result "NamedRet" with
    | some named => some (((f.nodes named).filter (f.kind · == "Param")).filterMap fun p =>
        (f.nodes p).find? (isType <| f.kind ·))
    | none => (f.child result "TupleType").map f.nodes
  if parts.all (f.kind · == "RefType") then none
  parts.find? (f.kind · == "RefType")

/-- A C object, or what points to one: the object, a `Foreign`, a pointer or
a borrow of one, or a sequence of those (`foreign.caller`). -/
partial def isCObject (w : World) : Ty → Bool
  | .lent t _ | .slice t | .array t _ | .ptr t => isCObject w t
  | .adt key args => (w.adts[key]?).any (·.foreignObject) ||
      isLang w (.item key) "foreign" && args.length == 1 && args.all (isCObject w)
  | _ => false

/-- Whether the declarations leave open that a value of the type stays on one
thread, where the trait solver does not answer. -/
partial def mayLackSend (w : World) (generics : Array Generic) (seen : List Ty) (t : Ty) : Bool :=
  if seen.contains t then false else
  let next := mayLackSend w generics (t :: seen)
  match t with
  | .tuple ts => ts.any next
  | .array t _ | .slice t | .ptr t => next t
  | .param i => (generics[i]?).any (·.maybeLocal)
  | .assoc .. => true
  | .adt key args => isLang w (.item key) "one_thread" || (w.adts[key]?).any fun a =>
      a.tied || (a.fields.toList.map (·.ty) ++ a.variants.toList.flatMap (·.2)).any
        fun part => next (part.subst args.toArray)
  | _ => false

/-- The type in `t` that lacks `Send` where nothing keeps it on one thread.
`bound`: the function that passes `t` borrows a `Current`. -/
partial def leavesItsThread (w : World) (s : FnSig) (bound : Bool) : Ty → Bool
  | .lent t _ => leavesItsThread w s bound t
  | .tuple parts => parts.any (leavesItsThread w s bound)
  | .fnPtr ps r true =>
    let bare : Ty → Ty := fun
      | .lent t _ => t
      | t => t
    let bound := ps.any fun
      | .entry t _ => match bare t with
        | .adt key _ => isLang w (.item key) "current"
        | _ => false
      | _ => false
    (ps.map fun
      | .entry t _ => bare t
      | p => p).any (leavesItsThread w s bound) || leavesItsThread w s bound r
  | t =>
    let judged :=
      let sc : TyScope := { file := s.file, generics := s.generics, selfTy := s.owner,
                            traitContext := s.traitContext }
      match Queries.checkRequirements w sc (boundsOf w sc)
          [(t, {copy := false, discard := false, send := true})] #[] with
      | .ok (some _) => true
      | .ok none => false
      | .error _ => mayLackSend w s.generics [] t
    match t with
    | .adt key args =>
      if ["option", "result"].any (isLang w (.item key)) then
        args.any (leavesItsThread w s bound)
      else !bound && !["current", "suspend"].any (isLang w (.item key)) &&
        !isCObject w t && judged
    | _ => !bound && !isCObject w t && judged

/-- `foreign.thread.send`: in the signature of a function that C knows, a type
that lacks `Send` crosses only where the function borrows a `Current`. The
place of the first that does not. -/
def threadBoundError (w : World) (s : FnSig) : Option Nat := Id.run do
  let f := w.files[s.file]!.src
  if s.logic || ((f.child s.node "Extern").isNone && !isImported f s.node) then return none
  let sc : TyScope := { file := s.file, generics := s.generics, selfTy := s.owner }
  let needs := (((f.child s.node "Needs").map f.nodes).getD #[]).toList.filterMap fun item =>
    if f.kind item != "ContractItem" then none else
    ((f.nodes item).find? (fun t => isType (f.kind t))).map fun t => (item, (modeTy w sc t).2)
  let bound := needs.any fun
    | (_, .adt key _) => isLang w (.item key) "current"
    | _ => false
  let name := (f.child s.node "Ident").getD s.node
  let ret := ((f.child s.node "Ret").bind fun n =>
    (f.child n "NamedRet").orElse fun _ => (f.nodes n).find? (fun t => isType (f.kind t))).getD name
  let receiver := match s.receiver, s.owner with
    | some _, some owner => [(name, owner)]
    | _, _ => []
  let parts := receiver ++ s.params.toList.map (fun p => (p.decl, p.ty)) ++ [(ret, s.ret)] ++ needs
  return (parts.find? fun (_, t) => leavesItsThread w s bound t).map (·.1)

/-- `t` with each opaque type of `key` at the scope's own parameters
replaced by its type in `by_`. -/
partial def hiddenAs (key : String) (by_ : Array Ty) : Ty → Ty
  | t@(.opaqueTy g k as) =>
    if g == key && as.zipIdx.all (fun (a, i) => a == .param i) then (by_[k]?).getD t
    else .opaqueTy g k (as.map (hiddenAs key by_))
  | .tuple ts => .tuple (ts.map (hiddenAs key by_))
  | .adt k ts => .adt k (ts.map (hiddenAs key by_))
  | .assoc k m ts => .assoc k m (ts.map (hiddenAs key by_))
  | .array e n => .array (hiddenAs key by_ e) n
  | .slice e => .slice (hiddenAs key by_ e)
  | t => t

/-- The hidden types of the `Some` types `let`s state, once the body is
typed: each meeting its binder's bound (`gen.some.hide`). Each binder's
parameter, with its hidden type. -/
def letHidden (w : World) : B (Array (Nat × Ty)) := do
  let mut out := #[]
  for (n, some_, binders) in (← get).letSomes do
    let hidden ← binders.mapM fun (_, v) => do resolvedType (← zonk v)
    if hidden.any (fun h => match h with | .var _ | .unknown | .error => true | _ => false) then continue
    if let .someType bs _ := some_ then hiddenWitnesses w n some_ bs hidden
    out := out ++ (binders.map (·.1)).zip hidden
  return out

/-- The hidden types of the function's own `Some` result, once the body is
typed: each found, naming no parameter but the function's own, and
meeting its binder's bound (`gen.some.hide`, `gen.some.result`); a
`let`'s opaque type stands for the type it hides. -/
def hiddenResults (w : World) (lets : Array (Nat × Ty)) : B Unit := do
  let s := (← read).sig
  if (← get).hidingVars.isEmpty then return
  let f ← file
  let at_ := (f.child s.node "Ret").getD s.node
  let mut by_ := (Array.range (← scope).generics.size).map Ty.param
  for (p, h) in lets do by_ := by_.set! p (h.subst by_)
  let mut hidden := #[]
  for v in (← get).hidingVars do
    hidden := hidden.push ((← resolvedType (← zonk v)).subst by_)
  let mut found := true
  for h in hidden do
    match h with
    | .var _ =>
      found := false
      report "P0298" at_
    | .unknown | .error => found := false
    | _ =>
      if (parameterNames h).any (· ≥ s.generics.size) then
        found := false
        report "P0298" at_
  if !found then return
  -- each `Some` written in the result: its binders' bounds
  let mut first := 0
  for some_ in s.somes do
    let .someType bs _ := some_ | continue
    hiddenWitnesses w at_ some_ bs (hidden.extract first (first + bs.length))
    first := first + bs.length
  modify fun st => { st with hidden := some hidden }

/-- Whether a body `{ .. }` stands for one written elsewhere. -/
def elidedBlock (f : SFile) (b : Nat) : Bool :=
  match (f.nodes b).toList with
  | [st] => match (f.nodes st).toList with
    | [e] => f.kind e == "RangeExpr" && (f.nodes e).isEmpty
    | _ => f.kind st == "RangeExpr" && (f.nodes st).isEmpty
  | _ => false

/-- `P0297`, as (file, code, node), for each `Some` type written where it
cannot be (`gen.some.position`): anywhere but a parameter's or result's
type of a function that is neither logical nor a trait's method, or a
`let`'s type in such a function, or inside one of those but not inside a
function pointer type or a trait value type; for a binder of an allowed
one whose bound is logical (`gen.some.type`); and for such a function
with a `Some` result and no body. -/
def someTypes (w : World) (skipped : Nat → Bool) : Array (Nat × String × Nat) := Id.run do
  let mut out := #[]
  for fi in [:w.files.size] do
    if skipped fi then continue
    let tf := w.files[fi]!
    let f := tf.src
    let mut allowed : Array Nat := #[]
    for n in [:f.elems.size] do
      if f.kind n != "FnItem" || f.has n "Logic" then continue
      let traitMethod := match w.fnOf[keyOf tf n]? with
        | some i => w.fns[i]!.traitContext.isSome
        | none => false
      if traitMethod then continue
      let params := ((f.child n "Params").map f.nodes).getD #[]
      for p in params do
        if f.kind p == "Param" then allowed := allowed ++ writtenSomes tf p
      let ret := ((f.child n "Ret").map (writtenSomes tf)).getD #[]
      allowed := allowed ++ ret
      if !ret.isEmpty && (f.child n "Block").all (elidedBlock f) then
        out := out.push (fi, "P0297", ret[0]!)
      if let some b := f.child n "Block" then
        for m in [b:f.elems[b]!.next] do
          if f.kind m != "LetStmt" then continue
          for t in (f.nodes m).filter (fun c => isType (f.kind c)) do
            allowed := allowed ++ writtenSomes tf t
    for m in [:f.elems.size] do
      if !writesTraitValue tf m "Some" then continue
      if !allowed.contains m then
        out := out.push (fi, "P0297", m)
        continue
      -- a `Some` hides types only
      for form in (argNodes f (segments f m).2).filter (f.kind · == "ClosureType") do
        for p in (f.nodes form).filter (f.kind · == "Param") do
          let bounds := match f.child p "Bounds" with
            | some bs => (f.nodes bs).filter (f.kind · == "Bound")
            | none => #[p]
          if bounds.any fun b =>
              ((f.child b "PathType").bind (fun path => (segments f path).1.back?)).bind (tf.names[·]?) |>.any
                (fun d => logicalStdDef d || logicalBound w d (w.kinds.size + 1)) then
            out := out.push (fi, "P0297", p)
  return out

/-- `P0298`, as (file, code, node), for each function whose `Some` result
hides a type that holds an opaque type of the function itself, directly
or through the hidden types of other functions (`gen.some.result`). -/
def ownResults (w : World) (hidden : Array (String × Array Ty)) : Array (Nat × String × Nat) := Id.run do
  let keys (t : Ty) : List String := (opaquesIn t).filterMap fun o => match o with
    | .opaqueTy key _ _ => some key
    | _ => none
  let direct : Std.HashMap String (List String) := hidden.foldl (init := {}) fun m (f, ts) =>
    m.insert f (ts.toList.flatMap keys)
  let mut out := #[]
  for (f, _) in hidden do
    let mut seen := [f]
    let mut pending := direct.getD f []
    let mut found := false
    let mut fuel := hidden.size * hidden.size + 1
    while !pending.isEmpty && fuel > 0 do
      fuel := fuel - 1
      let g := pending.head!
      pending := pending.tail!
      if g == f then
        found := true
        break
      if seen.contains g then continue
      seen := g :: seen
      pending := pending ++ direct.getD g []
    if found then
      if let some (fi, node) := w.locate f then
        out := out.push (fi, "P0298", (w.files[fi]!.src.child node "Ret").getD node)
  return out

/-- The types found in one function's body, or why it was not checked. -/
private def checkBody (w : World) (tb : Founded.Tables) (s : FnSig)
    (captures : Std.HashMap Nat Ty := {}) : Option (Except String BSt) := do
  let f := w.files[s.file]!.src
  let block := f.child s.node "Block"
  if f.kind s.node == "MacroItem" then
    if patEntry w w.files[s.file]! s.node then
      if (fixedPat w s.file s.node).isSome then return .ok {}
      return .ok { errors := #[("P0272", f.line s.node)] }
    if typeEntry w w.files[s.file]! s.node then
      if (fixedType w s.file s.node).isSome then return .ok {}
      return .ok { errors := #[("P0272", f.line s.node)] }
    if fixedExpression w s then
      if let some gs := f.child s.node "Generics" then
        if let some param := f.child gs "ConstParam" then
          return .ok { errors := #[("P0271", f.line param)] }
    let result := (macroSuccess w s.ret).getD s.ret
    if (expressionIndex w result).isNone && !deriveProducer w s then
      return .ok { errors := #[("P0272", f.line s.node)] }
    if erasedHandle w result then
      return .ok { errors := #[("P0271", f.line s.node)] }
    let options := macroOptions w s
    if let some a := options then
      if !hasClass w a.file a.node "Literal" || a.tuple || !a.generics.isEmpty ||
          !a.indices.isEmpty || a.fields.any (fun fl => fl.logical || !(macroScalar ((optionPayload w fl.ty).getD fl.ty))) then
        return .ok { errors := #[("P0271", f.line s.params.back!.decl)] }
    if let some ps := f.child s.node "Params" then
      let nodes := if options.isSome then (f.nodes ps).pop else f.nodes ps
      let params := if options.isSome then s.params.pop else s.params
      for p in f.nodes ps do
        if let some dots := f.child p "DotDot" then
          let valid := match params.back? with
            | some last =>
              nodes.back? == some p && last.mode == .val &&
              match last.ty with
              | .adt key [x] => w.lang["macros.const_array"]? == some key && (macroScalar x || (expressionIndex w x).isSome)
              | _ => false
            | none => false
          if !valid then return .ok { errors := #[("P0272", f.line dots)] }
  if computesCode w s then
    if let some body := block then
      -- Assignment may inherit a written category from the binding.
      -- Resolve by declaration identity so that shadowing cannot borrow
      -- the category of a different variable with the same name.
      let mut stated := #[]
      for n in [body:f.elems[body]!.next] do
        if f.kind n == "LetStmt" && f.has n "Colon" then
          if let some pat := f.child n "IdentPat" then
            if let some name := f.child pat "Ident" then stated := stated.push name
      if let some bad := quotePosition w.files[s.file]! stated body true then
        return .ok { errors := #[("P0271", f.line bad)] }
      -- Check each quote before publishing any body types. A splice
      -- belongs to the computation. A nested quote in it starts afresh.
      for n in [body:f.elems[body]!.next] do
        if f.kind n == "TemplateExpr" then
          if let some code := (f.nodes n)[0]? then
            if let some (diagnostic, atNode) := templateError w w.files[s.file]! s code code false false then
              return .ok { errors := #[(diagnostic, f.line atNode)] }
  if let some pos := externFunctionError w s then
    return .ok { errors := #[("P0221", f.line pos)] }
  let runtime := block.filter (!toCome f ·)
  -- a logic fn's body is logical code (`logic.fn`)
  let mut logicBody := false
  if s.logic && !hasPermissionContract w s then
    if block.isSome && hasTypedDeedPort s then
      return .error "typed share bodies are checked by the Core reference"
    logicBody := true
  let props := signaturePropositions f w.files[s.file]!.names s.node
  if let some place := mixedResult f s.node then
    return .ok { errors := #[("P0211", f.line place)] }
  if runtime.isNone && props.isEmpty then none
  let sc : TyScope := { file := s.file, generics := s.generics, selfTy := s.owner, traitContext := s.traitContext }
  if unsupportedShortAssociated w sc s.node then
    return .error "short associated lookup uses an unrepresented receiver, application or visibility context"
  let run : B Unit := do
    -- a returned value is checked against the result with each opaque
    -- type of its own `Some` a variable (`gen.some.hide`)
    if runtime.isSome && !s.opaques.isEmpty then
      let mut hidingVars := #[]
      for _ in s.opaques do hidingVars := hidingVars.push (← fresh)
      modify fun st => { st with hidingVars, ret := some (hiddenAs (keyOf w.files[s.file]! s.node) hidingVars s.ret) }
    let ret := (← get).ret.getD s.ret
    impliedWhereBounds
    for p in s.params do
      let l : Local := { ty := p.ty, mode := p.mode, mutable := p.mutable || p.mode == .mut, origin := .param }
      modify fun st => { st with locals := st.locals.insert p.decl l }
    if let some needs := f.child s.node "Needs" then
      for item in f.nodes needs do
        if f.kind item != "ContractItem" then continue
        let some name := f.child item "Ident" | continue
        if let some mode := unitNeed f item then
          modify fun st => { st with locals := st.locals.insert name { ty := .tuple [], mode, mutable := f.has item "Mut" || mode == .mut, origin := .permission } }
          continue
        if (proofAnnotation f item).isSome then
          modify fun st => { st with locals := st.locals.insert name { ty := .proof, mode := .val, mutable := false, origin := .exempt } }
          continue
        -- A named entry binds its declared type and mode
        -- even if the type is ill-formed. No particular std item is required.
        let some written := (f.nodes item).find? (fun c => isType (f.kind c)) | continue
        let (mode, ty) := modeTy w sc written
        let l : Local := { ty, mode, mutable := f.has item "Mut" || mode == .mut, origin := .permission }
        modify fun st => { st with locals := st.locals.insert name l }
    -- Resolution restricts named output proofs to later guarantees.
    if let some gives := f.child s.node "Gives" then
      for item in f.nodes gives do
        if f.kind item != "ContractItem" || (proofAnnotation f item).isNone then continue
        let some name := f.child item "Ident" | continue
        modify fun st => { st with locals := st.locals.insert name { ty := .proof, mode := .val, mutable := false, origin := .exempt } }
    if let some (m, tok) := s.receiver then
      -- the written type of `self` leads to that of the methods
      -- (`fn.method.receiver`)
      if let (some written, some of, false) := (s.writtenReceiver, s.owner, s.logic) then
        let of ← zonk (← resolvedType of)
        if (← zonk (← resolvedType written)) != of then
          unless (← leadOf written) matches .unknown do
            if (← leadsTo written) != some of then report "P0200" tok
      let l : Local := { ty := (s.writtenReceiver <|> s.owner).getD .unknown, mode := m, mutable := m == .mut, origin := .exempt }
      modify fun st => { st with locals := st.locals.insert tok l }
    -- the signature's propositions, with the named results in scope
    if !props.isEmpty then
      if let some named := (f.child s.node "Ret").bind (f.child · "NamedRet") then
        -- each part, named or not, keeps its position (`types.tuple.dependent`)
        let names := ((f.nodes named).filter (f.kind · == "Param")).map (f.child · "Ident")
        let parts := match ret with
          | .tuple ts => if names.size != 1 then ts.toArray else #[ret]
          | t => #[t]
        let whole := parts.size == names.size
        for k in [:names.size] do
          let some name := names[k]! | continue
          let ty := if whole then parts[k]! else .unknown
          modify fun st => { st with locals := st.locals.insert name { ty, mode := .val, mutable := false, origin := .exempt } }
      -- the named components of tuple types in the signature
      -- (`types.tuple.dependent`)
      for part in (f.nodes s.node).filter (fun c => f.kind c == "Params" || f.kind c == "Ret") do
        bindComponents part
      for p in props do proposition p
    -- `#[decreases(e)]` (`logic.fn.total`): logical code over the
    -- parameters, a `Nat` or an `Int`, on a logic function
    let measure := ((f.nodes s.node).filter (f.kind · == "Attr")).findSome? fun a =>
      (f.nodes a).find? (f.kind · != "Decidable")
    if let some m := measure then
      if !s.logic then report "P0213" m
      else
        let t ← logical (expr m none)
        match ← shallow t with
        | .error | .unknown => pure ()
        | _ => if (← number t).isNone then expect m t (some .nat)
    if let some b := runtime then
      if logicBody then
        modify fun st => { st with logic := true }
        let _ ← exprR b (some ret) true
        modify fun st => { st with logic := false }
      else
        modify fun st => { st with returnTails := returnEntriesAt f b }
        let _ ← exprR b (some ret) true
    finishChecks w tb s sc
    -- the hidden types of `let`s' and of a result's `Some` types
    -- (`gen.some.let`, `gen.some.result`)
    let lets ← letHidden w
    hiddenResults w lets
    if runtime.isSome then unusedLocals
    if s.outputTrait.isSome then
      for (hole, ty) in (← get).captures.toList do
        let t ← zonk ty
        modify fun st => { st with captures := st.captures.insert hole t }
  let ((), st) := (run { w, fi := s.file, sig := s, sc, project := Founded.project w tb sc s }).run { captures }
  match st.unsupported with
  | some why => some (.error why)
  | none =>
    if signatureHasLogicalIndices w s ||
       st.exprs.any (fun e => unrepresentedIndices w s.generics e.2) ||
       st.locals.toList.any (fun l => unrepresentedIndices w s.generics l.2.ty) then
      some (.error "logical type-index identity is not represented by the runtime reference")
    else some (.ok st)

/-- The logical code of an implementation's value of an associated type
with indices, `type Bound<p: Prop> = @(p && q);`: checked in the
implementation's scope, each index a value of the type it is declared with
(`gen.assoc`). -/
def checkAssociated (w : World) (tb : Founded.Tables) (i : TraitInstance) (m : Nat) : Option (Except String BSt) := do
  let f := w.files[i.file]!.src
  let some g := f.child m "Generics" | none
  let some v := (f.nodes m).find? (fun c => isType (f.kind c)) | none
  let props := if f.kind v == "ProofType" then #[v] else propositionsIn f w.files[i.file]!.names v
  if props.isEmpty then none
  let sc : TyScope := {file := i.file, generics := i.generics, selfTy := some i.application.receiver}
  let s : FnSig := {
    vis := 0, visFile := i.file, name := ((f.child m "Ident").map f.text).getD "", file := i.file,
    node := m, generics := i.generics, receiver := none, params := #[], ret := readTy w sc v,
    retMode := .val, logic := true, owner := some i.application.receiver,
    bounds := boundsOf w sc }
  let run : B Unit := do
    for p in f.nodes g do
      let some name := f.child p "Ident" | continue
      let bound := ((f.child p "Bounds").map f.nodes).getD #[] |>.filter (f.kind · == "Bound")
        |>.findSome? (f.child · "PathType")
      let ty := match bound with
        | some path => readTy w sc path
        | none => .unknown
      modify fun st => { st with locals := st.locals.insert name { ty, mode := .val, mutable := false } }
    for p in props do proposition p
    finishChecks w tb s sc
  let ((), st) := (run { w, fi := i.file, sig := s, sc }).run {}
  match st.unsupported with
  | some why => some (.error why)
  | none => some (.ok st)

/-- The named fields of a struct declaration: each one's name and the type
written for it. -/
def namedFields (f : SFile) (decl : Nat) : Array (Nat × Nat) :=
  ((f.nodes decl).filter (f.kind · == "FieldList")).flatMap fun l =>
    ((f.nodes l).filter (f.kind · == "Field")).filterMap fun fl => do
      let name ← f.child fl "Ident"
      let ty ← (f.nodes fl).find? (fun c => isType (f.kind c))
      return (name, ty)

/-- The lines `#[derive(Literal)]` is refused at (P0260): the name of a
type with no constants, else each part that cannot be written out. -/
def literalErrors (w : World) (a : Adt) : Array Nat := Id.run do
  if !hasClass w a.file a.node "Literal" then return #[]
  let (ci, decl) := w.structSpecs.getD (a.file, a.node) (a.file, a.node)
  let tf := w.files[ci]!
  let g := tf.src
  let classes := ((g.child decl "Bounds").map g.nodes).getD #[]
  let names : Nat → String → Bool := fun b name =>
    ((g.child b "PathType").bind (fun p => (segments g p).1.back?)).any fun t =>
      match (tf.names[t]? : Option RDef) with
      | some (.builtin _ d) | some (.planned _ d) => d == name
      | _ => false
  if hasClass w a.file a.node "Logical" ||
      classes.any (fun b => g.has b "Bang" && names b "Discard") ||
      (((w.ifaces[a.key]?).getD #[]).contains "Drop" && !derivesDrop w a.file a.node) then
    return ((g.child decl "Ident").map g.line).toArray
  let f := w.files[a.file]!.src
  let nodes := fun list part =>
    (((f.child a.node list).map f.nodes).getD #[]).filter (f.kind · == part)
  let mut out := #[]
  for (fl, field) in (nodes "FieldList" "Field" ++ nodes "TupleFieldList" "TupleField").zip a.fields do
    if field.logical || Queries.literalType w #[] field.ty == some false then out := out.push (f.line fl)
  for (v, (_, payload)) in (nodes "VariantList" "Variant").zip a.variants do
    for t in payload do
      if Queries.literalType w #[] t == some false then out := out.push (f.line v)
  return out

/-- The declared type of a logical generic parameter, `asset: Asset<C>`, read
in its declaration's scope. -/
def logicalParamTy (w : World) (sc : TyScope) (g : Generic) : Option Ty := do
  guard (g.kind == .logical)
  let f := w.files[sc.file]!.src
  let path ← g.boundNodes.findSome? (f.child · "PathType")
  return readTy w sc path

/-- A braced index on a nominal type is a logical expression. Instantiate
    its declared type at the arguments of this application. -/
partial def fieldIndexBlocks (w : World) (sc : TyScope) (n : Nat) : Array (Nat × Ty) := Id.run do
  let tf := w.files[sc.file]!
  let f := tf.src
  let mut out := #[]
  if f.kind n == "PathType" then
    let (segs,gargs) := segments f n
    if let some (.item key) := segs.back?.bind (tf.names[·]?) then
      if let some a := w.adts[key]? then
        let args := argNodes f gargs
        let scope : TyScope := {file := a.file, generics := a.generics, selfTy := none}
        for (g,arg) in a.generics.zip args do
          if f.kind arg != "Block" then continue
          if let some t := logicalParamTy w scope g then
            out := out.push (arg, t.subst (args.map (readTy w sc ·)))
  for c in f.nodes n do
    if isType (f.kind c) || ["PathSeg","GenericArgs"].contains (f.kind c) then
      out := out ++ fieldIndexBlocks w sc c
  return out

/-- The logical code of a struct's field types, `small: @(n < 100)`:
checked in the struct's scope, each field a value of its type
(`types.struct.fields`). -/
def checkStruct (w : World) (tb : Founded.Tables) (a : Adt) : Option (Except String BSt) := do
  if a.kind != "StructItem" then none
  let f := w.files[a.file]!.src
  let names := w.files[a.file]!.names
  let fields := namedFields f a.node
  let props := fields.flatMap fun (_, t) =>
    if f.kind t == "ProofType" || valueIndexed f names t || (indexTerms f names t).isSome then
      #[t]
    else propositionsIn f names t
  let sc : TyScope := {file := a.file, generics := a.generics, selfTy := none}
  let blocks := fields.flatMap fun (_, t) => fieldIndexBlocks w sc t
  if props.isEmpty && blocks.isEmpty then none
  let some first := a.fields[0]? | none
  let s : FnSig := {
    vis := 0, visFile := a.file, name := a.name, file := a.file, node := a.node,
    generics := a.generics, receiver := none, params := #[], ret := first.ty,
    retMode := .val, logic := true, owner := none, bounds := boundsOf w sc }
  let run : B Unit := do
    for (name, ty) in a.indices do
      modify fun st => { st with locals := st.locals.insert name { ty, mode := .val, mutable := false } }
    for ((name, _), fl) in fields.zip a.fields do
      modify fun st => { st with locals := st.locals.insert name { ty := fl.ty, mode := .val, mutable := false } }
    for (arg,t) in blocks do
      logical do let _ ← expr arg (some t)
    for p in props do proposition p
    finishChecks w tb s sc
  let ((), st) := (run { w, fi := a.file, sig := s, sc }).run {}
  match st.unsupported with
  | some why => some (.error why)
  | none => some (.ok st)

/-- The arms of a declared proposition (`logic.prop.decl`): each condition is
a proposition over the parameters and the arm's witnesses. -/
def checkProp (w : World) (tb : Founded.Tables) (key : String) : Option (Except String BSt) := do
  let of ← propDecl w key
  let arms ← of.arms
  let f := w.files[of.file]!.src
  let sc : TyScope := { file := of.file, generics := of.generics, selfTy := none }
  let s : FnSig := {
    vis := 0, visFile := of.file, name := key, file := of.file, node := of.node,
    generics := of.generics, receiver := none, params := #[], ret := .prop,
    retMode := .val, logic := true, owner := none, bounds := boundsOf w sc }
  let bindAll (xs : Array (Nat × Ty)) : B Unit := do
    for (name, ty) in xs do
      modify fun st => { st with locals := st.locals.insert name { ty, mode := .val, mutable := false } }
  let run : B Unit := do
    modify fun st => { st with declaring := some key }
    bindAll of.params
    for arm in arms do
      bindAll arm.witnesses
      selfReferences key arm.node
      if let some ps := f.child arm.node "Params" then
        for p in f.nodes ps do propositions p
      if let some b := f.child arm.node "Block" then
        logical do let _ ← expr b (some .prop)
    finishChecks w tb s sc
  let ((), st) := (run { w, fi := of.file, sig := s, sc }).run {}
  match st.unsupported with
  | some why => some (.error why)
  | none => some (.ok st)

def codes : List String :=
  ["P0271", "P0273", "P0274"] ++
  ["P0200", "P0201", "P0202", "P0203", "P0204", "P0205", "P0206", "P0207", "P0209", "P0210", "P0211", "P0212", "P0213", "P0214",
   "P0331", "P0332", "P0333", "P0335", "P0219", "P0220", "P0221", "P0222", "P0223", "P0224", "P0226", "P0229", "P0230", "P0231", "P0232", "P0235", "P0236", "P0237", "P0239", "P0247", "P0248", "P0249", "P0250", "P0238", "P0225", "P0323", "P0324", "P0240", "P0339", "P0241", "P0242", "P0243", "P0244", "P0245", "P0246", "P0254", "P0255", "P0258", "P0263", "P0259", "P0260", "P0266", "P0269", "P0270", "P0287", "P0290", "P0293", "P0294", "P0295", "P0296", "P0297", "P0298", "P0327", "P0329", "P0341", "P0342", "P0283", "P0288", "P0289", "P0334", "P0337", "P0228", "W0002", "W0003", "W0005"]

/-- Whether a type mentions a parameter. -/
partial def mentions (i : Nat) : Ty → Bool
  | .param j => i == j
  | .tuple ts | .adt _ ts | .assoc _ _ ts => ts.any (mentions i)
  | .slice e | .ptr e | .static e | .snap e | .lent e _ | .entry e _ => mentions i e
  | .array a b | .arrow a b => mentions i a || mentions i b
  | .fnPtr ps r _ => ps.any (mentions i) || mentions i r
  | _ => false

/-- The first run-time type parameter a logical signature names bare: reached
through tuples, logical functions and logical records only. A model, a
snapshot, a borrow or a run-time type stops the walk (`types.logical.model`,
owner decision 4 of the Chapter 13 migration). -/
partial def bareParameter (w : World) (logical : Nat → Bool) : Ty → Option Nat
  | .param i => if logical i then none else some i
  | .tuple ts => ts.findSome? (bareParameter w logical)
  | .arrow a b => (bareParameter w logical a).orElse fun _ => bareParameter w logical b
  | .adt k ts => match w.adts[k]? with
    | some a => if hasClass w a.file a.node "Logical" then ts.findSome? (bareParameter w logical) else none
    | none => none
  | _ => none

/-- The by-value parameters and written result of a logic fn whose types
name a run-time type parameter bare (`P0225`), once per parameter: the
node of each parameter's name, or of the result. Receivers and borrowed
parameters are places, read through their models where they are used. -/
def runtimeParameters (w : World) (s : FnSig) : Array Nat := Id.run do
  if !s.logic then return #[]
  let f := w.files[s.file]!.src
  let logicalAt (i : Nat) : Bool := match s.generics[i]? with
    | none => true
    | some g => g.kind != .type || genericLogical w s.file g ||
        s.bounds.any fun b => b.receiver == .param i && traitLogical w b.key
  let params := (s.params.filter (·.mode == .val)).map fun p => (p.ty, p.decl)
  let ret := ((f.child s.node "Ret").map fun r => #[(s.ret, r)]).getD #[]
  let mut reported : List Nat := []
  let mut out := #[]
  for (ty, at_) in params ++ ret do
    match bareParameter w logicalAt ty with
    | some i =>
      if !reported.contains i then
        reported := i :: reported
        out := out.push at_
    | none => pure ()
  return out

/-- A bare logic receiver needs a logical type at the declaration.
A runtime bool is its own snapshot but is not declared Logical. -/
partial def logicalReceiverType (w : World) (s : FnSig) : Ty → Bool
  | .tuple ts => ts.all (logicalReceiverType w s)
  | .bool => false
  | t => snapReduce w s.file s.generics t == some t

def validLogicReceiver (w : World) (s : FnSig) : Bool := Id.run do
  let some t := s.owner | return true
  let logical := match s.traitOwner with
    | some key => traitLogical w key
    | none => logicalReceiverType w s t
  if logical then return true
  match s.writtenReceiver with
  | none => return false
  | some (.assoc key _ [of]) => return w.lang.get? "model" == some key && of == t
  | some .unknown | some .error => return true
  | some r => return r == snapOf w s.file s.generics t

/-- The errors of a declaration's defaults (`gen.param.default.check`): a
type default against its parameter's class and bounds, the other
parameters abstract under theirs; a const default against its type. The
parameters from `own` on are the declaration's. A trait's default that
mentions `Self` is checked where it is taken. -/
def defaultErrors (w : World) (sc : TyScope) (own : Nat) (bounds : Array TraitApplication)
    (traitScope : Bool) : Array (String × Nat) := Id.run do
  let tf := w.files[sc.file]!
  let f := tf.src
  let mut out := #[]
  for i in [own:sc.generics.size] do
    let g := sc.generics[i]!
    let some d := g.default | continue
    match g.kind with
    | .const =>
      let earlier := {sc with generics := sc.generics.extract 0 i}
      for (code, pos) in countErrors w sc.file d (some earlier) do out := out.push (code, pos)
    | .other =>
      let some param := f.constParam g.decl | continue
      let some written := f.child param "PathType" | continue
      let some name := (segments f written).1.back? | continue
      let ty := f.text name
      if !intNames.contains ty then continue
      let (negative, lit) := if f.kind d == "PrefixExpr" && f.has d "Minus" then
          (true, (f.nodes d).find? (f.kind · == "Lit")) else (false, if f.kind d == "Lit" then some d else none)
      let some lit := lit | continue
      let some tok := f.child lit "Int" | continue
      let some magnitude := intValue (f.text tok) | continue
      if !literalFits ty magnitude negative w.pointerBits then out := out.push ("P0207", d)
    | .logical => pure ()
    | .type =>
      let ty := readTy w sc d
      if traitScope && mentions 0 ty then continue
      let place := (Array.range sc.generics.size).map Ty.param |>.set! i ty
      let required := bounds.filter (·.receiver == .param i)
      let declared := bounds.filter (·.receiver != .param i)
      let goals := required.map fun b => {b with receiver := ty, arguments := b.arguments.map (·.subst place)}
      let mut copy := false
      let mut discard := true
      let mut send := !g.maybeLocal
      for b in g.boundNodes do
        let some path := f.child b "PathType" | continue
        let some tok := (segments f path).1.back? | continue
        match tf.names[tok]? with
        | some (.builtin _ "Copy") | some (.planned _ "Copy") => copy := true
        | some (.builtin _ "Discard") | some (.planned _ "Discard") =>
          if f.has b "Question" then discard := false
        | some (.builtin _ "Send") | some (.planned _ "Send") =>
          if f.has b "Question" then send := false
        | _ => pure ()
      if traitScope && i == 0 then discard := false
      match Queries.checkRequirements w sc declared [(ty, {copy, discard, send})] goals with
      | .ok (some _) => out := out.push ("P0225", d)
      | _ => pure ()
  return out

/-! ## Termination of implementations by their form (RFC 0044)

An implementation's bounds and the projections its associated types name
are below its head (`core.check.impl.founded`,
`core.check.impl.founded.assoc`), and the traits a trait requires never
lead back to it (`core.check.trait.acyclic`). -/

namespace Founded

/-- A type's size and how often each type parameter occurs in it. -/
structure Measure where
  size : Nat := 0
  occurs : Array Nat := #[]
  deriving Inhabited

def Measure.add (a b : Measure) : Measure :=
  let n := max a.occurs.size b.occurs.size
  {size := a.size + b.size, occurs := (Array.range n).map fun i => a.occurs.getD i 0 + b.occurs.getD i 0}

/-- The first parameter that occurs in `a` more often than in `b`. -/
def Measure.moreOften (a b : Measure) : Option Nat :=
  (List.range a.occurs.size).find? fun i => a.occurs.getD i 0 > b.occurs.getD i 0

def Measure.smaller (a b : Measure) : Bool := a.size < b.size && (a.moreOften b).isNone
def Measure.notLarger (a b : Measure) : Bool := a.size ≤ b.size && (a.moreOften b).isNone

/-- The size of a type: the names and type parameters written in it, each
occurrence counted; logical and const arguments count nothing. -/
partial def measure (gs : Array Generic) : Ty → Measure
  | .param i =>
    if (gs[i]?).all (·.kind == .type) then {size := 1, occurs := (Array.replicate (i+1) 0).set! i 1}
    else {}
  | .tuple ts | .adt _ ts | .assoc _ _ ts => ts.foldl (fun m t => m.add (measure gs t)) {size := 1}
  | .array e _ | .slice e | .ptr e | .static e | .snap e => ({size := 1} : Measure).add (measure gs e)
  | .arrow a b => (({size := 1} : Measure).add (measure gs a)).add (measure gs b)
  | .number _ => {}
  | _ => {size := 1}

def measureAll (gs : Array Generic) (ts : List Ty) : Measure :=
  ts.foldl (fun m t => m.add (measure gs t)) {}

/-- A goal `X, B..` is below a head `H, A..`: its receiver is smaller, or no
larger with the whole goal smaller. -/
def below (gs : Array Generic) (goal head : List Ty) : Bool :=
  let x := measure gs (goal.headD .unknown)
  let h := measure gs (head.headD .unknown)
  x.smaller h || (x.notLarger h && (measureAll gs goal).smaller (measureAll gs head))

/-- The type parameters a list of types names. -/
def params (gs : Array Generic) (ts : List Ty) : List Nat :=
  let m := measureAll gs ts
  (List.range m.occurs.size).filter (m.occurs.getD · 0 > 0)

/-- A trait's declaration and scope: `Self`, then its own parameters. -/
def traitScope (w : World) (key : String) : Option (Nat × Nat × TyScope) := do
  let (fi, decl) ← w.locate key
  let gs := genericsOf w fi decl
  let selfParam : Generic := {decl := w.files[fi]!.src.elems.size, name := "Self", kind := .type, maybeLocal := traitLocal w key}
  let selfApp : TraitApplication :=
    {key, receiver := .param 0, arguments := (Array.range gs.size).map (fun i => .param (i+1))}
  let sc : TyScope := {file := fi, generics := #[selfParam] ++ gs, selfTy := some (.param 0),
                       traitContext := some selfApp}
  return (fi, decl, sc)

/-- What a trait requires of `Self`: its parameters' bounds, its `where`
clause and its supertraits. -/
def traitBounds (w : World) (key : String) : Array TraitApplication :=
  traitRequirements w key

def instanceScope (i : TraitInstance) : TyScope :=
  {file := i.file, generics := i.generics, selfTy := some i.application.receiver, traitContext := some i.application}

/-- Trait and goal of every outermost projection, including one nested
inside a type constructor in an adopted default. -/
partial def projections : Ty → List (String × List Ty)
  | .assoc key _ ts => [(key, ts)]
  | .tuple ts | .adt _ ts => ts.flatMap projections
  | .array e _ | .slice e | .ptr e | .static e | .snap e | .lent e _ => projections e
  | .arrow a b => projections a ++ projections b
  | .fnPtr ps r _ => (r :: ps).flatMap projections
  | _ => []

private def step (i : TraitInstance) (dst : String) (goal : List Ty)
    (edges : List Proverb.Blanket.Edge) : Option (List Proverb.Blanket.Edge) := do
  let x :: _ := goal | none
  let h := i.application.receiver
  if (measure i.generics x).smaller (measure i.generics h) then return edges
  let marked := !below i.generics goal (h :: i.application.arguments.toList)
  guard (!marked || ((h matches .param _) && x == h))
  return ⟨i.application.key, dst, marked⟩ :: edges

private def definitionSteps (i : TraitInstance) (fixed : Array (Nat × Ty))
    (edges : List Proverb.Blanket.Edge) (ty : Ty) : Option (List Proverb.Blanket.Edge) :=
  (projections ty).foldlM (init := edges) fun acc (dst, goal) => do
    guard (!goal.any namesAssociated && !(params i.generics goal).any fun p => fixed.any (·.1 == p))
    step i dst goal acc

/-- The type parameters of an implementation that only a binding fixes, `X`
in `I: Source<Item = X>`, in the order they are fixed: the head's
parameters are known first, then in rounds those bound to an associated
type that names only known ones. -/
def fixedParameters (w : World) (i : TraitInstance) : Array (Nat × Ty) := Id.run do
  let bindings := declarationEqualities w (instanceScope i) i.node
  let mut known := params i.generics (i.application.receiver :: i.application.arguments.toList)
  let mut out := #[]
  for _ in bindings do
    let mut round := #[]
    for e in bindings do
      let .param p := e.value | continue
      if known.contains p || round.any (·.1 == p) then continue
      if (params i.generics [e.projection]).all known.contains then
        round := round.push (p, e.projection)
    known := known ++ round.toList.map (·.1)
    out := out ++ round
  return out

/-- An implementation's bounds. One with logical members also has, for each
bound on an associated type, its trait's supertraits there: its proofs may
use their laws, so what meets them is part of what meets the implementation
(`core.check.impl.founded.limit`). -/
def instanceBounds (w : World) (i : TraitInstance) : Array TraitApplication := Id.run do
  let written := declarationBounds w (instanceScope i) i.node
  let f := w.files[i.file]!.src
  let members := ((f.child i.node "ItemList").map f.nodes).getD #[]
  unless members.any (f.has · "Logic") do return written
  let model := w.lang.get? "model"
  let mut out := #[]
  let mut todo := written.toList
  repeat
    let b :: rest := todo | break
    todo := rest
    if out.contains b then continue
    out := out.push b
    if let .assoc .. := b.receiver then
      for sup in traitRequirements w b.key do
        if sup.receiver == .param 0 && sup.arguments.isEmpty && some sup.key != model then
          todo := {sup with receiver := b.receiver} :: todo
  return out

def tables (w : World) : Tables := Id.run do
  let mut traits : Std.HashMap String (Array TraitApplication) := {}
  for (k, kind) in w.kinds.toList do
    if kind == "TraitItem" then traits := traits.insert k (traitBounds w k)
  let mut byTrait : Std.HashMap String (Array Nat) := {}
  for j in [:w.instances.size] do
    let key := w.instances[j]!.application.key
    byTrait := byTrait.insert key ((byTrait.getD key #[]).push j)
  return {traits, byTrait,
          bounds := w.instances.map (instanceBounds w),
          fixed := w.instances.map (fixedParameters w)}

/-- The form checks of each implementation, as (file, code, node), and the
traits whose implementations define an associated type against the rule. -/
def check (w : World) (tb : Tables) : Array (Nat × String × Nat) × List String := Id.run do
  let mut out := #[]
  let mut rejected : List String := []
  let mut edges := tb.traits.toList.flatMap fun (src, bs) =>
    bs.toList.map fun b => Proverb.Blanket.Edge.mk src b.key false
  let mut groups := #[]
  for ix in inDependencyOrder w (Array.range w.instances.size) (fun ix => w.instances[ix]!.file) do
    let i := w.instances[ix]!
    let f := w.files[i.file]!.src
    let gs := i.generics
    let head := i.application.receiver :: i.application.arguments.toList
    if head.any (headNamesAssociated w) then
      out := out.push (i.file, "P0236", i.node); continue
    let fixed := tb.fixed[ix]!
    let headParams := params gs head ++ fixed.toList.map (·.1)
    for b in tb.bounds[ix]! do
      let goal := b.receiver :: b.arguments.toList
      if (params gs goal).any (!headParams.contains ·) then
        out := out.push (i.file, "P0236", i.node)
      else unless projectedBound fixed b do
        match step i b.key goal edges with
        | some next => edges := next
        | none => out := out.push (i.file, "P0236", i.node)
    -- a binding `N = U` of a bound names no associated type, and only
    -- parameters the implemented type and trait name
    for e in declarationEqualities w (instanceScope i) i.node do
      if namesAssociated e.value || (params gs [e.value]).any (!headParams.contains ·) then
        out := out.push (i.file, "P0236", e.node)
    let own := (((f.child i.node "ItemList").map f.nodes).getD #[]).filter (f.kind · == "TypeItem")
    let ownNames := own.filterMap fun m => (f.child m "Ident").map f.text
    for m in own do
      let some v := (f.nodes m).find? (fun c => isType (f.kind c)) | continue
      match definitionSteps i fixed edges (readTy w (instanceScope i) v) with
      | some next => edges := next
      | none =>
        out := out.push (i.file, "P0236", v)
        rejected := i.application.key :: rejected
    -- the trait's defaults it takes
    let some (tfi, tdecl, tsc) := traitScope w i.application.key | continue
    let tf := w.files[tfi]!.src
    for d in ((tf.child tdecl "ItemList").map tf.nodes).getD #[] do
      if tf.kind d != "TypeItem" then continue
      let some name := (tf.child d "Ident").map tf.text | continue
      if ownNames.contains name then continue
      let some v := (tf.nodes d).find? (fun c => isType (tf.kind c)) | continue
      match definitionSteps i fixed edges ((readTy w tsc v).subst head.toArray) with
      | some next => edges := next
      | none =>
        out := out.push (i.file, "P0236", i.node)
        rejected := i.application.key :: rejected
    groups := groups.push (i.file, i.node, edges)
  if !Proverb.Blanket.accepts edges then
    -- Disable marked steps before checking bodies in a rejected graph.
    rejected := (edges.filter (·.marked)).map (·.src) ++ rejected
    -- Only failing builds need to locate the first closing declaration.
    for (fi, n, prefixEdges) in groups do
      unless Proverb.Blanket.accepts prefixEdges do
        out := out.push (fi, "P0236", n)
        break
  return (out, rejected)

/-- Record the prerequisite for associated normalization, including when
there were no rejected components. -/
def prepare (w : World) (tb : Tables) : World × Array (Nat × String × Nat) :=
  let (errors, rejected) := check w tb
  ({w with invalidAssociated := some rejected}, errors)

/-- `core.check.trait.acyclic`: the traits a trait requires never lead back
to it (`P0247`), as (file, code, node). -/
def acyclic (w : World) (tb : Tables) : Array (Nat × String × Nat) := Id.run do
  let edges : Std.HashMap String (List String) := tb.traits.fold (init := {}) fun m k bs =>
    m.insert k (bs.toList.map (·.key) |>.filter tb.traits.contains)
  let mut out := #[]
  for (k, _) in w.kinds.toList do
    if !tb.traits.contains k then continue
    let mut seen : Std.HashSet String := {}
    let mut todo := edges.getD k []
    while !todo.isEmpty && !seen.contains k do
      let next := todo.filter (!seen.contains ·)
      seen := next.foldl (·.insert ·) seen
      todo := next.flatMap (edges.getD · [])
    if !seen.contains k then continue
    let some (fi, decl) := w.locate k | continue
    out := out.push (fi, "P0247", (w.files[fi]!.src.child decl "Ident").getD decl)
  return out

/-- Each requirement of an implementation's trait met where the
implementation is declared, by its own bounds or by implementations
(`P0225`), as (file, code, node). -/
def requirements (w : World) (tb : Tables) : Array (Nat × String × Nat) := Id.run do
  let mut out := #[]
  let mut deps := []
  for ix in [:w.instances.size] do
    let i := w.instances[ix]!
    let required := tb.traits.getD i.application.key #[]
    let some (_, tdecl, tsc) := traitScope w i.application.key | continue
    let fixes := traitDeclEqualities w tsc tdecl ++
      (associatedBindings w i.application.key tsc tdecl).flatMap (·.2)
    if required.isEmpty && fixes.isEmpty then continue
    if tsc.generics.size - 1 != i.application.arguments.size then continue
    -- a signature inside the implementation, so its own projections are known
    let s : FnSig := {(default : FnSig) with file := i.file, node := i.node + 1}
    let assumed := assume w tb s tb.bounds[ix]!.toList.reverse #[]
    let head := #[i.application.receiver] ++ i.application.arguments
    let closedHere (j : TraitInstance) (args : Array Ty) : Bool :=
      (j.generics.zip args).all fun (g, a) => !g.closed ||
        (parameterNames a).all fun p => (i.generics[p]?).any (·.closed)
    for r in required do
      if (w.invalidAssociated.getD []).contains r.key then continue
      let (result, st) := (search closedHere w tb s assumed none
        (substApp head r)).run.run {used := some []}
      match result.toOption with
      | some true =>
        for j in st.used.getD [] do
          deps := Proverb.Blanket.Edge.mk (toString ix) (toString j) true :: deps
      | some false => out := out.push (i.file, "P0225", i.node)
      | none => out := out.push (i.file, "P0288", i.node)
    -- what the trait's bounds fix, `trait A: B<N = U>`, holds of the
    -- implemented type: by its implementations or its own bounds
    let own := declarationEqualities w (instanceScope i) i.node
    let fixed (t : Ty) : Ty :=
      let t := directProjection w s 65 t
      ((own.find? (·.projection == t)).map (·.value)).getD t
    for e in fixes do
      if fixed (e.projection.subst head) != fixed (e.value.subst head) then
        out := out.push (i.file, "P0225", i.node)
  unless Proverb.Blanket.accepts deps do
    let ranks := Proverb.Blanket.ranks deps
    if let some e := deps.find? (!·.valid ranks) then
      let i := w.instances[e.src.toNat!]!
      out := out.push (i.file, "P0247", i.node)
  return out

end Founded

/-! ## Recursive logical types (`types.logical.recursive`, RFC 0031, and
`types.group.logical`, RFC 0127)

The declarations that contain each other form a group. A logical struct or
enum mentions itself or a type of its group as the whole type of a field or
of a tuple component, or as an argument of a logical declaration at a
parameter that one uses the same way, always at its own parameters. The
members of a group take the same parameters, and are all logical. -/
namespace Recursive

/-- Where a type sits in a field's type. -/
inductive Place where
  | whole
  /-- an argument of the logical declaration, at that parameter -/
  | argument (of : String) (at_ : Nat)
  /-- inside a function type, a proof, a run-time type's argument, .. -/
  | other

/-- Every parameter and declaration in `t`, with where it sits. -/
partial def places (adts : Std.HashMap String Adt) (place : Place) (t : Ty) : List (Ty × Place) :=
  let all := fun ts => ts.flatMap (places adts .other)
  match t with
  | .param _ => [(t, place)]
  | .tuple ts => ts.flatMap (places adts place)
  | .adt key ts => (t, place) ::
    match adts[key]?, place with
    | none, _ | _, .other => all ts
    | some _, _ => (ts.zip (List.range ts.length)).flatMap fun (a, j) => places adts (.argument key j) a
  | .arrow a b => all [a, b]
  | .assoc _ _ ts => all ts
  | .array e _ | .slice e | .static e | .snap e => all [e]
  -- what a pointer points at is not part of its value
  | _ => []

/-- The types a declaration holds, each with where it is written. -/
def parts (w : World) (a : Adt) : List (Ty × Nat) :=
  let f := w.files[a.file]!.src
  let written := fun list part => ((f.child a.node list).map fun l => (f.nodes l).filter (f.kind · == part)).getD #[]
  let name := fun n => (f.child n "Ident").getD n
  let fields := (written "FieldList" "Field").map name ++ written "TupleFieldList" "TupleField"
  let held := (a.fields.zip fields).toList.map fun (field, n) => (field.ty, n)
  held ++ (a.variants.zip ((written "VariantList" "Variant").map name)).toList.flatMap
    fun ((_, payload), n) => payload.map (·, n)

/-- The declarations a declaration contains (`types.group`), logical or not. -/
def contained (w : World) (adts : Std.HashMap String Adt) (key : String) : List String :=
  match w.adts[key]? with
  | none => []
  | some a => (parts w a).flatMap fun (t, _) => (places adts .whole t).filterMap fun (t, _) =>
    match t with
    | .adt k _ => some k
    | _ => none

/-- Whether `start` is `goal` or contains it, at any depth. -/
def leadsTo (w : World) (adts : Std.HashMap String Adt) (start goal : String) : Bool := Id.run do
  let mut seen : Std.HashSet String := Std.HashSet.ofList [start]
  let mut todo := [start]
  while !todo.isEmpty do
    if todo.contains goal then return true
    let next := (todo.flatMap (contained w adts)).eraseDups.filter (!seen.contains ·)
    seen := seen.insertMany next
    todo := next
  return false

def check (w : World) (skipped : Nat → Bool) : Array (Nat × String × Nat) := Id.run do
  let logical := w.adts.toList.filter fun (_, a) => a.kind != "UnionItem" && hasClass w a.file a.node "Logical"
  let adts := Std.HashMap.ofList logical
  let uses (a : Adt) : List (Ty × Place × Nat) :=
    (parts w a).flatMap fun (t, n) => (places adts .whole t).map fun (t, place) => (t, place, n)
  let held : List (String × Adt × List (Ty × Place × Nat)) := logical.map fun (key, a) => (key, a, uses a)
  -- the parameters each declaration uses only where it may use itself: the
  -- largest such choice, by removing the ones used elsewhere
  let mut usable := Std.HashMap.ofList (logical.map fun (key, a) => (key, a.generics.map fun _ => true))
  let mut changed := true
  while changed do
    changed := false
    for (key, _, uses) in held do
      for (t, place, _) in uses do
        let .param i := t | continue
        let own := (usable[key]?).getD #[]
        let good := match place with
          | .whole => true
          | .argument c j => ((usable[c]?).getD #[])[j]? == some true
          | .other => false
        if !good && own[i]? == some true then
          usable := usable.insert key (own.set! i false)
          changed := true
  let mut out := #[]
  for (key, a, uses) in held do
    if skipped a.file then continue
    let own := (List.range a.generics.size).map Ty.param
    let refused := uses.find? fun ((t : Ty), (place : Place), (_ : Nat)) =>
      match t with
      | .adt k args =>
        let placed := match place with
          | .whole => true
          | .argument c j => ((usable[c]?).getD #[])[j]? == some true
          | .other => false
        let sameParameters := match adts[k]? with
          | some other => other.generics.map (·.kind) == a.generics.map (·.kind)
          -- a run-time type
          | none => false
        !(placed && sameParameters && args == own) && leadsTo w adts k key
      | _ => false
    if let some (_, _, n) := refused then out := out.push (a.file, "P0239", n)
  return out

end Recursive

/-! ## Finite types (`types.decl.finite`, RFC 0045)

A struct, enum or union never holds a value of its own type inline. The
graph of what holds what inline is followed once over the declarations:
a struct or enum holds the arguments for the parameters it holds inline,
and an associated type holds every part of its receiver and arguments and
what each definition of it holds inline. -/
namespace Finite

/-- What a type holds inline: nodes (declarations by key, associated types
as `trait|member`) and parameters. -/
partial def reach (inline : Std.HashMap String (Array Bool)) : Ty → List String × List Nat
  | .param i => ([], [i])
  | .tuple ts => all inline ts
  | .array e _ | .slice e => reach inline e
  | .adt k ts =>
    match inline[k]? with
    | none => ([], [])
    | some held =>
      let (ns, ps) := all inline ((ts.zip held.toList).filterMap fun (t, h) => if h then some t else none)
      (("adt " ++ k) :: ns, ps)
  | .assoc key m ts =>
    let (ns, ps) := all inline ts
    (("assoc " ++ key ++ "|" ++ m) :: ns, ps)
  | _ => ([], [])
where
  all (inline : Std.HashMap String (Array Bool)) (ts : List Ty) : List String × List Nat :=
    ts.foldl (fun (ns, ps) t => let (n, p) := reach inline t; (ns ++ n, ps ++ p)) ([], [])

def adtsOf (w : World) : List Adt :=
  (w.adts.toList.filter fun (_, a) => !hasClass w a.file a.node "Logical").map (·.2)

def partsOf (a : Adt) : List Ty :=
  (a.fields.toList.filter (!·.logical)).map (·.ty) ++ a.variants.toList.flatMap (·.2)

/-- Which parameters each struct, enum or union holds inline, to a fixed
point. -/
def inlineOf (w : World) : Std.HashMap String (Array Bool) := Id.run do
  let adts := adtsOf w
  let mut inline : Std.HashMap String (Array Bool) :=
    adts.foldl (fun m a => m.insert a.key (Array.replicate a.generics.size false)) {}
  let mut changed := true
  while changed do
    changed := false
    for a in adts do
      let held := (partsOf a).flatMap fun t => (reach inline t).2
      let own := inline.getD a.key #[]
      let own' := own.mapIdx fun i h => h || held.contains i
      if own' != own then
        inline := inline.insert a.key own'
        changed := true
  return inline

/-- What binder `i`'s bound fixes `<S as tr>::member` to, in the binders'
own frame. -/
def fixedValue (binders : List Ty) (i : Nat) (key member : String) : Option Ty := do
  let .hidden entries _ ← binders[i]? | none
  entries.findSome? fun
    | .equal (.assoc k m _) v => if k == key && m == member then some v else none
    | _ => none

/-- The first binder of a trait value type that its body holds inline, and
the outermost struct or enum of the body through which it does
(`gen.any.layout`). -/
partial def held (inline : Std.HashMap String (Array Bool)) (binders : List Ty) (t : Ty)
    (depth : Nat) (holder : Option String) (steps : Nat) : Option (Nat × Option String) :=
  if steps > 64 then none else
  let go (t : Ty) (depth : Nat) (holder : Option String) := held inline binders t depth holder (steps + 1)
  match t with
  | .bound d i => if d == depth then some (i, holder) else none
  | .tuple ts => ts.findSome? (go · depth holder)
  | .array e _ | .slice e => go e depth holder
  | .adt k ts => do
    let own ← inline[k]?
    (ts.zip own.toList).findSome? fun (p, h) => if h then go p depth (holder.orElse fun _ => some k) else none
  | .assoc key m ts =>
    -- fixed by the bound: its definition, in the binders' own frame
    let fixed := match ts.head? with
      | some (.bound d i) => if d == depth then fixedValue binders i key m else none
      | _ => none
    match fixed with
    | some v => go v 0 holder
    | none => ts.findSome? (go · depth holder)
  | .any _ b => go b (depth + 1) holder
  | _ => none

/-- `P0254`, as (file, code, node), for each trait value type written whose
body holds a hidden type inline (`gen.any.layout`), where it is first
written. -/
def traitValues (w : World) (skipped : Nat → Bool) : Array (Nat × String × Nat) := Id.run do
  let inline := inlineOf w
  let mut seen : Array Ty := #[]
  let mut out := #[]
  for fi in [:w.files.size] do
    if skipped fi then continue
    let f := w.files[fi]!.src
    for n in [:f.elems.size] do
      let some form := anyFormOf w fi n | continue
      let t := readTy w {file := fi, generics := #[], selfTy := none} n
      let .any binders body := t | continue
      if seen.contains t then continue
      seen := seen.push t
      if (held inline binders body 0 none 0).isSome then out := out.push (fi, "P0254", form)
  return out

/-- `P0248`, as (file, code, node), for each struct, enum or union on a
cycle of what holds what inline. -/
def check (w : World) : Array (Nat × String × Nat) := Id.run do
  let adts := adtsOf w
  let parts := partsOf
  let inline := inlineOf w
  -- what each node holds inline
  let mut edges : Std.HashMap String (List String) := {}
  for a in adts do
    edges := edges.insert ("adt " ++ a.key) ((parts a).flatMap fun t => (reach inline t).1)
  let mut todo := edges.toList.flatMap (·.2) |>.filter (·.startsWith "assoc ")
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if edges.contains n then continue
    let some (key, sep) := (match ((n.drop 6).toString.splitOn "|") with
      | [k, m] => some (k, m)
      | _ => none) | continue
    let mut out : List String := []
    let default : Option (TyScope × Nat × Nat) := do
      let (tfi, tdecl, tsc) ← Founded.traitScope w key
      let tf := w.files[tfi]!.src
      let d ← (((tf.child tdecl "ItemList").map tf.nodes).getD #[]).find? fun d =>
        tf.kind d == "TypeItem" && (tf.child d "Ident").map tf.text == some sep
      let v ← (tf.nodes d).find? (fun c => isType (tf.kind c))
      return (tsc, tfi, v)
    for i in w.instances do
      if i.application.key != key then continue
      let value := (implAssociatedValue w i sep).orElse fun _ =>
        default.map fun (tsc, _, v) =>
          (readTy w tsc v).subst (i.application.receiver :: i.application.arguments.toList).toArray
      if let some v := value then out := out ++ (reach inline v).1
    edges := edges.insert n out
    todo := todo ++ out.filter (fun m => m.startsWith "assoc " && !edges.contains m)
  let mut found := #[]
  for a in adts do
    let start := "adt " ++ a.key
    let mut seen : Std.HashSet String := {}
    let mut next := edges.getD start []
    while !next.isEmpty && !seen.contains start do
      let fresh := next.filter (!seen.contains ·)
      seen := fresh.foldl (·.insert ·) seen
      next := fresh.flatMap (edges.getD · [])
    if seen.contains start then
      found := found.push (a.file, "P0248", (w.files[a.file]!.src.child a.node "Ident").getD a.node)
  return found

end Finite

/-! ## Types that grow (`gen.recursion`)

A struct, enum or union never leads back to itself at ever larger types.
Every parameter of a declaration, and of an implementation that defines an
associated type, is a node. A use of a type in a field, or in such a
definition, gives an edge from each parameter that an argument mentions to
the parameter it is given for; the edge grows when the argument is more
than the parameter or a part of it. A declared type is wrong when one of
its parameters is on a cycle with an edge that grows. -/
namespace Growth
open Proverb.GenericHead (Pattern rename solveObserved)

/-- What a type is asked of: a declaration, or an associated type. -/
structure Use where
  operation : String
  arguments : List Ty
  deriving Inhabited

structure Node where
  operation : String
  /-- the declaration, unless an implementation's definition -/
  adt : Option Adt
  generics : Array Generic
  /-- what the node answers for, in its own parameters -/
  head : List Ty
  uses : List Use
  deriving Inhabited

/-- The declared and associated types that values of a type are made of or
point to. A logical type has no values at run time. -/
partial def usesOf (w : World) : Ty → List Use
  | .adt k ts =>
    match w.adts[k]? with
    | some a =>
      if hasClass w a.file a.node "Logical" then []
      else ts.flatMap (usesOf w) ++ [⟨"adt " ++ k, ts⟩]
    | none => []
  | .assoc key m ts => ts.flatMap (usesOf w) ++ [⟨"assoc " ++ key ++ "|" ++ m, ts⟩]
  | .tuple ts => ts.flatMap (usesOf w)
  | .array e _ | .slice e | .ptr e | .static e | .lent e _ | .entry e _ => usesOf w e
  | .fnPtr ps r _ => (ps ++ [r]).flatMap (usesOf w)
  | .any binders body => (binders ++ [body]).flatMap (usesOf w)
  | .hidden entries _ => entries.flatMap (usesOf w)
  | .equal _ value => usesOf w value
  | _ => []

/-- The next variable that stands for no parameter, and whether an
associated type was met: its value is not known here. -/
abbrev PatternM := StateM (Nat × Bool)

def unconstrained : PatternM Pattern :=
  modifyGet fun (n, unknown) => (.variable n, (n + 1, unknown))

mutual
partial def pattern (w : World) : Ty → PatternM Pattern
  | .param i => return .variable i
  | .assoc .. => do modify fun (n, _) => (n, true); unconstrained
  | .adt k ts => return .node ("adt " ++ k) (← arguments w k ts)
  | .tuple ts => return .node "tuple" (← ts.mapM (pattern w))
  | .array e n => return .node "array" [← pattern w e, ← pattern w n]
  | .number n => return .node s!"number:{n}" []
  | .slice e => return .node "slice" [← pattern w e]
  | .ptr e => return .node "Ptr" [← pattern w e]
  | .static e => return .node "Static" [← pattern w e]
  | .snap e => return .node "Snap" [← pattern w e]
  | .lent e m => return .node s!"lent:{m}" [← pattern w e]
  | .entry e g => return .node s!"entry:{g}" [← pattern w e]
  | .fnPtr ps r ext => return .node s!"fn:{ext}" (← (ps ++ [r]).mapM (pattern w))
  | .any binders body => return .node "any" (← (binders ++ [body]).mapM (pattern w))
  | .hidden entries flags => return .node s!"hidden:{flags}" (← entries.mapM (pattern w))
  | .hiddenValue t => return .node "hidden value" [← pattern w t]
  | .trait key ts => return .node ("trait " ++ key) (← ts.mapM (pattern w))
  | .equal _ value => return .node "equal" [← pattern w value]
  | .bound d i => return .node s!"bound:{d}:{i}" []
  | .int n => return .node n []
  | .float n => return .node s!"f{n}" []
  | .bool => return .node "bool" []
  | .char => return .node "char" []
  | .str => return .node "str" []
  | .never => return .node "!" []
  | _ => return .node "logical" []

/-- A declared type's arguments. A logical one is no part of its layout. -/
partial def arguments (w : World) (key : String) (ts : List Ty) : PatternM (List Pattern) :=
  let generics := (w.adts[key]?.map (·.generics)).getD #[]
  ts.zipIdx.mapM fun (t, i) =>
    if (generics[i]?).any (·.kind == .logical) then return .node "index" [] else pattern w t
end

def nodesOf (w : World) : List Node :=
  let declared := (Finite.adtsOf w).map fun a => {
    operation := "adt " ++ a.key, adt := some a, generics := a.generics
    head := (List.range a.generics.size).map .param
    uses := (Finite.partsOf a).flatMap (usesOf w) }
  let defined := w.instances.toList.flatMap fun i => Id.run do
    let key := i.application.key
    let some (fi, decl, sc) := Founded.traitScope w key | return []
    let f := w.files[fi]!.src
    let head := i.application.receiver :: i.application.arguments.toList
    let mut out := []
    for d in ((f.child decl "ItemList").map f.nodes).getD #[] do
      if f.kind d != "TypeItem" then continue
      let some name := (f.child d "Ident").map f.text | continue
      let default := (f.nodes d).find? fun c => isType (f.kind c)
      let value := (implAssociatedValue w i name).orElse fun _ =>
        default.map fun v => (readTy w sc v).subst head.toArray
      if let some v := value then
        out := out ++ [{ operation := "assoc " ++ key ++ "|" ++ name, adt := none
                         generics := i.generics, head, uses := usesOf w v }]
    return out
  declared ++ defined

/-- A flow from a parameter of one node to one of another, both by node and
position, and whether it grows. -/
structure Flow where
  source : Nat × Nat
  target : Nat × Nat
  grows : Bool

partial def variables : Pattern → List Nat
  | .variable n => [n]
  | .node _ ps => ps.flatMap variables

partial def contains (part whole : Pattern) : Bool :=
  part == whole || match whole with
  | .variable _ => false
  | .node _ ps => ps.any (contains part)

def flows (w : World) (from_ to : Nat × Node) (u : Use) : List Flow := Id.run do
  let (i, a) := from_
  let (j, b) := to
  if u.arguments.length != b.head.length then return []
  let given := match b.adt with
    | some d => arguments w d.key u.arguments
    | none => u.arguments.mapM (pattern w)
  let (actual, _, unknownActual) := given.run (a.generics.size, false)
  let (formal, _, unknownFormal) := (b.head.mapM (pattern w)).run (b.generics.size, false)
  let caller := (List.range a.generics.size).map fun n => rename 0 (.variable n)
  let callee := (List.range b.generics.size).map fun n => rename 1 (.variable n)
  let some observed := solveObserved ((actual.map (rename 0)).zip (formal.map (rename 1))) (caller ++ callee)
    | return []
  let caller := (observed.take a.generics.size).zipIdx
  let callee := (observed.drop a.generics.size).zipIdx
  return caller.flatMap fun (x, m) => callee.filterMap fun (y, n) =>
    let edge (grows : Bool) : Option Flow := some ⟨(i, m), (j, n), grows⟩
    if unknownActual || unknownFormal then edge true
    else if contains y x then edge false
    else if (variables x).any (variables y).contains then edge true
    else none

/-- `P0237`, as (file, code, node), for each struct, enum or union with a
parameter on a cycle that grows. -/
def check (w : World) : Array (Nat × String × Nat) := Id.run do
  let nodes := (nodesOf w).zipIdx.map fun (n, i) => (i, n)
  let answers : Std.HashMap String (List (Nat × Node)) :=
    nodes.foldl (fun m (i, n) => m.insert n.operation (m.getD n.operation [] ++ [(i, n)])) {}
  let all := nodes.flatMap fun a => a.2.uses.flatMap fun u =>
    (answers.getD u.operation []).flatMap fun b => flows w a b u
  let growing := all.filter (·.grows)
  let next : Std.HashMap (Nat × Nat) (List (Nat × Nat)) :=
    all.foldl (fun m e => m.insert e.source (e.target :: m.getD e.source [])) {}
  let reach (start : Nat × Nat) : Std.HashSet (Nat × Nat) := Id.run do
    let mut seen : Std.HashSet (Nat × Nat) := ({} : Std.HashSet (Nat × Nat)).insert start
    let mut todo := [start]
    while !todo.isEmpty do
      let fresh := ((todo.flatMap (next.getD · [])).filter (!seen.contains ·)).eraseDups
      seen := fresh.foldl (·.insert ·) seen
      todo := fresh
    return seen
  let after := growing.map fun e => (e, reach e.target)
  let mut found := #[]
  for (i, n) in nodes do
    let some a := n.adt | continue
    let bad := (List.range a.generics.size).any fun m =>
      after.any fun (e, seen) => seen.contains (i, m) && (reach (i, m)).contains e.source
    if bad then found := found.push (a.file, "P0237", (w.files[a.file]!.src.child a.node "Ident").getD a.node)
  return found

end Growth

/-- Check the declared interface even if no use ever selects the
implementation. A method can inherit a body and an associated type can
inherit a value. An explicit type declaration must give its own value.
An example's `..` stands for declarations omitted from its item list. -/
def missingMember (traitFile : SFile) (decl : Nat) (file : SFile) (items : Nat) : Bool := Id.run do
  if file.has items "Elided" then return false
  let some required := traitFile.child decl "ItemList" | return false
  let supplied := file.nodes items
  let value (f : SFile) (d : Nat) := (f.nodes d).any fun c => isType (f.kind c)
  for d in traitFile.nodes required do
    let k := traitFile.kind d
    if k != "TypeItem" && k != "FnItem" then continue
    let some name := (traitFile.child d "Ident").map traitFile.text | continue
    let own := supplied.find? fun m =>
      file.kind m == k && (file.child m "Ident").map file.text == some name
    if k == "FnItem" then
      if own.isNone && !traitFile.has d "Block" then return true
    else if !(own.map (value file)).getD (value traitFile d) then return true
  return false

/-- Whether two propositions, one an implementation member's and one its
trait's, differ in their fixed structure: a parameter, a literal, an
operator or the shape around them. Conversion could compute arithmetic, so
the difference is found before it (`gen.trait.contract.restate`). Calls,
projections and openings need the instantiated witness: not compared here.
A part not compared does not excuse a difference in a sibling. -/
partial def propositionDifference (w : World) (own declared : FnSig) (a b : Nat) : Bool :=
  let fa := w.files[own.file]!
  let fb := w.files[declared.file]!
  let rec inner (f : SFile) (n : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => n
    | k + 1 =>
      if f.kind n == "ProofType" || f.kind n == "ParenExpr" then
        match (f.nodes n)[0]? with
        | some e => inner f e k
        | none => n
      else n
  let param (s : FnSig) (tf : TFile) (n : Nat) : Option Nat := do
    let tok ← (segments tf.src n).1.back?
    let .loc d _ ← tf.names[tok]? | none
    s.params.findIdx? (·.decl == d)
  let fixed (s : FnSig) (tf : TFile) (n : Nat) : Bool :=
    match tf.src.kind n with
    | "PathExpr" => (param s tf n).isSome
    | "BinExpr" | "PrefixExpr" | "ChainExpr" | "Lit" => true
    | _ => false
  let value (tf : TFile) (n : Nat) : Option (String × Nat) := do
    let tok ← (tf.src.children n)[0]?
    match tf.src.kind tok with
    | "Int" =>
      let digits := (tf.src.text tok).toList.filter (· != '_') |>.takeWhile Char.isDigit
      let v ← (String.ofList digits).toNat?
      some ("Int", v)
    | "True" | "False" => some (tf.src.kind tok, 0)
    | _ => none
  let a := inner fa.src a fa.src.elems.size
  let b := inner fb.src b fb.src.elems.size
  if fa.src.kind a != fb.src.kind b then fixed own fa a && fixed declared fb b
  else match fa.src.kind a with
    | "PathExpr" => match param own fa a, param declared fb b with
      | some i, some j => i != j
      | _, _ => false
    | "Lit" => match value fa a, value fb b with
      | some x, some y => x != y
      | _, _ => false
    | "BinExpr" | "PrefixExpr" | "ChainExpr" =>
      let xs := fa.src.children a
      let ys := fb.src.children b
      xs.size != ys.size || (xs.zip ys).any fun (x, y) =>
        if fa.src.isToken x || fb.src.isToken y then fa.src.kind x != fb.src.kind y
        else propositionDifference w own declared x y
    | _ => false

/-- Where an implementation member's propositions differ from its trait's,
in a proof parameter, the proof result or an entry of `needs` or `gives`:
the first such node. -/
def contractDifference (w : World) (own declared : FnSig) : Option Nat := Id.run do
  let fa := w.files[own.file]!.src
  let fb := w.files[declared.file]!.src
  let proofs (f : SFile) (n : Nat) : Array (Option Nat) :=
    ((f.child n "Params").map f.nodes).getD #[] |>.filter (fun p =>
      f.kind p != "SelfParam" && (f.child p "Ident").isSome) |>.map (proofAnnotation f)
  for (p, q) in (proofs fa own.node).zip (proofs fb declared.node) do
    if let (some i, some j) := (p, q) then
      if propositionDifference w own declared i j then
        -- the compiler points at the parameter
        return some (((fa.child own.node "Params").bind fun ps =>
          (fa.nodes ps).find? (fun c => proofAnnotation fa c == some i)).getD i)
  let ret (f : SFile) (n : Nat) := (f.child n "Ret").bind (proofAnnotation f)
  if let (some p, some q) := (ret fa own.node, ret fb declared.node) then
    if propositionDifference w own declared p q then return some p
  for k in ["Needs", "Gives"] do
    let entries (f : SFile) (n : Nat) :=
      ((f.child n k).map fun c => (f.nodes c).filter (f.kind · == "ContractItem")).getD #[]
    for (p, q) in (entries fa own.node).zip (entries fb declared.node) do
      if let (some m, some n) := (proofAnnotation fa p, proofAnnotation fb q) then
        if propositionDifference w own declared m n then return some m
  return none

/-- The classes that the bounds of a type parameter ask for, and `Discard`
and `Send` unless the last bound that says so takes them back with `?`. -/
def askedClasses (tf : TFile) (g : Generic) : List String :=
  let written := g.boundNodes.toList.filterMap fun b => do
    let tok ← (segments tf.src (← tf.src.child b "PathType")).1.back?
    match tf.names[tok]? with
    | some (.builtin _ name) | some (.planned _ name) => some (name, tf.src.has b "Question")
    | _ => none
  ["Copy", "Logical", "Literal", "Closed", "Discard", "Send"].filter fun c =>
    match (written.filter (·.1 == c)).getLast? with
    | some (_, taken) => !taken
    | none => c == "Discard" || c == "Send"

/-- The types that the `where` clause of a declaration asks to be `Copy`,
without those that are parameters themselves (`askedClasses`). -/
def copyConditions (w : World) (sc : TyScope) (decl : Nat) : Array Ty := Id.run do
  let tf := w.files[sc.file]!
  let f := tf.src
  let mut out := #[]
  for p in ((f.child decl "WhereClause").map f.nodes).getD #[] do
    if f.kind p != "WherePred" then continue
    let some r := (f.nodes p).find? (fun c => isType (f.kind c)) | continue
    let asks := (((f.child p "Bounds").map f.nodes).getD #[]).any fun b =>
      ((f.child b "PathType").bind fun t => (segments f t).1.back?).any fun tok =>
        match tf.names[tok]? with
        | some (.builtin _ "Copy") | some (.planned _ "Copy") => true
        | _ => false
    let t := readTy w sc r
    if asks && !(t matches .param _) then out := out.push t
  return out

/-- Where the bounds of an implementation's method differ from those that
its trait declares (`gen.trait.contract`): a class or a bound of a parameter
on one side only, or one that the method adds on another type. The method may
leave out a condition of the trait on a type that the implementation fixes
(`where Self::Item: Ord`). The answer is a parameter, or the whole method. -/
def boundDifference (w : World) (i : TraitInstance) (own declared : FnSig)
    (same : Ty → Ty → Bool) (traitCount : Nat) (args : Array Ty) : Option (Option Generic) := Id.run do
  let tf := w.files[own.file]!
  let count := i.generics.size
  for (a, b) in (own.generics.extract count own.generics.size).zip
      (declared.generics.extract traitCount declared.generics.size) do
    if a.kind == .type && askedClasses tf a != askedClasses w.files[declared.file]! b then
      return some (some a)
  for (a, b) in own.generics.zip i.generics do
    if a.kind == .type && askedClasses tf a != askedClasses tf b then return some none
  let sc : TyScope := {file := own.file, generics := own.generics, selfTy := own.owner,
                       traitContext := own.traitContext}
  let outer := {sc with generics := i.generics}
  let theirs : TyScope := {file := declared.file, generics := declared.generics,
                           selfTy := some (.param 0), traitContext := declared.traitContext}
  let onOwn (t : Ty) := (parameterNames (t.subst args)).any (count ≤ ·)
  -- each condition as the type it is on, what it asks, and its types
  let conditions (sc : TyScope) (decl : Nat) : Array (Ty × String × List Ty) :=
    (declarationBounds w sc decl).map (fun b => (b.receiver, b.key, b.arguments.toList)) ++
    (declarationEqualities w sc decl).map (fun e => (e.projection, "=", [e.value])) ++
    (copyConditions w sc decl).map (fun t => (t, "Copy", []))
  let implied := conditions outer i.node
  let ours := (conditions sc own.node).filter (!implied.contains ·)
  let asked := conditions theirs declared.node
  let agree (a b : Ty × String × List Ty) :=
    a.2.1 == b.2.1 && same a.1 b.1 && a.2.2.length == b.2.2.length &&
      (a.2.2.zip b.2.2).all fun (t, u) => same t u
  let at_ (t : Ty) : Option Generic := match t with
    | .param k => if count ≤ k then own.generics[k]? else none
    | _ => none
  for a in ours do
    unless asked.any (agree a) do return some (at_ a.1)
  for b in asked do
    if onOwn b.1 && !ours.any (agree · b) then return some (at_ (b.1.subst args))
  return none

/-- An implementation's members against their trait's declarations
(`gen.trait.contract`): own parameters of the same kinds and bounds, the same
receiver, parameters and result, modes and types, with `Self` and the
trait's parameters in place, the member's own renamed in order, and the
projections of exactly known implementations taken. The first difference
of each member, as (file, code, node). -/
def memberErrors (w : World) (tb : Founded.Tables)
    (instances : Array TraitInstance := w.instances) (methods : Array FnSig := w.fns) :
    Array (Nat × String × Nat) := Id.run do
  let mut out := #[]
  for i in instances do
    let key := i.application.key
    let some (tfi, tdecl) := w.locate key | continue
    let traitGenerics := genericsIn w.files[tfi]!.src tdecl
    if traitGenerics.any (·.kind != .type) || i.application.arguments.size != traitGenerics.size then continue
    let declaredFns := ((w.traitMembers[key]?).getD #[]).map (w.fns[·]!)
    let f := w.files[i.file]!.src
    let some items := f.child i.node "ItemList" | continue
    -- what a derived `drop` borrows is worked out from the parts of the type
    let derived := w.lang.get? "drop" == some key && match i.application.receiver with
      | .adt owner _ => (w.adts[owner]?).any fun a => derivesDrop w a.file a.node
      | _ => false
    if !derived && missingMember w.files[tfi]!.src tdecl f items then
      out := out.push (i.file, "P0225", i.node)
    for m in f.nodes items do
      if f.kind m != "FnItem" then continue
      let some own := methods.find? (fun s => s.file == i.file && s.node == m) | continue
      let some declared := declaredFns.find? (·.name == own.name) | continue
      let nameAt := (f.child m "Ident").getD m
      if own.logic != declared.logic then
        out := out.push (i.file, "P0200", nameAt); continue
      -- `open` is part of the signature, and the trait decides it
      -- (`logic.fn.open`)
      if own.isOpen != declared.isOpen then
        out := out.push (i.file, "P0258", nameAt); continue
      let implCount := i.generics.size
      let ownGenerics := own.generics.extract implCount own.generics.size
      let declaredGenerics := declared.generics.extract (1 + traitGenerics.size) declared.generics.size
      if ownGenerics.map (·.kind) != declaredGenerics.map (·.kind) then
        out := out.push (i.file, "P0201", nameAt); continue
      let args := #[i.application.receiver] ++ i.application.arguments ++
        (Array.range ownGenerics.size).map (fun j => Ty.param (implCount + j))
      -- A supertrait can supply an associated type through a separate
      -- generic implementation. Instantiate its definition under the
      -- same bounds as the member being checked.
      let sc : TyScope := {file := own.file, generics := own.generics,
                           selfTy := own.owner, traitContext := own.traitContext}
      let project := selectedProjections (Founded.project w tb sc own own.bounds)
      let same (a b : Ty) : Bool :=
        let a := directProjection w own 65 a
        let b := directProjection w own 65 (b.subst args)
        let b := if a != b then equalitiesApplied own.equalities (project b) else b
        a == b || unclearTy a || unclearTy b
      if let some g := boundDifference w i own declared same (1 + traitGenerics.size) args then
        out := out.push (i.file, "P0200", (g.map (·.decl)).getD nameAt); continue
      match own.receiver, declared.receiver with
      | some (a, _), some (b, _) =>
        if a != b then out := out.push (i.file, "P0202", nameAt); continue
      | some _, none | none, some _ => out := out.push (i.file, "P0201", nameAt); continue
      | none, none => pure ()
      -- Where bare self is allowed, Self is its own model.
      let receiverType (s : FnSig) (t : Ty) : Option Ty := do
        if let some r := s.writtenReceiver then return r
        guard s.logic
        let key ← w.lang.get? "model"
        return .assoc key (← modelMember w key) [t]
      if let (some a, some b) := (receiverType own i.application.receiver, receiverType declared (.param 0)) then
        if !same a b then out := out.push (i.file, "P0200", nameAt); continue
      if own.params.size != declared.params.size then
        out := out.push (i.file, "P0201", nameAt); continue
      -- where each parameter's type is written, as the parameters are read
      let typeNodes := ((f.child m "Params").map f.nodes).getD #[] |>.filterMap fun p =>
        if f.kind p == "SelfParam" || (f.child p "Ident").isNone then none
        else (f.nodes p).find? (fun c => isType (f.kind c))
      let mut found := false
      for j in [:own.params.size] do
        let (a, b) := (own.params[j]!, declared.params[j]!)
        let pos := (typeNodes[j]?).getD nameAt
        if a.mode != b.mode then out := out.push (i.file, "P0202", pos); found := true; break
        if !same a.ty b.ty then out := out.push (i.file, "P0200", pos); found := true; break
      if found then continue
      let retAt := ((f.child m "Ret").bind fun r => (f.nodes r)[0]?).getD nameAt
      if own.retMode != declared.retMode || own.retPlaces != declared.retPlaces then out := out.push (i.file, "P0202", retAt); continue
      if !same own.ret declared.ret then out := out.push (i.file, "P0200", retAt); continue
      if let some at_ := contractDifference w own declared then out := out.push (i.file, "P0200", at_)
  return out

/-- Quoted methods must supply evidence before the first use. Check
only the presence of a proof here. Its proposition is checked after
placement, in the context of the actual receiver. -/
private def missingEvidence (f : SFile) (method : Nat) (st : BSt) : Option Nat := Id.run do
  unless (contractItems f method "Gives").any (fun e => (proofAnnotation f e).isSome) do
    return none
  if st.escapingTry.isSome then return st.escapingTry
  let some block := f.child method "Block" | return none
  let types := Std.HashMap.ofList st.exprs.toList
  let missing := fun e => (valueExits f e).find? fun v =>
    !entriesAfterValue f v && types[v]? != some .never && f.kind v != "ReturnExpr"
  for n in [block:f.elems[block]!.next] do
    if f.kind n == "ReturnExpr" && types.contains n then
      let some value := (f.nodes n)[0]? | return some n
      if let some pos := missing value then return some pos
    if f.kind n == "Hole" && types[n]? == some .proof then return some n
  return missing block

/-- Validate an output using the normal implementation comparison.
The proposed methods and instance are inputs to comparison only. They
never enter the producer's world, including while checking a sibling. -/
private def checkImplementation (w : World) (tb : Founded.Tables) (s : FnSig)
    (output : TraitApplication) (node : Nat) (captures : Std.HashMap Nat Ty) : Except String BSt := do
  let f := w.files[s.file]!.src
  let reject := fun pos => ({ errors := #[("P0271", f.line pos)] } : BSt)
  let some list := f.child node "ItemList" | return reject node
  if f.has list "Elided" then return reject node
  let some (fi, decl) := w.locate output.key | return reject node
  let tf := w.files[fi]!.src
  let some required := tf.child decl "ItemList" | return reject node
  if !((genericsOf w fi decl).isEmpty) || (tf.nodes required).any (tf.kind · != "FnItem") then
    throw "implementation templates with trait parameters or associated items"
  let declared := ((w.traitMembers[output.key]?).getD #[]).map (w.fns[·]!)
  let count := fun (src : SFile) m =>
    ((src.child m "Gives").map fun c => ((src.nodes c).filter (src.kind · == "ContractItem")).size).getD 0
  let mut methods : Array FnSig := #[]
  for m in f.nodes list do
    if f.kind m != "FnItem" || !f.has m "Block" || f.has m "Vis" then return reject m
    let own := collectFn w s.file m s.generics (some output.receiver) (some output)
    if let some params := f.child m "Params" then
      for p in f.nodes params do
        let some hole := f.child p "Splice" | continue
        let some (.adt key [ty]) := captures[hole]? | return reject hole
        let target := if f.kind p == "SelfParam" then some output.receiver
          else (own.params.find? (·.decl == hole)).map (·.ty)
        unless w.lang["macros.var"]? == some key && target == some ty do return reject hole
    let some template := declared.find? (·.name == own.name) | return reject m
    if methods.any (·.name == own.name) || count tf template.node != count f m then return reject m
    if template.generics.size != 1 || tf.has template.node "WhereClause" ||
        tf.has template.node "Needs" || f.has m "Needs" || f.has m "WhereClause" then
      throw "generated method has unsupported bounds or preconditions"
    methods := methods.push { own with
      implementsTrait := true, implementedTrait := some output.key
      bounds := own.bounds ++ traitRequirements w output.key }
  let candidate : TraitInstance := { generics := s.generics, application := output, file := s.file, node }
  if !(memberErrors w tb #[candidate] methods).isEmpty then return reject node
  let mut result : BSt := {}
  for method in methods do
    let some body := checkBody w tb method captures | return reject method.node
    let checked ← body
    if checked.errors.isEmpty then
      if let some pos := missingEvidence f method.node checked then
        result := { result with errors := result.errors.push ("P0271", f.line pos) }
    result := { result with errors := result.errors ++ checked.errors
                            warnings := result.warnings ++ checked.warnings
                            exprs := result.exprs ++ checked.exprs
                            quotedMethods := result.quotedMethods.push
                              ⟨s.file, method.node, checked.calls, checked.selections, checked.actuals⟩ }
  return result

/-- Check every template in the declaration, including inactive branches.
A declaration's local binders never enter the guest's local environment. -/
def checkFn (w : World) (tb : Founded.Tables) (s : FnSig) : Option (Except String BSt) := do
  let body ← checkBody w tb s
  let some output := s.outputTrait | return body
  let .ok st := body | return body
  unless st.errors.isEmpty do return body
  let f := w.files[s.file]!.src
  let mut result := st
  for (n, _) in st.exprs do
    unless f.kind n == "TemplateExpr" do continue
    let some node := f.child n "ImplItem" | continue
    if st.captures.toList.any (fun entry => unclearTy entry.2) then
      return .error "unresolved implementation splice operand"
    match checkImplementation w tb s output node st.captures with
    | .error why => return .error why
    | .ok checked =>
      result := { result with errors := result.errors ++ checked.errors
                              warnings := result.warnings ++ checked.warnings
                              exprs := result.exprs ++ checked.exprs
                              quotedMethods := result.quotedMethods ++ checked.quotedMethods }
  return .ok result

/-- What a function's bounds say of the associated types of their traits:
with `trait Whole { type Item; type Part: Source<Item = Self::Item>; }` a
bound `W: Whole` also brings `W::Part: Source<Item = W::Item>`, as if it were
written in a `where` clause. A member of a trait or of its implementation has
this for its own type parameters alone, since an implementation's bound can't
fix something to an associated type (`core.check.impl.founded`). No trait is
followed inside itself: `type Child: Node<Item = Self::Item>` in `Node` has
no end. A bound on an associated type that is fixed to another type isn't
brought, since it would fix something of one type under two names. -/
def impliedBindings (w : World) (tb : Founded.Tables) : World := Id.run do
  let mut of : Std.HashMap String (Nat × Array (TraitApplication × Array Equality)) := {}
  for (k, _) in tb.traits.toList do
    let some (_, decl, sc) := Founded.traitScope w k | continue
    of := of.insert k (sc.generics.size - 1, associatedBindings w k sc decl)
  if of.toList.all (·.2.2.all (·.2.isEmpty)) then return w
  let fns := w.fns.map fun s => Id.run do
    if s.logic then return s
    -- how many of its type parameters are the trait's or the implementation's
    let outer := if s.traitOwner.isSome then
        (s.traitContext.map (·.arguments.size + 1)).getD s.generics.size
      else if s.implementsTrait then
        let f := w.files[s.file]!.src
        ((w.instances.find? fun i =>
          i.file == s.file && i.node < s.node && s.node < f.elems[i.node]!.next).map
            (·.generics.size)).getD s.generics.size
      else 0
    let inner (b : TraitApplication) : Bool := match b.receiver with
      | .param i => i >= outer
      | _ => true
    let mut todo := (s.bounds.filter inner).toList.reverse.map fun b => (b, ([] : List String))
    let mut bounds := s.bounds
    let mut own := s.equalities
    while true do
      let (b, path) :: rest := todo | break
      todo := rest
      let some (arity, members) := of[b.key]? | continue
      if path.contains b.key || arity != b.arguments.size then continue
      let path := b.key :: path
      let head := #[b.receiver] ++ b.arguments
      let mut more := (tb.traits.getD b.key #[]).toList.map (Founded.substApp head)
      for (m, eqs) in members do
        let m := Founded.substApp head m
        if own.any (·.projection == m.receiver) then continue
        if !eqs.isEmpty && !bounds.contains m then bounds := bounds.push m
        for e in eqs do
          let e := {e with projection := e.projection.subst head, value := e.value.subst head}
          if !own.any (·.projection == e.projection) then own := own.push e
        more := more ++ [m]
      todo := more.reverse.map (·, path) ++ todo
    return {s with bounds, equalities := own}
  return {w with fns}

/-- What each function's bounds fix through their traits: a bound
`W: Words` with `trait Words: Source<Item = u32>` fixes `<W as Source>::Item`
in the function too, through every supertrait in turn. -/
def impliedEqualities (w : World) (tb : Founded.Tables) : World := Id.run do
  let mut traitEqs : Std.HashMap String (Nat × Array Equality) := {}
  for (k, _) in tb.traits.toList do
    let some (_, decl, sc) := Founded.traitScope w k | continue
    traitEqs := traitEqs.insert k (sc.generics.size - 1, traitDeclEqualities w sc decl)
  if traitEqs.toList.all (·.2.2.isEmpty) then return w
  let fns := w.fns.map fun s => Id.run do
    let mut todo := s.bounds.toList.reverse
    let mut seen : Array TraitApplication := #[]
    let mut own := s.equalities
    while true do
      let b :: rest := todo | break
      todo := rest
      if seen.contains b || seen.size > 256 then continue
      seen := seen.push b
      let some (arity, eqs) := traitEqs[b.key]? | continue
      if arity != b.arguments.size then continue
      let head := #[b.receiver] ++ b.arguments
      for e in eqs do
        let e := {e with projection := e.projection.subst head, value := e.value.subst head}
        if !own.any (·.projection == e.projection) then own := own.push e
      let more := (tb.traits.getD b.key #[]).toList.map (Founded.substApp head)
      todo := more.reverse ++ todo
    return {s with equalities := own}
  return {w with fns}

/-- Visit written applications before an enclosing model or snapshot can
erase the nominal head. An unsupported query gives no negative evidence. -/
private partial def checkWrittenApplications (w : World) (sc : TyScope)
    (declared : Array TraitApplication) (n : Nat) : StateM (List Ty) Bool := do
  let f := w.files[sc.file]!.src
  let mut failed := false
  for c in f.nodes n do
    if isType (f.kind c) || ["PathSeg", "GenericArgs"].contains (f.kind c) then
      if ← checkWrittenApplications w sc declared c then failed := true
  if failed || f.kind n != "PathType" then return failed
  let t := readTy w sc n
  if let .static target := t then
    return Queries.literalType w (Queries.literalParams w sc) target == some false
  let .adt key args := t | return false
  let some a := w.adts[key]? | return false
  if args.isEmpty || (← get).contains t then return false
  modify (t :: ·)
  if (a.generics.zip args.toArray).any (fun (g, arg) => g.closed &&
      (parameterNames arg).any fun p => !(sc.generics[p]?).any (·.closed)) then return true
  return (Queries.nominalRequirements w sc declared a args.toArray) matches .ok (some _)

/-- Each logical argument of a struct or enum type written in `n` has the
type its parameter declares, at the type's other arguments
(`types.param.index`): checked where the argument is a name of the scope
whose type `found` gives, or a numeral. The lines of the mismatches. -/
partial def logicalArgErrors (w : World) (sc : TyScope) (found : String → Option Ty)
    (n : Nat) : Array Nat := Id.run do
  let tf := w.files[sc.file]!
  let f := tf.src
  let mut out := #[]
  for c in f.nodes n do
    if isType (f.kind c) || ["PathSeg", "GenericArgs"].contains (f.kind c) then
      out := out ++ logicalArgErrors w sc found c
  if f.kind n != "PathType" then return out
  let (segs, gargs) := segments f n
  let some (.item key) := (segs.back?.bind (tf.names[·]?)) | return out
  let some a := w.adts[key]? | return out
  let args := argNodes f gargs
  if args.size != a.generics.size then return out
  let actuals := args.toList.map (readTy w sc ·)
  let declSc : TyScope := { file := a.file, generics := a.generics, selfTy := none }
  for i in [:a.generics.size] do
    let some declared := logicalParamTy w declSc a.generics[i]! | continue
    let expected := declared.subst actuals.toArray
    let arg := args[i]!
    let numeric := match expected with | .nat | .int _ | .logicInt => true | _ => false
    let got : Option Ty :=
      if f.kind arg == "Lit" then (if numeric then none else some .nat)
      else if f.kind arg == "PathType" && (f.nodes arg).size == 1 && (f.child arg "ValueArgs").isNone then
        ((segments f arg).1.back?).bind fun tok => found (f.text tok)
      else none
    let some got := got | continue
    if got == expected || expected == .unknown || expected == .error then continue
    out := out.push (f.line n)
  return out

/-- Only parts stored by value need their own layout. In particular
a pointer to the owner does not make a cycle. -/
private partial def needsLayout (w : World) (owner : String) (busy : List String) (t : Ty) :
    Bool := Id.run do
  match t with
  | .tuple ts => return ts.any (needsLayout w owner busy)
  | .array ty _ => return needsLayout w owner busy ty
  | .adt key args =>
    if key == owner then return true
    if busy.contains key || erasedField w t then return false
    let some a := w.adts[key]? | return false
    let part := fun (ty : Ty) => needsLayout w owner (key :: busy) (ty.subst args.toArray)
    return a.fields.any (fun f => !f.logical && part f.ty) ||
      a.variants.any (fun v => v.2.any part)
  | _ => return false

/-- An alignment may name a constant, which can name another constant.
Follow the resolved names to layout queries on the declaration itself. -/
private partial def selfAlignment (w : World) (owner : String) (fi n : Nat)
    (busy : List String := []) : Bool := Id.run do
  let tf := w.files[fi]!
  let f := tf.src
  let named := fun t => (segments f t).1.back?.bind (tf.names[·]?)
  let sc : TyScope := { file := fi, generics := #[], selfTy := none }
  let own := fun t => needsLayout w owner [] (readTy w sc t)
  if f.kind n == "OffsetExpr" then return (f.nodes n)[0]?.any own
  if f.kind n == "PathExpr" || f.kind n == "PathType" then
    if let some (.item key) := named n then
      if ["mem.size_of", "mem.align_of", "layout.size", "layout.align", "layout.count", "layout.log", "layout.fits"].any
          (fun tag => w.lang.get? tag == some key) then
        return (argNodes f (segments f n).2)[0]?.any own
      if w.kinds[key]? == some "ConstItem" && !busy.contains key then
        let some (gi, decl) := w.locate key | return false
        let g := w.files[gi]!.src
        let some v := ((g.children decl).toList.dropWhile (g.kind · != "Eq")).find?
          (fun c => !g.isToken c) | return false
        return selfAlignment w owner gi v (key :: busy)
  return (f.nodes n).any (fun c => selfAlignment w owner fi c busy)


/-- Number the variants before truncating to the tag width. In particular
the successor of the largest signed or unsigned value is an error. -/
def tagErrors (w : World) (a : Adt) : Array (String × Nat) := Id.run do
  if a.kind != "EnumItem" && a.kind != "UnionItem" then return #[]
  let f := w.files[a.file]!.src
  let repr := ((f.nodes a.node).filter (f.kind · == "Attr")).findSome? fun n => do
    let names := ((f.children n).filter (f.kind · == "Ident")).map f.text
    guard (names[0]? == some "repr")
    let t ← names.back?
    return (n, names[1]? == some "C", t)
  let mut out := #[]
  if let some (n, c, _) := repr then
    let payload := a.variants.anyM fun v => v.2.anyM (reprBytes w)
    if hasClass w a.file a.node "Logical" || (a.kind == "EnumItem" &&
        (a.variants.isEmpty || hasClass w a.file a.node "Phantom" ||
          (!c && payload.run' {}))) then
      out := out.push ("P0296", f.line n)
  let mut used : List Int := []
  let mut next : Int := 0
  for v in ((f.child a.node "VariantList").map f.nodes).getD #[] do
    if f.kind v != "Variant" then continue
    let written := f.child v "Int"
    let err := ("P0342", f.line (written.getD v))
    let some (_, _, t) := repr | if written.isSome then return out.push err else continue
    if a.kind == "UnionItem" then
      if written.isSome then return out.push err
      continue
    if let some n := written then
      let some mag := intValue (f.text n) | return out.push err
      if (suffix (f.text n)).any (· != t) then return out.push err
      next := if f.has v "Minus" then -Int.ofNat mag else Int.ofNat mag
    if used.contains next || !literalFits t next.natAbs (decide (next < 0)) w.pointerBits then
      return out.push err
    used := next :: used
    next := next + 1
  return out

/-- The standard library's byte classes. A trait with the same spelling
in another module has no special standing. -/
private def byteClasses := ["bytes.into", "bytes.try", "bytes.from", "bytes.zero"]

private def byteDerives (w : World) (a : Adt) : Array (String × Nat) := Id.run do
  let (fi,n) := w.structSpecs.getD (a.file,a.node) (a.file,a.node)
  let tf := w.files[fi]!
  let f := tf.src
  let some bs := f.child n "Bounds" | return #[]
  let mut out := #[]
  for b in f.nodes bs do
    let some path := f.child b "PathType" | continue
    let some name := (segments f path).1.back? | continue
    let some (.item id) := tf.names[name]? | continue
    let some c := byteClasses.find? (w.lang.get? · == some id) | continue
    out := out.push (c,b)
  return out

private def impliesByte (c wanted : String) : Bool :=
  c == wanted || (c == "bytes.from" && wanted == "bytes.try")

/-- All fields, even those with no storage, must have the class. -/
private partial def byteMember (w : World) (bounds : Array TraitApplication)
    (c : String) (t : Ty) : Bool :=
  match t with
  | .int _ | .float _ | .tuple [] => true
  | .bool | .char => c != "bytes.from"
  | .str => c != "bytes.from" && c != "bytes.zero"
  | .slice u => c != "bytes.zero" && byteMember w bounds c u
  | .array u _ => byteMember w bounds c u
  | .adt key args =>
    if c == "bytes.zero" && w.lang.get? "option" == some key then
      args matches [.ptr _] | [.fnPtr ..]
    else (w.adts[key]?).any fun a =>
      (byteDerives w a).any fun (other,_) => impliesByte other c
  | .param _ | .assoc .. => bounds.any fun b =>
    b.receiver == t && byteClasses.any fun other =>
      impliesByte other c && w.lang.get? other == some b.key
  | _ => false

private def byteTag (f : SFile) (n : Nat) : Option String :=
  ((f.nodes n).filter (f.kind · == "Attr")).findSome? fun attr => do
    let names := ((f.children attr).filter (f.kind · == "Ident")).map f.text
    guard (names[0]? == some "repr")
    let name ← names.back?
    guard (intNames.contains name)
    return name

private def byteAlign (w : World) (a : Adt) (args : Array Ty) : Option Nat := do
  let (fi,n) := w.structSpecs.getD (a.file,a.node) (a.file,a.node)
  let some expr := w.files[fi]!.src.declaredAlign n | return 1
  let sc : TyScope := { file := fi, generics := genericsOf w fi n, selfTy := none }
  let .ok t := readCount w sc expr | none
  let .number v := t.subst args | none
  return v

/-- For a field that already has IntoBytes the size is the sum of
its data. Verify each intermediate alignment and the final stride.
Text and slices have no fixed size and only occur in a transparent tail. -/
private partial def byteShape (w : World) (busy : List String) (t : Ty) :
    Option (Nat × Nat) := do
  match t with
  | .bool => return (1,1)
  | .char => return (4,4)
  | .int name =>
    let n := width name w.pointerBits / 8
    return (n, n)
  | .float bits => return (bits/8,bits/8)
  | .tuple [] => return (0,1)
  | .array elem (.number n) =>
    let (s,k) ← byteShape w busy elem
    return if s*n == 0 then (0,1) else (s*n,k)
  | .adt key args =>
    guard (!busy.contains key)
    let a ← w.adts[key]?
    if a.kind == "EnumItem" then
      let tag ← byteTag w.files[a.file]!.src a.node
      byteShape w busy (.int tag)
    else
      let mut align ← byteAlign w a args.toArray
      let mut size := 0
      for field in a.fields do
        if field.logical then continue
        let (s,k) ← byteShape w (key::busy) (field.ty.subst args.toArray)
        guard (size % k == 0)
        size := size + s
        align := max align k
      guard (size % align == 0)
      return (size,if size == 0 then 1 else align)
  | _ => none

/-- Only the payload selected by a stored tag of zero has to be
zeroable. Implicit tags follow the preceding value, including -1. -/
private def zeroVariant (f : SFile) (node : Nat) : Option String := do
  let vs ← f.child node "VariantList"
  let mut next : Int := 0
  for v in f.nodes vs do
    if f.kind v != "Variant" then continue
    if let some n := f.child v "Int" then
      let value ← intValue (f.text n)
      next := if f.has v "Minus" then -Int.ofNat value else Int.ofNat value
    if next == 0 then return f.text (← f.child v "Ident")
    next := next + 1
  none

/-- The line to diagnose and, for a failed class, the source offset
of that request. A field test has its own origin. -/
private def byteDeriveErrors (w : World) (a : Adt) : Array (Nat × Option Nat) := Id.run do
  let derives := byteDerives w a
  let f := w.files[a.file]!.src
  let (si,decl) := w.structSpecs.getD (a.file,a.node) (a.file,a.node)
  let g := w.files[si]!.src
  let fields := ((f.child a.node "FieldList").map f.nodes).getD #[]
  let checks := (fields.filter (f.kind · == "Field")).map fun n =>
    (f.nodes n).findSome? (fun attr => f.child attr "FieldCheck")
  let mut out := #[]
  if !(derives.any (·.1 == "bytes.try")) then
    for n in checks.filterMap id do out := out.push (f.line n, none)
  if derives.isEmpty then return out
  let sc : TyScope := { file := a.file, generics := a.generics, selfTy := none }
  let bounds := declarationBounds w sc a.node
  let classBounds := ((g.child decl "Bounds").map g.nodes).getD #[]
  let linear := classBounds.any fun b => g.has b "Bang" &&
    (g.child b "PathType").any fun p =>
      ((segments g p).1.back?.bind fun t => w.files[si]!.names[t]?) == some (.builtin "marker" "Discard")
  let drops := w.instances.any fun i =>
    w.lang.get? "drop" == some i.application.key &&
      match i.application.receiver with
      | .adt owner _ => owner == a.key
      | _ => false
  let data : Array Field := (a.fields.filterM fun (field : Field) =>
    if field.logical then pure false else reprBytes w field.ty).run' {}
  let align := g.declaredAlign decl
  let fixed := f.has a.node "Extern" || (g.fixedRepr decl).isSome ||
    (byteTag g decl).isSome || (align.isSome && data.size <= 1)
  for (c,b) in derives do
    let member := byteMember w bounds c
    let zero := c == "bytes.zero"
    let mut ok := (zero || fixed) && !linear && !drops && a.kind != "UnionItem" &&
      !hasClass w a.file a.node "Logical" && !hasClass w a.file a.node "Phantom" &&
      !g.has b "Bang" && !g.has b "Question"
    if a.kind == "EnumItem" then
      if c == "bytes.from" then ok := false
      let selected := if zero then zeroVariant f a.node else none
      if zero && (selected.isNone || (byteTag g decl).isNone) then ok := false
      for (variant,payload) in a.variants do
        if zero && selected != some variant then continue
        if c == "bytes.into" && !payload.isEmpty then ok := false
        if !payload.all member then ok := false
    else
      for (field,i) in a.fields.toList.zipIdx do
        if field.ty == .proof then
          if c == "bytes.from" || (c == "bytes.try" && (checks[i]?.join).isNone) then ok := false
        else if field.logical || !member field.ty then ok := false
      if c == "bytes.into" && !(a.fields.any fun x => unsizedType w x.ty) then
        if a.fields.any (fun x => !x.logical && x.ty.subst #[] != x.ty) ||
            (byteAlign w a #[]).isNone then
          if align.isSome || data.any (fun x => some x.ty != data[0]?.map (·.ty)) then ok := false
        else if (byteShape w [] (.adt a.key [])).isNone then ok := false
    if !ok then out := out.push (g.line b, some g.elems[b]!.start)
  return out

/-- A mark `?Send` and a trait that do not fit together (`types.class.send`):
a bound of a marked parameter, associated type or `Self` whose own trait
takes only types with `Send`, and an implementation of such a trait for a
type without it. -/
def sendErrors (w : World) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  -- the bounds beside a mark
  for fi in [:w.files.size] do
    let tf := w.files[fi]!
    let f := tf.src
    for n in [:f.elems.size] do
      if f.kind n != "Bounds" then continue
      let nodes := (f.nodes n).filter (f.kind · == "Bound")
      if !markedSend tf nodes then continue
      for b in nodes do
        let some path := f.child b "PathType" | continue
        let some (.item key) := (segments f path).1.back?.bind (tf.names[·]?) | continue
        if w.kinds[key]? == some "TraitItem" && !traitLocal w key then out := out.push (fi, b)
  for i in w.instances do
    if traitLocal w i.application.key || hasLogicalIndices w i.application.receiver then continue
    let sc : TyScope := {file := i.file, generics := i.generics, selfTy := some i.application.receiver}
    if let .ok (some (.send _)) :=
        Queries.checkRequirements w sc (boundsOf w sc) [(i.application.receiver, {send := true})] #[] then
      out := out.push (i.file, i.node)
  return out

def checkAll (files : Array TFile) (alone : Bool) (pointerBits : Nat := 64) : Array FileResult × Array String := Id.run do
  let mut w := build files pointerBits
  let mut out : Array FileResult := files.map fun tf =>
    { pkg := tf.pkg, path := tf.path, uses := #[], errors := #[], skipped := #[] }
  -- A source impl cannot give a type any of the byte classes, even
  -- in the type's own module. The expansion boundary is syntax metadata.
  for c in byteClasses do
    let some key := w.lang.get? c | continue
    for (fi,node) in w.implSites.getD key #[] do
      let tf := files[fi]!
      let f := tf.src
      if tf.standard || f.generatedFrom.any (· ≤ f.elems[node]!.start) then continue
      let some path := (f.nodes node).find? (fun n => isType (f.kind n)) | continue
      out := out.modify fi fun r => {r with errors := r.errors.push ("P0223", f.line path)}
  -- A registration is owned by the trait package. Check it after all
  -- signatures have been collected, independently of source order.
  let mut registered : Std.HashSet String := {}
  for fi in [:files.size] do
    let tf := files[fi]!
    let f := tf.src
    for n in f.nodes 0 do
      if f.kind n != "DeriveItem" then continue
      let #[head, producer] := (f.nodes n).filter (f.kind · == "PathType") | continue
      let item := fun path => (segments f path).1.back?.bind (tf.names[·]?)
      let some (.item key) := item head | continue
      let some (.item maker) := item producer | continue
      let some (owner, _) := w.locate key | continue
      let some i := w.fnOf[maker]? | continue
      let sig := w.fns[i]!
      let error := if w.files[owner]!.pkg != tf.pkg then some head
        else if w.files[sig.file]!.src.kind sig.node != "MacroItem" ||
            !deriveProducer w sig || sig.outputTrait.map (·.key) != some key then some producer
        else if registered.contains key then some n else none
      if let some pos := error then
        out := out.modify fi fun r => { r with errors := r.errors.push ("P0271", f.line pos) }
      else registered := registered.insert key
  -- These compiler-known classes have no ordinary or logical arguments.
  -- Check written arguments before converting a bound into a class flag.
  for fi in [:files.size] do
    let tf := files[fi]!
    let f := tf.src
    for n in [:f.elems.size] do
      if f.kind n != "Bound" then continue
      let some path := f.child n "PathType" | continue
      let some name := (segments f path).1.back? | continue
      let isClass := match tf.names[name]? with
        | some (.builtin _ name) | some (.planned _ name) => ["Copy","Discard","Send"].contains name
        | _ => false
      if !isClass then continue
      for args in (f.nodes path).flatMap (fun c => if f.kind c == "PathSeg" then f.nodes c else #[c]) do
        if ["GenericArgs","ValueArgs"].contains (f.kind args) && !(f.nodes args).isEmpty then
          out := out.modify fi fun r => {r with errors := r.errors.push ("P0201",f.line args)}
  -- The bindings `N = U` of a bound each name an associated type of its
  -- trait, once.
  for fi in [:files.size] do
    let tf := files[fi]!
    let f := tf.src
    for n in [:f.elems.size] do
      if f.kind n != "Bound" then continue
      let some path := f.child n "PathType" | continue
      let (names, args) := segments f path
      let some args := args | continue
      let some (.item key) := (names.back?.bind (tf.names[·]?)) | continue
      if w.kinds[key]? != some "TraitItem" then continue
      let declared := declaredAssociated w key
      let mut fixed : Array String := #[]
      for c in f.nodes args do
        if f.kind c != "TypeBinding" then continue
        let some tok := f.child c "Ident" | continue
        let name := f.text tok
        if !declared.contains name then
          out := out.modify fi fun r => {r with errors := r.errors.push ("P0203", f.line tok)}
        else if fixed.contains name then
          out := out.modify fi fun r => {r with errors := r.errors.push ("P0201", f.line c)}
        else fixed := fixed.push name
  -- The names in derive lists (`types.class.derive`).
  for fi in [:files.size] do
    let f := files[fi]!.src
    for n in [:f.elems.size] do
      if !["StructItem", "EnumItem", "UnionItem"].contains (f.kind n) then continue
      let some list := f.child n "Bounds" | continue
      for b in deriveNameErrors w fi list do
        out := out.modify fi fun r => {r with errors := r.errors.push ("P0339", f.line b)}
  -- The arguments of derives (`gen.derive.args`): `Model` takes
  -- `derive(..)`, any other derive nothing.
  for fi in [:files.size] do
    let tf := files[fi]!
    let f := tf.src
    for n in [:f.elems.size] do
      if f.kind n != "Bound" then continue
      let some args := f.child n "DeriveArgs" | continue
      let some path := f.child n "PathType" | continue
      let some name := (segments f path).1.back? | continue
      let entry := (tf.names[name]?).getD .unresolved
      if let .item key := entry then
        if w.kinds[key]? == some "MacroItem" then continue
      let model := isModelTrait w entry
      if !model then
        out := out.modify fi fun r => {r with errors := r.errors.push ("P0240", f.line args)}
      else
        for a in f.nodes args do
          if f.kind a != "DeriveArg" then continue
          let some word := f.child a "Ident" | continue
          if f.text word != "derive" then
            out := out.modify fi fun r => {r with errors := r.errors.push ("P0240", f.line word)}
  -- Constant evaluation and its expression typing are not implemented by
  -- this reference. Report that boundary explicitly, including associated
  -- constants, rather than silently accepting their unchecked literals.
  for fi in [:files.size] do
    let f := files[fi]!.src
    for n in [:f.elems.size] do
      if !["ConstItem", "StaticItem"].contains (f.kind n) then continue
      if !(f.children n).any (fun t => f.isToken t && f.text t == "=") then continue
      let stop := f.elems[n]!.next
      let skipped := (n, stop, f.line n, f.line (stop - 1), "constant/static initializer checking", false)
      out := out.modify fi fun r => { r with skipped := r.skipped.push skipped }
  -- Ordinary methods in the declaration's own module share one namespace.
  -- Trait members retain their own application identity.
  for (key, adt) in w.adts.toList do
    let declared := w.files[adt.file]!
    let mut seen : List String := []
    -- methods and constants share it, an implementation's methods first
    let methods := ((w.methods[key]?).getD #[]).map fun id =>
      let sig := w.fns[id]!
      (id, sig.name, sig.file, sig.node)
    let constants := (w.inherentConsts.filter (·.base == .item key)).map fun c =>
      (c.after, c.name, c.file, c.node)
    let mut members := #[]
    let mut rest := constants.toList
    for m in methods do
      members := members ++ rest.takeWhile (·.1 ≤ m.1)
      rest := rest.dropWhile (·.1 ≤ m.1)
      members := members.push m
    for (_, name, file, node) in members ++ rest do
      let source := w.files[file]!
      if source.pkg != declared.pkg || source.src.dirs != declared.src.dirs then continue
      if seen.contains name then
        let tok := (source.src.child node "Ident").getD node
        out := out.modify file fun r => {r with errors := r.errors.push ("P0219",source.src.line tok)}
      else seen := name :: seen
  let (heads, _) := implementationHeads w
  for h in heads do
    if let some (.variable _) := h.parts.head? then
      let source := w.files[h.file]!.src
      if (source.children h.node).any (fun c => source.kind c == "Ident" && source.text c == "derive") then continue
      let sameModule := (w.locate h.traitId).any fun (fi, _) =>
        w.files[fi]!.pkg == w.files[h.file]!.pkg && w.files[fi]!.src.dirs == source.dirs
      let builtin := structuralTrait w h.traitId
      unless sameModule && !builtin do
        out := out.modify h.file fun r => {r with errors := r.errors.push ("P0238", source.line h.node)}
  let (headErrors, headSkipped) := coherenceErrors w
  for (fi, pos) in headErrors do
    out := out.modify fi fun r => { r with errors := r.errors.push ("P0235", w.files[fi]!.src.line pos) }
  -- a `Drop` implementation is for its type at its own parameters with
  -- the type's bounds (`core.check.drop-def`)
  for (fi, pos) in dropHeadErrors w do
    out := out.modify fi fun r => { r with errors := r.errors.push ("P0259", w.files[fi]!.src.line pos) }
  for (fi, pos) in constHeadErrors w do
    out := out.modify fi fun r => { r with errors := r.errors.push ("P0295", w.files[fi]!.src.line pos) }
  for (fi, pos) in headSkipped do
    let f := w.files[fi]!.src
    let stop := f.elems[pos]!.next
    let skipped := (pos, stop, f.line pos, f.line (stop - 1),
      "implementation head uses a type not represented by structural coherence checking", true)
    out := out.modify fi fun r => { r with skipped := r.skipped.push skipped }
  -- termination of implementations by their form (RFC 0044)
  let tb := Founded.tables w
  let (prepared, founded) := Founded.prepare w tb
  w := prepared
  -- A refused declaration cannot supply evidence. Keep checking the
  -- functions so the type comparison still sees their signatures.
  let tb := {tb with byTrait := (w.invalidAssociated.getD []).foldl (fun m k => m.erase k) tb.byTrait}
  for (fi, code, pos) in founded ++ Founded.acyclic w tb ++ Founded.requirements w tb ++ Finite.check w ++ Growth.check w ++
      Recursive.check w (fun fi => !alone && files[fi]!.standard) ++
      Finite.traitValues w (fun fi => !alone && files[fi]!.standard) ++
      someTypes w (fun fi => !alone && files[fi]!.standard) do
    out := out.modify fi fun r => {r with errors := r.errors.push (code, w.files[fi]!.src.line pos)}
  -- what a function's bounds fix through their traits' bounds, in turn
  w := impliedEqualities (impliedBindings w tb) tb
  w := {w with implConditions := w.instances.any fun j =>
    j.generics.any (·.closed) || !(declarationEqualities w (Founded.instanceScope j) j.node).isEmpty}
  -- An alias expands when referenced. Check hidden binders at the
  -- declaration, keeping an unused malformed alias out of use diagnostics.
  let mut aliases : Std.HashSet String := {}
  for tf in files do
    if !alone && tf.standard then continue
    for (_,d) in tf.names do
      if let .item key := d then
        if w.kinds[key]? == some "TypeItem" then aliases := aliases.insert key
  for key in aliases do
    let some (fi,n) := w.locate key | continue
    if !alone && files[fi]!.standard then continue
    let f := files[fi]!.src
    let some body := (f.nodes n).find? (fun c => isType (f.kind c)) | continue
    let sc : TyScope := {file := fi, generics := genericsOf w fi n, selfTy := none}
    let errs := (typeErrors w fi body (some sc)).map fun (c,tok) => (c, f.line tok)
    out := out.modify fi fun r => {r with errors := r.errors ++ errs}
  -- the errors of the types a struct's fields, or an enum's payloads, write
  for (_, a) in w.adts.toList do
    if !alone && w.files[a.file]!.standard then continue
    let f := w.files[a.file]!.src
    let sc : TyScope := {file := a.file, generics := a.generics, selfTy := none}
    let lists := #["FieldList", "TupleFieldList", "VariantList"].filterMap (f.child a.node ·)
    let written := lists.flatMap fun l => (f.nodes l).flatMap fun part =>
      match f.kind part with
      | "Variant" => ((f.child part "TupleType").map f.nodes).getD #[]
      | _ => ((f.nodes part).find? (fun c => isType (f.kind c))).toArray
    for t in written do
      if isType (f.kind t) then
        let errs := (typeErrors w a.file t (some sc)).map fun (c, tok) => (c, f.line tok)
        out := out.modify a.file fun r => { r with errors := r.errors ++ errs }
  -- the defaults of generic parameters (`gen.param.default.check`)
  for (_, a) in w.adts.toList do
    let sc : TyScope := {file := a.file, generics := a.generics, selfTy := none}
    for (code, pos) in defaultErrors w sc 0 (boundsOf w sc) false do
      out := out.modify a.file fun r => {r with errors := r.errors.push (code, w.files[a.file]!.src.line pos)}
  for (key, kind) in w.kinds.toList do
    if kind != "TraitItem" then continue
    let some (fi, decl) := w.locate key | continue
    let selfParam : Generic := {decl := w.files[fi]!.src.elems.size, name := "Self", kind := .type, maybeLocal := traitLocal w key}
    let sc : TyScope := {file := fi, generics := #[selfParam] ++ genericsOf w fi decl, selfTy := some (.param 0)}
    for (code, pos) in defaultErrors w sc 1 (boundsOf w sc) true do
      out := out.modify fi fun r => {r with errors := r.errors.push (code, w.files[fi]!.src.line pos)}
    -- A prerequisite the trait's interface cannot carry: not a trait (but
    -- `Logical` on a logical trait), or written `?` (but `?Send`), `!` or with
    -- indices.
    -- Rejected on an unused trait too, so that no class silently drops out
    -- of the interface; the first such is reported.
    let tf := w.files[fi]!
    let f := tf.src
    if let some bs := f.child decl "Bounds" then
      let logical := traitLogical w key
      let bad := (f.nodes bs).filter (f.kind · == "Bound") |>.find? fun b =>
        let path := f.child b "PathType"
        let target := (path.bind fun p => (segments f p).1.back?).bind (tf.names[·]?)
        let supported := match target with
          | some (.item k) => w.kinds[k]? == some "TraitItem"
          | some (.builtin _ "Logical") | some (.planned _ "Logical") => logical
          | _ => false
        !((supported && !f.has b "Question" || markedSend tf #[b]) && !f.has b "Bang" &&
          (path.bind (f.child · "ValueArgs")).isNone)
      if let some b := bad then
        out := out.modify fi fun r => {r with errors := r.errors.push ("P0225", f.line b)}
  for s in w.fns do
    let own := (genericsIn w.files[s.file]!.src s.node).size
    let sc : TyScope := {file := s.file, generics := s.generics, selfTy := s.owner, traitContext := s.traitContext}
    for (code, pos) in defaultErrors w sc (s.generics.size - own) s.bounds s.traitOwner.isSome do
      out := out.modify s.file fun r => {r with errors := r.errors.push (code, w.files[s.file]!.src.line pos)}
  -- an implementation's associated value has the classes its trait
  -- declares for it (`gen.assoc.discard`)
  for i in w.instances do
    let some (tfi, tdecl) := w.locate i.application.key | continue
    let ttf := w.files[tfi]!
    let some titems := ttf.src.child tdecl "ItemList" | continue
    let f := w.files[i.file]!.src
    let some items := f.child i.node "ItemList" | continue
    for m in f.nodes items do
      if f.kind m != "TypeItem" then continue
      let some name := (f.child m "Ident").map f.text | continue
      let some v := (f.nodes m).find? (fun c => isType (f.kind c)) | continue
      let some d := (ttf.src.nodes titems).find? (fun d => ttf.src.kind d == "TypeItem" &&
        (ttf.src.child d "Ident").map ttf.src.text == some name) | continue
      let mut copy := false
      let mut discard := true
      let mut send := true
      for b in ((ttf.src.child d "Bounds").map ttf.src.nodes).getD #[] do
        if ttf.src.kind b != "Bound" then continue
        let some path := ttf.src.child b "PathType" | continue
        let some tok := (segments ttf.src path).1.back? | continue
        match ttf.names[tok]? with
        | some (.builtin _ "Copy") | some (.planned _ "Copy") => copy := true
        | some (.builtin _ "Discard") | some (.planned _ "Discard") =>
          if ttf.src.has b "Question" then discard := false
        | some (.builtin _ "Send") | some (.planned _ "Send") =>
          if ttf.src.has b "Question" then send := false
        | _ => pure ()
      if !copy && !discard && !send then continue
      let sc : TyScope := {file := i.file, generics := i.generics, selfTy := some i.application.receiver}
      let ty := readTy w sc v
      -- a value with logical type indices, as `Alive(k)`, is not
      -- represented here, as a function's signature with one is not
      if hasLogicalIndices w ty then
        let stop := f.elems[m]!.next
        let skipped := (m, stop, f.line m, f.line (stop - 1),
          "logical type-index identity is not represented by the runtime reference", true)
        out := out.modify i.file fun r => { r with skipped := r.skipped.push skipped }
        continue
      let asked : Queries.Asked := {copy, discard, send}
      match Queries.checkRequirements w sc (boundsOf w sc) [(ty, asked)] #[] with
      | .ok (some (.copy _)) | .ok (some (.discard _)) | .ok (some (.send _)) =>
        out := out.modify i.file fun r => {r with errors := r.errors.push ("P0225", f.line v)}
      | _ => pure ()
  for (fi, pos) in sendErrors w do
    out := out.modify fi fun r => {r with errors := r.errors.push ("P0225", w.files[fi]!.src.line pos)}
  for (fi, pos) in openMarkErrors w do
    out := out.modify fi fun r => { r with errors := r.errors.push ("P0283", w.files[fi]!.src.line pos) }
  for (fi, pos) in externTypeErrors w do
    out := out.modify fi fun r => { r with errors := r.errors.push ("P0222", w.files[fi]!.src.line pos) }
  for (fi, code, pos) in objectErrors w do
    out := out.modify fi fun r => { r with errors := r.errors.push (code, w.files[fi]!.src.line pos) }
  for (fi, pos) in ownErrors w do
    out := out.modify fi fun r => { r with errors := r.errors.push ("P0335", w.files[fi]!.src.line pos) }
  for (fi, pos) in externNameErrors w do
    out := out.modify fi fun r => { r with errors := r.errors.push ("P0331", w.files[fi]!.src.line pos) }
  -- The standard library's own declarations are checked in a case of
  -- their own (`alone`): in a package's case their results are dropped,
  -- so they are not checked again (the compiler, too, checks std once).
  let skipped (fi : Nat) : Bool := !alone && files[fi]!.standard
  let mut rejected : Std.HashSet (Nat × Nat) := {}
  for (_, a) in w.adts.toList do
    let (ci, _) := w.structSpecs.getD (a.file, a.node) (a.file, a.node)
    if !skipped ci then
      let errors := byteDeriveErrors w a
      for (_, origin) in errors do
        if let some start := origin then rejected := rejected.insert (ci, start)
      out := out.modify ci fun r =>
        { r with errors := r.errors ++ (literalErrors w a).map (("P0260", ·)) ++ tagErrors w a ++
            errors.map (fun (line, _) => ("P0341", line)) }
  -- A missing method in a rejected expansion follows from that
  -- rejection. Keep other requests and the programmer's own expressions.
  let cascade := fun (fi pos : Nat) =>
    let f := files[fi]!.src
    let at_ := f.elems[pos]!.start
    !rejected.isEmpty && f.deriveItems.any fun ((lo,hi), origin) =>
      lo ≤ at_ && at_ < hi && rejected.contains (fi, origin)
  for (fi, code, pos) in memberErrors w tb do
    if !cascade fi pos then
      out := out.modify fi fun r => {r with errors := r.errors.push (code, w.files[fi]!.src.line pos)}
  -- the hidden types of each function's `Some` result (`gen.some.result`)
  let mut hidden : Array (String × Array Ty) := #[]
  for s in w.fns do
    if skipped s.file then continue
    let f := w.files[s.file]!.src
    if let some pos := exclusiveResultError w s then
      out := out.modify s.file fun r => { r with errors := r.errors.push ("P0332", f.line pos) }
    for pos in importedParameterErrors w s do
      out := out.modify s.file fun r => { r with errors := r.errors.push ("P0221", f.line pos) }
    for pos in [callbackRootsError w s, threadBoundError w s].filterMap id do
      out := out.modify s.file fun r => { r with errors := r.errors.push ("P0221", f.line pos) }
    -- a trait's method has one member table entry, so its own parameters
    -- are not specialized: none is `Closed` (`gen.any.closed`)
    if s.traitOwner.isSome then
      let own := (genericsIn f s.node).size
      for g in s.generics.extract (s.generics.size - own) s.generics.size do
        if g.closed then
          out := out.modify s.file fun r => {r with errors := r.errors.push ("P0225", f.line g.decl)}
    -- A logical receiver denotes a value, even on a bodyless trait method.
    -- Both the receiver shorthand and the written type can introduce a borrow.
    if s.logic then
      if let some ps := f.child s.node "Params" then
        if let some p := f.child ps "SelfParam" then
          if f.has p "Amp" || f.has p "RefType" ||
              !validLogicReceiver w s then
            out := out.modify s.file fun r => {r with errors := r.errors.push ("P0269", f.line p)}
    for at_ in runtimeParameters w s do
      out := out.modify s.file fun r => {r with errors := r.errors.push ("P0225", f.line at_)}
    let sc : TyScope := {file := s.file,generics := s.generics,selfTy := s.owner,traitContext := s.traitContext}
    -- Contract values must be interchangeable even if the entry is
    -- unnamed or the function has no body (fn.contract.entries).
    if let some key := (w.lang.get? "fungible").filter (fun _ => !w.files[s.file]!.unresolved) then
      for kind in ["Needs", "Gives"] do
        let some clause := f.child s.node kind | continue
        for item in f.nodes clause do
          if f.kind item != "ContractItem" || (proofAnnotation f item).isSome then continue
          let some ty := (f.nodes item).find? (fun c => isType (f.kind c)) | continue
          let receiver := (modeTy w sc ty).2
          if !Founded.contractEvidence w tb sc s key receiver then
            out := out.modify s.file fun r => {r with errors := r.errors.push ("P0266", f.line item)}
    if unsupportedShortAssociated w sc s.node then
      let stop := f.elems[s.node]!.next
      let skipped := (s.node,stop,f.line s.node,f.line (stop-1),
        "short associated lookup uses an unrepresented receiver, application or visibility context",true)
      out := out.modify s.file fun r => {r with skipped := r.skipped.push skipped}
      continue
    -- A declaration can lack a body and still expose an index that this
    -- runtime-only representation cannot compare. Preserve body-only
    -- signature coverage, but explicitly exclude these roots as well.
    if signatureHasLogicalIndices w s then
      let stop := f.elems[s.node]!.next
      let skipped := (s.node, stop, f.line s.node, f.line (stop - 1),
        "logical type-index identity is not represented by the runtime reference", true)
      out := out.modify s.file fun r => { r with skipped := r.skipped.push skipped }
      continue
    -- The checker retains handles in the private computation. The public
    -- type table describes the caller's signature and the placed values.
    let expressionMacro := f.kind s.node == "MacroItem" &&
      (expressionIndex w ((macroSuccess w s.ret).getD s.ret)).isSome
    let exposed := if expressionMacro then bangSignature w s (macroRest f s.node) else s
    out := out.modify s.file fun r => { r with uses := r.uses.push (s.node, exposed.text) }
    for at_ in foreignPermissions w sc s do
      out := out.modify s.file fun r => {r with errors := r.errors.push ("P0290", f.line at_)}
    let mut values := (s.params.filter (·.mode == .val)).map fun p => (p.ty, p.decl)
    if let some (.val, tok) := s.receiver then
      if let some ty := s.writtenReceiver <|> s.owner then values := values.push (ty, tok)
    if s.retMode == .val then
      if let some r := f.child s.node "Ret" then values := values.push (s.ret, r)
    for (ty, tok) in values do
      if unsizedType w ty then
        out := out.modify s.file fun r => { r with errors := r.errors.push ("P0263", f.line tok) }
    -- the errors of the types the signature writes
    let written := ((f.child s.node "Params").map (fun ps => (f.nodes ps).flatMap (f.nodes ·))).getD #[] ++
      ((f.child s.node "Ret").map (fun r => (f.nodes r) ++
        ((f.child r "NamedRet").map (fun nr => (f.nodes nr).flatMap (f.nodes ·))).getD #[])).getD #[] ++
      -- each permission entry's annotation in `needs` and `gives`
      (#["Needs", "Gives"].flatMap fun clause => ((f.child s.node clause).map fun c =>
        (f.nodes c).filterMap fun entry =>
          if (proofAnnotation f entry).isSome then none
          else (f.child entry "RefType").orElse fun _ => f.child entry "PathType").getD #[])
    -- an implementation's own type is asked about at its header
    let mut visited := s.owner.toList
    let mut invalid := false
    -- a `where` requirement on types the declaration fixes must hold there,
    -- independently of the caller; then the body is not checked
    if let some clause := f.child s.node "WhereClause" then
      for b in declarationBounds w sc s.node do
        if !(groundTy b.receiver && b.arguments.all groundTy) || metByEvery w b.key then
          continue
        if let .ok (some _) := Queries.checkRequirements w sc #[] [] #[b] then
          invalid := true
          out := out.modify s.file fun r => {r with errors := r.errors.push ("P0225", f.line clause)}
    for t in written do
      if isType (f.kind t) then
        let errs := (typeErrors w s.file t (some sc)).map fun (c, tok) => (c, f.line tok)
        out := out.modify s.file fun r => { r with errors := r.errors ++ errs }
        if errs.isEmpty && !Queries.whereUnrepresented w sc s.node then
          let (failed, seen) := (checkWrittenApplications w sc s.bounds t).run visited
          visited := seen
          if failed then
            invalid := true
            out := out.modify s.file fun r => {r with errors := r.errors.push ("P0225", f.line t)}
    if invalid then continue
    let unsized := (signatureSized w s sc).errors
    if !unsized.isEmpty then
      out := out.modify s.file fun r => { r with errors := r.errors ++ unsized }
      continue
    match checkFn w tb s with
    | none => pure ()
    | some (.error why) =>
      let stop := f.elems[s.node]!.next
      out := out.modify s.file fun r =>
        { r with skipped := r.skipped.push (s.node, stop, f.line s.node, f.line (stop - 1), why, false) }
    | some (.ok st) =>
      if let some h := st.hidden then hidden := hidden.push (keyOf w.files[s.file]! s.node, h)
      let fixed := fixedExpression w s
      let index := fun t => if fixed then (expressionIndex w t).getD t else t
      let uses := st.exprs.map (fun (n, t) => (n, "expr " ++ (index t).text)) ++
        st.locals.toArray.map (fun (d, l) =>
          (d, "local " ++ (if l.mutable then "mut " else "") ++ l.mode.text ++ l.ty.text))
      let errors := st.errors.zipIdx.filterMap fun (err, i) =>
        if cascade s.file (st.errorNodes[i]?.getD s.node) then none else some err
      out := out.modify s.file fun r => { r with uses := r.uses ++ uses, errors := r.errors ++ errors, warnings := r.warnings ++ st.warnings }
  for (fi, code, pos) in ownResults w hidden do
    out := out.modify fi fun r => {r with errors := r.errors.push (code, w.files[fi]!.src.line pos)}
  for (_, a) in w.adts.toList do
    if skipped a.file then continue
    out := out.modify a.file fun r => { r with errors := r.errors ++ (partsSized w a).errors }
  -- A derived `drop` may borrow what one field says of another, as the arena
  -- that a key names. The lists worked out here keep no logical argument, so
  -- whether they name a value of the struct is not compared.
  for i in w.instances do
    let .adt owner _ := i.application.receiver | continue
    let some a := w.adts[owner]? | continue
    if skipped i.file || w.lang.get? "drop" != some i.application.key ||
        !derivesDrop w a.file a.node then continue
    let g := w.files[a.file]!.src
    let fields := namedFields g a.node
    let named := fun (tok : Nat) => match w.files[a.file]!.names[tok]? with
      | some (.loc d _) => fields.any (·.1 == d)
      | _ => false
    if fields.any (fun (_, t) => (List.range' t (g.elems[t]!.next - t)).any named) then
      let f := w.files[i.file]!.src
      let stop := f.elems[i.node]!.next
      let missed := (i.node, stop, f.line i.node, f.line (stop - 1),
        "what a derived `drop` borrows from a field's logical arguments is not represented", false)
      out := out.modify i.file fun r => { r with skipped := r.skipped.push missed }
  -- the types of an implementation's header, those it gives the trait's
  -- associated types and those that a variant holds are applications that
  -- their declarations admit (`core.check.instance`)
  for fi in [:w.files.size] do
    if skipped fi then continue
    let f := w.files[fi]!.src
    for n in f.nodes 0 do
      if f.kind n != "ImplItem" || w.completions.contains (fi, n) then continue
      let sc : TyScope := { file := fi, generics := genericsOf w fi n, selfTy := none }
      let written := (f.nodes n).filter (fun c => isType (f.kind c))
      let given := (((f.child n "ItemList").map f.nodes).getD #[]).filter (f.kind · == "TypeItem") |>.filterMap
        fun m => (f.nodes m).find? (fun c => isType (f.kind c))
      let declared := boundsOf w sc
      let mut visited := []
      for t in written ++ given do
        let (failed, seen) := (checkWrittenApplications w sc declared t).run visited
        visited := seen
        if failed then
          let at_ := if given.contains t then t else written[0]!
          out := out.modify fi fun r => { r with errors := r.errors.push ("P0225", f.line at_) }
  for (_, a) in w.adts.toList do
    if skipped a.file then continue
    let f := w.files[a.file]!.src
    let sc : TyScope := { file := a.file, generics := a.generics, selfTy := none }
    let mut visited := []
    for v in ((f.child a.node "VariantList").map f.nodes).getD #[] do
      if f.kind v != "Variant" then continue
      let (failed, seen) := (checkWrittenApplications w sc (boundsOf w sc) v).run visited
      visited := seen
      if failed then
        out := out.modify a.file fun r => { r with errors := r.errors.push ("P0225", f.line v) }
  -- each field's type is an application its declarations admit, a later
  -- field taking an earlier one as a logical argument (`types.param.index`)
  for (owner, a) in w.adts.toList do
    if skipped a.file || a.kind != "StructItem" then continue
    let f := w.files[a.file]!.src
    let sc : TyScope := { file := a.file, generics := a.generics, selfTy := none }
    let found : String → Option Ty := fun name =>
      match a.generics.find? (·.name == name) with
      | some g => logicalParamTy w sc g
      | none => (a.fields.find? (·.name == name)).map (·.ty)
    -- `#[repr(align(n))]`: a power of two of at most 2^28, on a struct with
    -- a field with bytes and without C's layout (`layout.repr.align`),
    -- written where its classes are (`mod.spec.fields`). A spec that leaves
    -- fields out is read with the struct that has them.
    let (si, decl) := w.structSpecs.getD (a.file, a.node) (a.file, a.node)
    let g := w.files[si]!.src
    let leftOut := (f.child a.node "FieldList").any (f.has · "Elided")
    if !leftOut then
      let fields := namedFields f a.node
      for (field, j) in a.fields.toList.zipIdx do
        if !unsizedType w field.ty then continue
        -- A plain record can carry a borrowed descriptor.
        if (field.ty matches .str | .slice _) && (g.fixedRepr decl).isNone then continue
        if (field.ty matches .str | .slice _) && j + 1 == a.fields.size &&
            (g.fixedRepr decl).any (fun p => p.1 == "transparent") then continue
        let pos := (fields[j]?.map Prod.snd).getD a.node
        out := out.modify a.file fun r => { r with errors := r.errors.push ("P0263", f.line pos) }
        break
    if let some (name, attr) := if leftOut then none else g.fixedRepr decl then
      let fields := a.fields.filterM fun field =>
        if field.logical then pure false else reprBytes w field.ty
      if f.has a.node "Extern" || hasClass w a.file a.node "Logical" ||
          (name == "transparent" && (fields.run' {}).size > 1) then
        out := out.modify si fun r => { r with errors := r.errors.push ("P0296", g.line attr) }
    if let some n := if leftOut then none else g.declaredAlign decl then
      let sc : TyScope := { file := si, generics := genericsOf w si decl, selfTy := none }
      let wrong := selfAlignment w owner si n || f.has a.node "Extern" || a.fields.all (·.logical) ||
        hasClass w a.file a.node "Logical" || hasClass w a.file a.node "Phantom" ||
        match readCount w sc n with
          | .ok (.number v) => v > 2 ^ 28 || v != 2 ^ v.log2
          | _ => false
      let errors := if wrong then #[("P0296", n)] else countErrors w si n (some sc)
      out := out.modify si fun r => { r with errors := r.errors ++ errors.map fun (c, at_) => (c, g.line at_) }
    let mut visited := []
    let declared := boundsOf w sc
    for (_, t) in namedFields f a.node do
      let (failed, seen) := (checkWrittenApplications w sc declared t).run visited
      visited := seen
      if failed then
        out := out.modify a.file fun r => { r with errors := r.errors.push ("P0225", f.line t) }
      for line in logicalArgErrors w sc found t do
        out := out.modify a.file fun r => { r with errors := r.errors.push ("P0200", line) }
  -- the logical code of struct field types
  for (_, a) in w.adts.toList do
    if skipped a.file then continue
    let f := w.files[a.file]!.src
    match checkStruct w tb a with
    | none => pure ()
    | some (.error why) =>
      let stop := f.elems[a.node]!.next
      out := out.modify a.file fun r =>
        { r with skipped := r.skipped.push (a.node, stop, f.line a.node, f.line (stop - 1), why, false) }
    | some (.ok st) =>
      let uses := st.exprs.map (fun (n, t) => (n, "expr " ++ t.text))
      out := out.modify a.file fun r => { r with uses := r.uses ++ uses, errors := r.errors ++ st.errors, warnings := r.warnings ++ st.warnings }
  -- the arms of declared propositions
  for (key, kind) in w.kinds.toList do
    if kind != "PropItem" then continue
    let some (fi, n) := w.locate key | continue
    if skipped fi then continue
    let f := w.files[fi]!.src
    match checkProp w tb key with
    | none => pure ()
    | some (.error why) =>
      let stop := f.elems[n]!.next
      out := out.modify fi fun r =>
        { r with skipped := r.skipped.push (n, stop, f.line n, f.line (stop - 1), why, false) }
    | some (.ok st) =>
      let uses := st.exprs.map (fun (n, t) => (n, "expr " ++ t.text))
      out := out.modify fi fun r => { r with uses := r.uses ++ uses, errors := r.errors ++ st.errors, warnings := r.warnings ++ st.warnings }
  -- the logical code of associated values with indices
  for i in w.instances do
    if skipped i.file then continue
    let f := w.files[i.file]!.src
    let some items := f.child i.node "ItemList" | continue
    for m in f.nodes items do
      if f.kind m != "TypeItem" then continue
      match checkAssociated w tb i m with
      | none => pure ()
      | some (.error why) =>
        let stop := f.elems[m]!.next
        out := out.modify i.file fun r =>
          { r with skipped := r.skipped.push (m, stop, f.line m, f.line (stop - 1), why, false) }
      | some (.ok st) =>
        let uses := st.exprs.map (fun (n, t) => (n, "expr " ++ t.text))
        out := out.modify i.file fun r => { r with uses := r.uses ++ uses, errors := r.errors ++ st.errors, warnings := r.warnings ++ st.warnings }
  let keep := (List.range files.size).filter fun i => alone || !files[i]!.standard
  return (keep.toArray.map (out[·]!), #[])

end Reference.Types
