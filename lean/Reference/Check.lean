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

/-! ## What a type holds inline and at call boundaries

Read by the body checks (`fn.pointer.generic`) and by the passes over the
declarations (`gen.any.layout`, `gen.any.fn-type`, `types.decl.finite`). -/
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

/-- What binder `i`'s bound fixes `<S as tr>::member` to, in the binders'
own frame. -/
def fixedValue (binders : List Ty) (i : Nat) (key member : String) : Option Ty := do
  let .hidden entries _ ← binders[i]? | none
  entries.findSome? fun
    | .equal (.assoc k m _) v => if k == key && m == member then some v else none
    | _ => none

/-- The parameters `t` mentions. -/
partial def mentionedParams : Ty → List Nat
  | .param i => [i]
  | .tuple ts | .adt _ ts | .assoc _ _ ts | .hidden ts _ | .trait _ ts | .opaqueTy _ _ ts => ts.flatMap mentionedParams
  | .array e _ | .slice e | .ptr e | .snap e | .hiddenValue e | .lent e _ => mentionedParams e
  | .arrow a b | .equal a b => mentionedParams a ++ mentionedParams b
  | .any bs b | .fnPtr bs b _ => bs.flatMap mentionedParams ++ mentionedParams b
  | _ => []

/-- A binder of the trait value type `depth` levels out that `t` mentions. -/
partial def mentionedBound (depth : Nat) : Ty → Option Nat
  | .bound d i => if d == depth then some i else none
  | .tuple ts | .adt _ ts | .assoc _ _ ts | .hidden ts _ | .trait _ ts => ts.findSome? (mentionedBound depth)
  | .array e _ | .slice e | .ptr e | .snap e | .hiddenValue e | .lent e _ => mentionedBound depth e
  | .arrow a b | .equal a b => (mentionedBound depth a).orElse fun _ => mentionedBound depth b
  | .fnPtr bs b _ => (bs ++ [b]).findSome? (mentionedBound depth)
  | .any bs b => (bs ++ [b]).findSome? (mentionedBound (depth + 1))
  | _ => none

/-- What `t` holds at a call boundary (`gen.any.fn-type`): each type passed
by value through a function pointer in it, with how many trait value types
out from `t` it stands and whether every name it mentions counts (`true`,
an associated type's argument) or only what it holds inline (`false`). A
struct, enum or union passes its arguments for the parameters it holds at
a call boundary (`atCall`); an associated type that a binder's bound fixes
is its definition, in the binders' own frame. -/
partial def boundary (atCall : Std.HashMap String (Array Bool)) (binders : List Ty)
    (depth : Nat) (t : Ty) : List (Ty × Nat × Bool) :=
  let go := boundary atCall binders depth
  match t with
  | .fnPtr ps r _ =>
    let byValue := (ps.filter fun p => match p with | .lent .. => false | _ => true) ++ [r]
    byValue.map (fun u => (u, depth, false)) ++ (ps ++ [r]).flatMap go
  | .lent e _ | .array e _ | .slice e | .ptr e => go e
  | .tuple ts => ts.flatMap go
  | .adt k ts =>
    let own := (atCall[k]?).getD #[]
    let held := (ts.zip own.toList).filterMap fun (u, h) => if h then some (u, depth, false) else none
    held ++ ts.flatMap go
  | .assoc key m ts =>
    let fixed := match ts.head? with
      | some (.bound d i) => if d == depth then fixedValue binders i key m else none
      | _ => none
    match fixed with
    | some v => boundary atCall binders 0 v
    | none => ts.map (fun u => (u, depth, true)) ++ ts.flatMap go
  | .any _ b => boundary atCall binders (depth + 1) b
  | _ => []

/-- The parameters a call through a function pointer with parameters `ps`
and result `r` needs the layout of: those its by-value parameters and its
result hold inline (`fn.pointer.generic`). -/
def callBoundary (inline : Std.HashMap String (Array Bool)) (ps : List Ty) (r : Ty) : List Nat :=
  ((ps.filter fun p => match p with | .lent .. => false | _ => true) ++ [r]).flatMap fun u => (reach inline u).2

end Finite

/-- What a variable of a body may be bound to. -/
inductive VKind | any | int | float
  deriving BEq, Inhabited

/-- How a local name came to be, for the unused-name warnings
(`names.unused`): a parameter, a binding in the body, or a name that may
be used without being written (`self`, a `needs` entry, a named result). -/
inductive Origin | param | binding | exempt
  deriving BEq, Inhabited

structure Local where
  ty : Ty
  mode : Mode
  mutable : Bool
  /-- `let x;`: assigned later, with or without `mut` -/
  later : Bool := false
  origin : Origin := .binding
  deriving Inhabited

structure BCx where
  w : World
  fi : Nat
  sig : FnSig
  sc : TyScope
  deriving Inhabited

structure BSt where
  vars : Array (Option Ty) := #[]
  vkinds : Array VKind := #[]
  locals : Std.HashMap Nat Local := {}
  exprs : Array (Nat × Ty) := #[]
  /-- Selected call modes in an accessor body, used when it yields a place. -/
  resultModes : Std.HashMap Nat Mode := {}
  /-- Literal and negation checks wait for all uses to fix inferred types. -/
  literals : Array (Nat × Ty × Nat × Bool) := #[]
  /-- Each runtime comparison: its key, the comparison or chain it is a
  link of, the operands' type and whether it is an equality. -/
  comparisons : Array (Nat × Nat × Ty × Bool) := #[]
  negations : Array (Nat × Ty) := #[]
  requirements : Array (Nat × FnSig × Array Ty) := #[]
  /-- The calls among `requirements` that a macro's own code makes, which
  runs while the program is compiled (`macro.value.type`). -/
  macroCalls : Array (Nat × FnSig × Array Ty) := #[]
  /-- Each `require` call, with its type argument (`macro.require`). -/
  requireCalls : Array (Nat × Ty) := #[]
  /-- The `Some` types `let`s state that a `require` call's result is
  hidden in: their bounds are met at each use (`macro.require`). -/
  required : Array Ty := #[]
  /-- The explicit parameters of calls that take their defaults if the
  body leaves them unfixed: the variable, the default, the call
  (`gen.param.default.call`). -/
  callDefaults : Array (Ty × Option Ty × Nat) := #[]
  errors : Array (String × Nat) := #[]
  /-- the warnings (`unusedLocals`), which reject nothing -/
  warnings : Array (String × Nat) := #[]
  errorNodes : Array Nat := #[]
  /-- the loops around, innermost first: for `loop`, the variable of its
  value -/
  loops : List (Option Nat) := []
  /-- set while a template of a macro is checked: the variables of the
  macro's own code, declared before the template, and whether the code of
  a splice, which is the macro's own, is being checked -/
  template : Option (Std.HashSet Nat × Bool) := none
  /-- in a template of a declaration, the type each splice in type position
  places, by its node (`macro.template.splice`) -/
  spliced : Std.HashMap Nat Ty := {}
  /-- the type a compile-time value held in a local carries, by the local
  (`macro.value.identity`) -/
  carried : Std.HashMap Nat Ty := {}
  broke : List Bool := []
  /-- the `gives` block of each loop around, innermost first (`ops.loop.gives`) -/
  loopGives : List (Option Nat) := []
  /-- the tails `v # (p)` of loops' `else` blocks about to be checked, with
  the loop's `gives` (`ops.loop.gives`) -/
  exitTails : List (Nat × Option Nat) := []
  /-- the expression about to be checked is the function's result: an
  accessor's may end in a borrow (`fn.accessor`) -/
  result : Bool := false
  unsupported : Option String := none
  /-- checking logical code: a proposition, a quantifier, a proof -/
  logic : Bool := false
  /-- integer literals of logical code, `Nat`s unless fixed (`Int`s if
  negative) -/
  logicLiterals : Array (Ty × Bool) := #[]
  /-- the string and float literals of patterns, each by its spelling -/
  patternLiterals : Array String := #[]
  /-- the type each `let` link takes apart, by the link's node -/
  linkTypes : Array (Nat × Ty) := #[]
  /-- inside a guard: what it may not change, as a local and a field path:
  the scrutinee place, and the arm's bindings whole (`ops.match.order`) -/
  guarded : Array (Nat × List String) := #[]
  /-- the last call checked and the function it calls -/
  lastCall : Option (Nat × FnSig) := none
  /-- each `unfold!` of the body, by its call and the function it calls,
  for the access rules once the call's types are known
  (`logic.unfold.lookup`) -/
  unfolds : Array (Nat × FnSig) := #[]
  /-- each trait value built, its call, its type and its witnesses, for
  the checks of the witnesses once the body's types are known
  (`gen.any.construct`) -/
  constructions : Array (Nat × Ty × Array Ty) := #[]
  /-- the hidden types the body took apart, each a new generic parameter
  after the signature's, with what its bound gives it
  (`gen.any.destructure`) -/
  opened : Array Generic := #[]
  openedBounds : Array TraitApplication := #[]
  openedEqualities : Array Equality := #[]
  /-- each type taken apart: its parameter, the trait value type it came
  from, its binder there, the block or arm it is in scope in, and whether
  that has ended (`gen.any.scope`) -/
  openedAt : Array (Nat × Ty × Nat × Nat × Bool) := #[]
  /-- each opaque type of compile-time-only code: its parameter, the block
  it is in scope in, and whether that has ended (`gen.some.let`,
  `gen.some.identity`) -/
  scopedAt : Array (Nat × Nat × Bool) := #[]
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

abbrev B := ReaderT BCx (StateM BSt)

def file : B SFile := do return (← read).w.files[(← read).fi]!.src

def nameOf (tok : Nat) : B RDef := do
  return ((← read).w.files[(← read).fi]!.names[tok]?).getD .unresolved

/-- The scope written types are read in: the signature's, with the hidden
types taken apart so far after its parameters. -/
def scope : B TyScope := do
  let sc := (← read).sc
  return { sc with generics := sc.generics ++ (← get).opened, spliced := (← get).spliced }

/-- The bounds the body may use: the signature's, then those of the hidden
types taken apart. -/
def bounds : B (Array TraitApplication) := do
  return (← read).sig.bounds ++ (← get).openedBounds

def equalities : B (Array Equality) := do
  return (← read).sig.equalities ++ (← get).openedEqualities

def report (code : String) (n : Nat) : B Unit := do
  let f ← file
  modify fun s => { s with errors := s.errors.push (code, f.line n),errorNodes := s.errorNodes.push n }

/-- The result type a function's own body is checked against: a macro's
as written (`macro.value.code`). -/
def FnSig.ownRet (s : FnSig) : Ty := (s.written.map (·.2)).getD s.ret

/-- `return` or `?` in the code of a template, or a `break` or `continue`
that no loop of the template encloses (`macro.template.leave`): a template
is checked once, where the macro is declared, and cannot leave the function
of a use. Says whether it reported. -/
def templateLeaves (n : Nat) : B Bool := do
  match (← get).template with
  | some (_, false) =>
    report "P0273" n
    return true
  | _ => return false

/-- Check code that is not the code around it: a template in a macro's
code, or the code of a splice in a template. The loops around are not its
loops. -/
def apart (template : Option (Std.HashSet Nat × Bool)) (k : B Ty) : B Ty := do
  let was ← get
  modify fun s => { s with template, loops := [], broke := [], loopGives := [] }
  let t ← k
  modify fun s => { s with template := was.template, loops := was.loops, broke := was.broke,
                           loopGives := was.loopGives }
  return t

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
  | .array e n => return .array (← zonk e) n
  | .slice e => return .slice (← zonk e)
  | .adt k as => return .adt k (← as.mapM zonk)
  | .assoc k m as => return .assoc k m (← as.mapM zonk)
  | .ptr e => return .ptr (← zonk e)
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

def isInt : Ty → Bool | .int _ => true | _ => false
def isFloat : Ty → Bool | .float _ => true | _ => false

private partial def containsAssociated : Ty → Bool
  | .assoc .. => true
  | .adt _ args | .tuple args => args.any containsAssociated
  | .ptr t | .snap t | .slice t | .array t _ | .lent t _ => containsAssociated t
  | .arrow a b => containsAssociated a || containsAssociated b
  | .fnPtr ps r _ => ps.any containsAssociated || containsAssociated r
  | _ => false

/-- The value an implementation gives its associated member `member`, read
in the implementation's scope. -/
def implAssociatedValue (w : World) (i : TraitInstance) (member : String) : Option Ty := do
  let f := w.files[i.file]!.src
  let items ← f.child i.node "ItemList"
  let m ← (f.nodes items).find? fun m => f.kind m == "TypeItem" &&
    (f.child m "Ident").map f.text == some member
  let v ← (f.nodes m).find? fun c => isType (f.kind c)
  return readTy w {file := i.file, generics := i.generics, selfTy := some i.application.receiver} v

/-- What a `Model` implementation is written for, as far as it decides
whether a type keeps its structural model. -/
def modelHead : Ty → Option String
  | .adt k _ => some ("adt " ++ k)
  | .int n => some ("int " ++ n)
  | .char => some "char"
  | .bool => some "bool"
  | .nat => some "nat"
  | .logicInt => some "logicInt"
  | .prop => some "prop"
  | _ => none

/-- Whether some implementation of `Model` is written for the type's head:
its structural model then does not apply (`types.logical.model.replace`). -/
def replacedModel (w : World) (t : Ty) : Bool :=
  match w.lang.get? "model", modelHead t with
  | some model, some mine => w.instances.any fun i =>
      i.application.key == model && modelHead i.application.receiver == some mine
  | _, _ => false

mutual
/-- Each projection in a type whose implementation is a single
non-generic one, or the one the function is in, replaced by the value
that implementation gives it: what the trait solver cannot represent (a
logical associated type) still has the value of an exactly known
implementation. -/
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
        let heads := w.instances.filter fun i => (i.generics.isEmpty || own i) && i.application == goal
        let value := match heads.toList with
          | [i] => implAssociatedValue w i member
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
    | .snap e => .snap (go e)
    | .slice e => .slice (go e)
    | .array e n => .array (go e) n
    | .arrow a b => .arrow (go a) (go b)
    | .fnPtr ps r ext => .fnPtr (ps.map go) (go r) ext
    | .lent e m => .lent (go e) m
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
  | .nat | .logicInt | .prop | .proof | .arrow .. | .snap _ => some t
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
  | .error _ => return directProjection cx.w cx.sig 65 t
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
  | .unknown, _ | _, .unknown | .error, _ | _, .error => return true
  | .var i, .var j =>
    if i == j then return true
    let (ki, kj) := ((← get).vkinds[i]!, (← get).vkinds[j]!)
    if ki == .any then
      bind i b
      return true
    if kj == .any || ki == kj then
      bind j a
      return true
    return false
  | .var i, t | t, .var i =>
    match (← get).vkinds[i]! with
    | .any =>
      bind i t
      return true
    | .int =>
      if isInt t || t == .nat || t == .logicInt then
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
  | .array x n, .array y m =>
    let ok ← unify x y
    return ok && (n == m || n.isNone || m.isNone)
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
  | .ptr x, .ptr y | .snap x, .snap y => unify x y
  | .nat, .nat | .logicInt, .logicInt | .prop, .prop => return true
  -- a proposition is outside a proof type's identity
  | .proof, .proof => return true
  | .arrow a b, .arrow c d => return (← unify a c) && (← unify b d)
  | .param i, .param j => return i == j
  -- trait value types: binders by position, bounds in their order
  | .any xs a, .any ys b => return (← unifyLists xs ys) && (← unify a b)
  | .hidden xs f, .hidden ys g => if f != g then return false else unifyLists xs ys
  | .trait k xs, .trait l ys => if k != l then return false else unifyLists xs ys
  | .hiddenValue x, .hiddenValue y => unify x y
  -- `fn.pointer.extern`: nothing converts between the two
  | .fnPtr xs a e, .fnPtr ys b f =>
    if e != f then return false else return (← unifyLists xs ys) && (← unify a b)
  | .lent x m, .lent y n => if m != n then return false else unify x y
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

/-- In logical code, whether a value of type `found` may stand where a value
of `expected` is: a runtime value stands for its model, part by part in a
tuple. The model of a runtime struct, enum, array, slice or parameter is
not computed here yet, so such a value stands for any. -/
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
    return (w.adts[k]?).any fun a => !hasClass w a.file a.node "Logical"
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

/-- What an expression is found to be, against what it is expected to be
(`P0200`). An expression that does not return agrees with any. -/
partial def expect (n : Nat) (found : Ty) (exp : Option Ty) : B Unit := do
  let some e := exp | return
  -- a projection known here is its value, as `<u32 as Model>::M` is `Nat`
  -- (`types.logical.model.replace`)
  let e ← resolvedType e
  let found ← resolvedType found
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
  if logic && (← standsFor found e) then return
  report "P0200" n

/-- Check logical code. -/
def logical {α : Type} (k : B α) : B α := do
  let was := (← get).logic
  modify fun s => { s with logic := true }
  let a ← k
  modify fun s => { s with logic := was }
  return a

/-- Whether the code being checked runs when the program runs: not a
macro's own code, nor a compile-time-only function's, nor a splice in a
template of either (`macro.fn`). -/
def codeThatRuns : B Bool := do
  let own := (← read).sig.isMacro || (← read).sig.compileTime
  let inTemplateCode := match (← get).template with
    | some (_, inSplice) => !inSplice
    | none => false
  return !own || inTemplateCode

/-- A call with generic arguments, whose bounds are checked once its
arguments are known, and which is noted where a macro's own code makes
it. -/
def noteRequirement (n : Nat) (s : FnSig) (vs : Array Ty) : B Unit := do
  let own := !(← codeThatRuns)
  modify fun st => { st with
    requirements := st.requirements.push (n, s, vs)
    macroCalls := if own then st.macroCalls.push (n, s, vs) else st.macroCalls }

/-- Whether `t` mentions a type parameter among `gens` outside every code
type (`macro.value.type`). -/
partial def opaqueParam (code : List String) (gens : Array Generic) : Ty → Bool
  | .param i => (gens[i]?.map (·.kind)) == some .type
  | .adt k args => !code.contains k && args.any (opaqueParam code gens)
  | .tuple l | .assoc _ _ l | .trait _ l | .hidden l _ => l.any (opaqueParam code gens)
  | .array t _ | .slice t | .ptr t | .snap t | .hiddenValue t | .lent t _ => opaqueParam code gens t
  | .arrow a b | .equal a b => opaqueParam code gens a || opaqueParam code gens b
  | .any l t | .fnPtr l t _ => l.any (opaqueParam code gens) || opaqueParam code gens t
  | _ => false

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

/-- A call of the one member of the operator trait that is the language
item `item`, on operands of these types, each its model
(`ops.trait.logic`); none when the standard library does not declare the
trait. -/
def logicMember (n : Nat) (item : String) (operands : List Ty) : B (Option Ty) := do
  let w := (← read).w
  let some key := w.lang.get? item | return none
  let some members := w.traitMembers[key]? | return none
  let #[fid] := members | return none
  let f := w.fns[fid]!
  if f.params.size != operands.length then return none
  let vs ← f.generics.mapM fun _ => fresh
  for (i, t, p) in (List.range operands.length).zip (operands.zip f.params.toList) do
    let t ← scalarModel t
    -- `Self`, then the trait's parameters, `Rhs`
    if let some v := vs[i]? then let _ ← unify v t
    let _ ← unify (p.ty.subst vs) t
  modify fun st => { st with lastCall := some (n, f) }
  noteRequirement n f vs
  return some (f.ret.subst vs)

/-- Fresh variables for the generic parameters of a declaration. -/
def instantiate (gens : Array Generic) : B (Array Ty) :=
  gens.mapM fun _ => fresh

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

/-- The arguments of struct or enum `key` built or matched where `exp` is
expected: those of its structural model if `exp` is one, with `true`;
fresh ones otherwise. -/
def adtArguments (key : String) (gens : Array Generic) (exp : Option Ty) : B (Array Ty × Option View) := do
  if let some e := exp then
    if let some (k, ts, v) ← modelView e then
      if k == key then return (ts.toArray, some v)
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

/-- What a constructor expects where logical code expects a structural
model: that model; nothing otherwise. -/
def modelExpected (exp : Option Ty) : B (Option Ty) := do
  let some e := exp | return none
  if !(← get).logic then return none
  return if (← modelView e).isSome then some e else none

/-- Whether a parameter occurs in an ordinary parameter's type, outside any
associated type (`fn.contract.determined`). -/
partial def occurs (i : Nat) : Ty → Bool
  | .param j => i == j
  | .tuple ts | .adt _ ts | .hidden ts _ | .trait _ ts | .opaqueTy _ _ ts => ts.any (occurs i)
  | .array e _ | .slice e | .ptr e | .snap e | .hiddenValue e | .lent e _ => occurs i e
  | .arrow a b | .equal a b => occurs i a || occurs i b
  | .any bs b | .fnPtr bs b _ => bs.any (occurs i) || occurs i b
  | _ => false

/-- The explicit parameters of a call that no written argument fixes. One
that a `needs` or `gives` entry mentions takes its default now; the others
take theirs if the body leaves them unfixed (`gen.param.default.call`). -/
def callDefaults (n : Nat) (s : FnSig) (vs : Array Ty) (start : Nat) : B (Array Ty) := do
  let cx ← read
  let sc : TyScope := {file := s.file, generics := s.generics, selfTy := s.owner, traitContext := s.traitContext}
  let mut vs := vs
  for i in [start:s.writtenGenerics] do
    let g := s.generics[i]!
    if g.kind != .type then continue
    if s.params.any (fun p => occurs i p.ty) || s.writtenReceiver.any (occurs i) then continue
    let default := g.default.map fun d => (readTy cx.w sc d).subst vs
    if g.inContract then
      if let some d := default then
        vs := vs.set! i d
        continue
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
  let some written := written | return ← callDefaults n s vs offset
  let given := f.nodes written
  let missingDefault := (s.generics.extract (offset + min given.size own) s.writtenGenerics).any (·.default.isNone)
  if given.size > own || (given.size < own && missingDefault) then report "P0201" written
  for i in [:min given.size own] do
    let g := given[i]!
    if s.generics[offset+i]!.kind == .type then
      if !isType (f.kind g) then
        report "P0209" g
        vs := vs.set! (offset+i) .error
      else
        for (code,pos) in typeErrors cx.w cx.fi g (some (← scope)) do report code pos
        vs := vs.set! (offset+i) (readTy cx.w (← scope) g)
  callDefaults n s vs (offset + min given.size own)

/-- Explicit arguments on a function/method name bind that declaration's own
parameters. Enclosing implementation parameters still come from its receiver.
The CST attaches these arguments directly to the final path segment. -/
def callTypes (n : Nat) (s : FnSig) : B (Array Ty) := do
  let f ← file
  let written := if f.kind n == "MethodCall" then f.child n "GenericArgs"
    else ((f.nodes n)[0]?.bind fun callee =>
      if f.kind callee == "QualifiedExpr" then f.child callee "GenericArgs"
      else (segments f callee).2)
  genericArguments n s written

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

def blockLike : List String := ["IfExpr", "MatchExpr", "WhileExpr", "LoopExpr", "ForExpr", "UsingExpr", "Block"]

/-- The struct, enum or union a type is, with its arguments. -/
def adtOf (t : Ty) : B (Option (Adt × List Ty)) := do
  match ← shallow t with
  | .adt k as => return ((← read).w.adts[k]?).map (·, as)
  | _ => return none

def isPatternKind (k : String) : Bool :=
  ["WildPat", "IdentPat", "LitPat", "RefPat", "TuplePat", "PathPat",
   "TupleStructPat", "StructPat", "RestPat", "WitnessPat", "BindPat", "OrPat",
   "RangePat", "SlicePat", "ParenPat"].contains k

/-- The first segment's and the last segment's tokens of a path. -/
def pathToks (f : SFile) (n : Nat) : Array Nat := (segments f n).1

/-! ## What the arms of a match cover

The reference model of `types/src/check/patterns.rs`: the patterns of a
`match` read as `Usefulness` reads them (`ops.match.exhaustive`,
`ops.match.unreachable`). -/

/-- The value of a constant a pattern names, or of a literal. -/
inductive ConstValue
  | int (v : Int)
  | char (c : Nat)
  | bool (b : Bool)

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

/-- The value of a lexer-validated character literal's body. -/
def charBody : List Char → Option Nat
  | ['\\', 'n'] => some 10
  | ['\\', 'r'] => some 13
  | ['\\', 't'] => some 9
  | ['\\', '0'] => some 0
  | ['\\', c] => if ['\\', '\'', '"'].contains c then some c.toNat else none
  | '\\' :: 'x' :: digits => some (hexDigits digits)
  | '\\' :: 'u' :: '{' :: rest => some (hexDigits (rest.takeWhile (· != '}')))
  | [c] => some c.toNat
  | _ => none
where
  hexDigits (cs : List Char) : Nat :=
    cs.foldl (fun n c => if c == '_' then n else
      16 * n + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0

/-- A character or byte literal token's value: a byte is an integer. -/
def charLiteral (text : String) : Option ConstValue :=
  let byte := text.startsWith "b"
  let cs := (if byte then text.toList.drop 1 else text.toList)
  match cs with
  | '\'' :: rest =>
    (charBody rest.dropLast).map fun (v : Nat) => if byte then ConstValue.int (Int.ofNat v) else ConstValue.char v
  | _ => none

/-- A literal token's value, negated if `negative`. -/
def tokenValue (f : SFile) (tok : Nat) (negative : Bool) : Option ConstValue :=
  match f.kind tok with
  | "Int" => do
    let v ← intValue (f.text tok)
    if v ≥ 2 ^ 127 then none
    else some (.int (if negative then -(v : Int) else v))
  | "Char" => if negative then none else charLiteral (f.text tok)
  | "True" => if negative then none else some (.bool true)
  | "False" => if negative then none else some (.bool false)
  | _ => none

/-- The value of a constant whose initializer is a literal, a negated
literal, or names another such constant. -/
def constValue (key : String) : B (Option ConstValue) := do
  let w := (← read).w
  let mut key := key
  for _ in [0:64] do
    let some (fi, node) := w.locate key | return none
    let tf := w.files[fi]!
    let f := tf.src
    if f.kind node != "ConstItem" then return none
    let afterEq := (f.children node).toList.dropWhile (fun c => f.kind c != "Eq")
    let some init := afterEq.find? (fun c => !f.isToken c) | return none
    match f.kind init with
    | "PrefixExpr" =>
      if !f.has init "Minus" then return none
      let some lit := (f.children init).find? (fun c => f.kind c == "Lit") | return none
      let some tok := (f.children lit)[0]? | return none
      return tokenValue f tok true
    | "Lit" =>
      let some tok := (f.children init)[0]? | return none
      return tokenValue f tok false
    | "PathExpr" =>
      let some seg := ((f.children init).filter (fun c => f.kind c == "PathSeg")).back? | return none
      let some tok := (f.children seg).find? (fun c => f.kind c == "Ident") | return none
      match tf.names[tok]? with
      | some (.item next) => key := next
      | _ => return none
    | _ => return none
  return none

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
def literalValue (f : SFile) (p : Nat) : Option ConstValue := do
  let tok ← (f.children p).find? (fun c => f.kind c != "Minus")
  tokenValue f tok (f.has p "Minus")

/-- The value of a range end: a literal or a constant. -/
def endValue (f : SFile) (e : Nat) : B (Option ConstValue) := do
  match f.kind e with
  | "LitPat" => return literalValue f e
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
  | .array e n => return .slice e n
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
    let c ← match literalValue f p with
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
  if let .array _ (some n) := st then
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

/-- The arms of a `match` on a value of type `subject`: every value is
matched by an unguarded arm, and every arm and alternative matches a value
the ones before it do not. -/
def checkArms (n : Nat) (subject : Ty) (arms : Array Nat) : B Unit := do
  let f ← file
  match ← shallow subject with
  -- which arms a proof has is its proposition's (`logic.prop.match.proof`)
  | .proof | .unknown | .error | .var _ | .param _ => return
  | _ => pure ()
  let mut rows : List Usefulness.Pat := []
  for arm in arms do
    if f.kind arm != "MatchArm" then continue
    let some p := (f.nodes arm).find? (fun c => isPatternKind (f.kind c)) | continue
    let (pat, isOpaque) ← (lowerPat p subject).run false
    if !isOpaque then reachable p pat rows subject
    if !f.has arm "If" then rows := rows ++ [pat]
  if ← usefulAfter rows .wild subject then report "P0214" n

/-- Whether a declaration says `!Discard` (`types.class.discard`). -/
def adtNotDiscard (w : World) (a : Adt) : Bool :=
  let tf := w.files[a.file]!
  let f := tf.src
  (((f.child a.node "Bounds").map f.nodes).getD #[]).any fun b =>
    f.kind b == "Bound" && f.has b "Bang" &&
      ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).any fun tok =>
        match tf.names[tok]? with
        | some (.builtin _ "Discard") | some (.planned _ "Discard") => true
        | _ => false

/-- Whether a type parameter is bounded `?Discard`. -/
def genericMaybeLinear (tf : TFile) (g : Generic) : Bool :=
  let f := tf.src
  g.maybeLinear || g.boundNodes.any fun b =>
    f.has b "Question" &&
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

mutual
/-- The first linear part a by-value pattern leaves under `_` or `..`
(`ops.pat.linear`): where. -/
partial def droppedPart (p : Nat) (t : Ty) : B (Option Nat) := do
  let f ← file
  let subs := patternsIn f p
  match f.kind p with
  | "WildPat" => return if ← linearTy t then some p else none
  | "ParenPat" | "WitnessPat" =>
    match subs[0]? with
    | some s => droppedPart s t
    | none => return none
  | "OrPat" =>
    for s in subs do
      if let some at_ ← droppedPart s t then return some at_
    return none
  | "TuplePat" =>
    let .tuple parts ← shallow t | return none
    positionalDropped subs parts
  | "TupleStructPat" | "PathPat" =>
    match ← shapeOf t with
    | .variants vs =>
      let some (_, i) ← variantOf f p | return none
      let some parts := vs[i]? | return none
      positionalDropped subs parts
    | .single parts => positionalDropped subs parts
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
        if let some at_ ← droppedPart sub parts[i]! then return some at_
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
        if len.any (· > written) then
          if ← linearTy elem then return some s
      else if f.kind s != "BindPat" then
        if let some at_ ← droppedPart s elem then return some at_
    return none
  | _ => return none

partial def positionalDropped (subs : Array Nat) (parts : List Ty) : B (Option Nat) := do
  let f ← file
  let rest := subs.findIdx? (fun s => f.kind s == "RestPat")
  let written := subs.size - (if rest.isSome then 1 else 0)
  if written > parts.length || (rest.isNone && written != parts.length) then return none
  for (s, i) in subs.zipIdx do
    match rest with
    | some r =>
      if i == r then
        for k in [r:r + (parts.length - written)] do
          if ← linearTy parts[k]! then return some s
      else
        let at_ := if i > r then parts.length - (subs.size - i) else i
        if let some found ← droppedPart s parts[at_]! then return some found
    | none =>
      if let some found ← droppedPart s parts[i]! then return some found
  return none
end

/-- Whether values of a type are copied rather than moved. -/
partial def copyTy (t : Ty) : B Bool := do
  match ← shallow t with
  | .int _ | .float _ | .bool | .char | .never | .ptr _ | .fnPtr .. => return true
  | .tuple ts => ts.allM copyTy
  | .array e _ => copyTy e
  | .adt key _ => return ((← read).w.adts[key]?).any (·.copy)
  | .opaqueTy key k _ => return (← opaqueSigOf key k).any (·.copy)
  | .param i =>
    let cx ← read
    let some g := (← scope).generics[i]? | return false
    let tf := cx.w.files[(← scope).file]!
    return g.copyClass || g.boundNodes.any fun b =>
      ((tf.src.child b "PathType").bind (fun p => (segments tf.src p).1.back?)).any fun tok =>
        match tf.names[tok]? with
        | some (.builtin _ "Copy") | some (.planned _ "Copy") => true
        | _ => false
  | _ => return false

/-- The fields a place selects from its root, outermost last; an index
selects an unknown part, so the path stops before it. -/
partial def placePath (f : SFile) (e : Nat) (acc : List String := []) : List String :=
  match f.kind e with
  | "FieldExpr" =>
    let acc := match (f.children e).find? (fun c => f.kind c == "Ident" || f.kind c == "Int") with
      | some tok => f.text tok :: acc
      | none => acc
    match (f.nodes e)[0]? with
    | some i => placePath f i acc
    | none => acc
  | "IndexExpr" =>
    match (f.nodes e)[0]? with
    | some i => placePath f i []
    | none => []
  | "ParenExpr" | "WithPerms" | "ByExpr" =>
    match (f.nodes e)[0]? with
    | some i => placePath f i acc
    | none => acc
  | _ => acc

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

/-- A pattern that consumes its scrutinee leaves no linear part under `_`
or `..` (`ops.pat.linear`). -/
def requireKept (p : Nat) (t : Ty) (consumed : Bool) : B Unit := do
  -- logical values are models, copied and dropped freely
  if !consumed || (← get).logic then return
  if let some at_ ← droppedPart p t then report "P0245" at_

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

/-- Whether a run-time condition states a proposition a name can prove
(`ops.match.named`): a comparison, `&&`, `||` or `!` of such, a `bool`
place or literal, or `matches!`. A call states none. -/
partial def statesProp (f : SFile) (n : Nat) : Bool :=
  match f.kind n with
  | "Lit" | "PathExpr" | "FieldExpr" | "MatchesExpr" | "ChainExpr" => true
  | "ParenExpr" | "NamedCond" | "PrefixExpr" =>
    match (f.nodes n)[0]? with
    | some c => statesProp f c
    | none => false
  | "BinExpr" =>
    let op := operator f n
    if ["<", "<=", ">", ">=", "==", "!=", "===", "!=="].contains op then true
    else if op == "&&" || op == "||" then (f.nodes n).all (statesProp f)
    else false
  | _ => false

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
    if !statesProp f g then report "P0244" h


/-- Read the trait application arguments without choosing a receiver. -/
def traitArguments (w : World) (sc : TyScope) (key : String) (qualifier : Nat)
    (written : Option Nat) : B (Option (Array Ty)) := do
  let f ← file
  let given := argNodes f written
  let parameters := traitGenerics w key
  if given.size != parameters.size then
    report "P0201" qualifier
    return none
  let mut arguments := #[]
  for (argument,parameter) in given.zip parameters do
    if parameter.kind == .logical then
      arguments := arguments.push (readTraitArgument w sc (some parameter) argument)
    else if !isType (f.kind argument) then
      report "P0209" argument
      arguments := arguments.push .error
    else
      for (code,pos) in typeErrors w sc.file argument (some sc) do report code pos
      arguments := arguments.push (readTy w sc argument)
  return some arguments


def rememberCallMode (n : Nat) (mode : Mode) : B Unit := do
  if (← read).sig.retMode != .val then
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
`Deed` are logical code (`perm.deed`); a type that checking finds is not
`Deed` keeps its indices unchecked. -/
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
  if ["FieldExpr", "IndexExpr", "ParenExpr", "WithPerms", "ByExpr"].contains (f.kind n) then
    resultBase f (f.nodes n)[0]!
  else n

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
def narrows (src dst : String) : Bool :=
  let w := fun (n : String) => if n.endsWith "size" then (32, 64)
    else ((n.drop 1).toString.toNat!, (n.drop 1).toString.toNat!)
  let fmax := (w src).2
  let tmin := (w dst).1
  match signed src, signed dst with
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
    match ← recorded base with
    | some (.array ..) | some (.slice _) =>
      let whole := parts[1]?.any fun i => f.kind i == "RangeExpr" && (f.nodes i).isEmpty
      return (if whole then 1 else 0)
    | some .unknown | some .error | none => return 1
    | _ => return 2
  | _ => return 1

/-- `ops.by.operands`: whether an operand has a name in logic. -/
partial def byNamed (f : SFile) (n : Nat) : Bool :=
  match f.kind n with
  | "PathExpr" | "Lit" => true
  | "CastExpr" => byNamed f (f.nodes n)[0]!
  | "ParenExpr" | "FieldExpr" | "IndexExpr" | "BinExpr" | "RangeExpr" | "PrefixExpr" =>
    (f.nodes n).all (byNamed f)
  | "ByExpr" => byNamed f (f.nodes n)[0]!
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

/-- The tail `v # (p, ..)` or `v # {h: p}` of a loop's `else` block, which
passes the loop's entries at its exit (`ops.loop.gives`): a `#` list after
an expression that is not a call. A call's own entries stay its. -/
def exitTail (f : SFile) (block : Nat) : Option Nat := do
  let last ← (f.nodes block).back?
  let e ← if f.kind last == "ExprStmt" then
      if f.has last "Semi" then none else (f.nodes last)[0]?
    else some last
  let v ← (f.nodes e)[0]?
  if f.kind e == "WithPerms" && !["CallExpr", "MethodCall"].contains (f.kind v) then some e
  else none

/-- The open names `t` mentions (`gen.any.closed`), each once, in the order
met: a type parameter or `Self` of a trait not bounded `Closed` (`true`),
or a logical parameter not bounded `Closed` (`false`). A trait value
type's own binders are not names of the context. -/
partial def openNames (t : Ty) (out : Array (Ty × Bool) := #[]) : B (Array (Ty × Bool)) := do
  match ← zonk t with
  | t@(.param i) =>
    let some g := (← scope).generics[i]? | return out
    if !g.closed && !out.any (·.1 == t) then return out.push (t, g.kind != .logical)
    return out
  | .tuple ts | .adt _ ts | .assoc _ _ ts | .hidden ts _ | .trait _ ts | .opaqueTy _ _ ts => ts.foldlM (fun o t => openNames t o) out
  | .array e _ | .slice e | .ptr e | .snap e | .hiddenValue e | .lent e _ => openNames e out
  | .arrow a b | .equal a b => openNames b (← openNames a out)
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
  -- and the opaque types of compile-time-only code made in it
  let ends := ((← get).scopedAt.filter fun (_, s, ended) => !ended && s == sc).map
    fun (i, s, e) => (i, Ty.error, 0, s, e)
  let ending := ending ++ ends
  if ending.isEmpty then return
  modify fun st => { st with
    openedAt := st.openedAt.map fun o@(i, a, b, s, _) => if s == sc then (i, a, b, s, true) else o
    scopedAt := st.scopedAt.map fun o@(i, s, _) => if s == sc then (i, s, true) else o }
  if ← mentionsOpened ending value then report "P0254" at_
  let f ← file
  let next := f.elems[sc]!.next
  for (d, l) in (← get).locals.toList do
    if d < sc || d >= next then
      if ← mentionsOpened ending l.ty then report "P0254" at_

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

/-- In compile-time-only code each of these opaque types ends with the
block it is made in (`gen.some.let`): each value there may hide a type of
its own. -/
def scopeToBlock (params : Array Ty) : B Unit := do
  if ← codeThatRuns then return
  let some sc := (← get).lexicalBlock | return
  for p in params do
    if let .param i := p then
      modify fun st => { st with scopedAt := st.scopedAt.push (i, sc, false) }

/-- `t` with each opaque type of function `key` replaced by its type in
`by_`, whatever its arguments. -/
partial def opaquesAs (key : String) (by_ : Array Ty) : Ty → Ty
  | t@(.opaqueTy g k as) =>
    if g == key then (by_[k]?).getD t else .opaqueTy g k (as.map (opaquesAs key by_))
  | .tuple ts => .tuple (ts.map (opaquesAs key by_))
  | .adt k ts => .adt k (ts.map (opaquesAs key by_))
  | .assoc k m ts => .assoc k m (ts.map (opaquesAs key by_))
  | .array e n => .array (opaquesAs key by_ e) n
  | .slice e => .slice (opaquesAs key by_ e)
  | t => t

/-- The result `t` of a call at `n` of the compile-time-only function `s`
at `vs`: each opaque type of its `Some` result is a type of this call
alone, in scope until the end of the block that holds the call, with its
binder's bound at the call's arguments (`gen.some.identity`). -/
def callOpaques (n : Nat) (s : FnSig) (vs : Array Ty) (t : Ty) : B Ty := do
  let w := (← read).w
  let key := keyOf w.files[s.file]! s.node
  let f ← file
  let first := (← scope).generics.size
  let by_ := (Array.range s.opaques.size).map fun k => Ty.param (first + k)
  for (o, k) in s.opaques.zipIdx do
    let g : Generic := {
      decl := f.elems.size + 1 + first + k
      name := o.name
      kind := .type
      copyClass := o.copy
      maybeLinear := o.maybeLinear
      logical := o.logical }
    modify fun st => { st with opened := st.opened.push g }
  let fi := (← read).fi
  for o in s.opaques do
    for b in o.bounds do
      let receiver := opaquesAs key by_ (b.receiver.subst vs)
      let arguments := b.arguments.map fun a => opaquesAs key by_ (a.subst vs)
      let app : TraitApplication := { key := b.key, receiver, arguments }
      modify fun st => { st with openedBounds := st.openedBounds.push app }
    for e in o.equalities do
      let projection := opaquesAs key by_ (e.projection.subst vs)
      let value := opaquesAs key by_ (e.value.subst vs)
      let eq : Equality := { projection, value, file := fi, node := n }
      modify fun st => { st with openedEqualities := st.openedEqualities.push eq }
  scopeToBlock by_
  return opaquesAs key by_ t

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
    scopeToBlock opened
    vars := vars ++ [fresh_]
    params := params ++ [opened]
  return some ((somesReplaced t vars).1, (somesReplaced t params).1)

/-- A type in a template: written, or placed by a splice. -/
def isTemplateType (k : String) : Bool := k == "Splice" || isType k

/-- The body of a filler: a block of code, or a list of declarations or
fields. -/
def isFillBody (k : String) : Bool := ["Block", "ItemList", "FieldList"].contains k

/-- Where a value a declaration template places stands
(`macro.template.splice`). -/
inductive Among | items | fields | members (self : Ty)

mutual

/-- An expression against what it is expected to be. -/
partial def expr (n : Nat) (exp : Option Ty) : B Ty := do
  let res := (← get).result
  modify fun s => { s with result := false }
  let t ← exprInner n exp res
  let t ← resolvedType t
  -- in logical code, `unreachable(p)` is a value of the type expected
  -- where it stands (`logic.unreachable.logic`)
  let t ← match exp with
    | some e => if (← get).logic && t == .never && (← callsUnreachable n) then pure e else pure t
    | none => pure t
  if res && (← read).sig.retMode != .val && t != .never && t != .error then
    if ["PathExpr", "CallExpr", "MethodCall", "FieldExpr", "IndexExpr", "WithPerms", "Lit",
        "StructExpr", "ArrayExpr", "RepeatExpr", "BinExpr", "ChainExpr", "PrefixExpr", "CastExpr"].contains ((← file).kind n) then
      checkYieldedPlace n ((← read).sig.retMode == .mut)
  -- what is expected of an expression whose type is not known takes that
  if t == .unknown then
    if let some e := exp then let _ ← unify e .unknown
  record n t
  return t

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
    let t ← match parts[0]? with
      | some e => expr e none
      | none => pure .unknown
    expect n t exp
    return t
  -- `snap!(x)` in logical code: the snapshot of the place's value, a
  -- `Snap<T>` (`logic.capture`)
  | "SnapExpr" =>
    if !(← get).logic then return .unknown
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
        if let .fnPtr _ _ ext ← shallow e then
          if let some last := (pathToks f n).back? then
            if let .item key ← nameOf last then
              if let some i := (← read).w.fnOf[key]? then
                return ← functionPointer n last (← read).w.fns[i]! ext e
    let t ← pathValue n (← modelExpected exp)
    expect n t exp
    return t
  | "TupleExpr" =>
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
    let t := Ty.array elem (some parts.size)
    expect n t exp
    return t
  | "RepeatExpr" =>
    let elem ← expr parts[0]! none
    let length := parts[1]!
    let _ ← expr length (some (.int "usize"))
    let nElems := if f.kind length == "Lit" then
      ((f.children length)[0]?).bind (intValue ∘ f.text)
      else none
    let t := Ty.array elem nElems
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
    if f.kind head == "MethodCall" then
      unsupported "using with a method head requires the lending or scope protocol"
      return .unknown
    let t ← expr head none
    let _ ← unify t .unknown
    if let some p := pat then pattern p .unknown .val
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
      -- in a macro it is the template that would leave a loop of the use
      -- (`macro.template.leave`), reported under a code of its own
      if !(← templateLeaves n) then report "P0212" n
      if let some p := value then let _ ← expr p none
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
      if !(← templateLeaves n) then report "P0212" n
    return .never
  | "ReturnExpr" =>
    if ← templateLeaves n then
      -- the function a use sits in is not known here
      if let some p := parts[0]? then let _ ← expr p none
      return .never
    let ret := (← get).ret.getD (← read).sig.ownRet
    match parts[0]? with
    | some p => let _ ← exprR p (some ret) true
    | none => expect n unit (some ret)
    return .never
  | "BinExpr" => binary n exp
  | "ChainExpr" => chain n exp
  | "PrefixExpr" => prefixExpr n exp
  | "CastExpr" => cast n exp
  | "AssignExpr" => assign n exp
  | "CallExpr" => call n exp
  | "TemplateExpr" =>
    -- a template is a value of type `Expr<U>` where its code is an
    -- expression of type `U`, and is checked once, here (`macro.template`,
    -- `macro.value.code`)
    if !(← read).sig.isMacro && !(← read).sig.compileTime then
      report "P0271" n
      return .error
    -- a template of declarations (`macro.template`)
    if let some e := exp then
      if (← declarationType e).isSome then return ← declarationTemplate n e
    let some key := (← read).w.lang["macros.expr"]? | return .error
    -- the type of the code: the `U` of the `Expr<U>` expected
    let inner : Option (Option Ty) ← match exp with
      | none => pure (some none)
      | some e =>
        match ← shallow e with
        | .adt k [x] => pure (if k == key then some (some x) else none)
        | .var _ | .unknown | .error => pure (some none)
        | _ => pure none
    let some inner := inner | do
      report "P0276" n
      return .error
    let some code := parts[0]? | return .error
    let outer : Std.HashSet Nat := (← get).locals.fold (fun acc d _ => acc.insert d) {}
    let t ← apart (some (outer, false)) (expr code inner)
    return .adt key [t]
  | "Splice" =>
    -- `$e`: the macro's own code, whose value is placed in the template
    -- (`macro.template.splice`). An `Expr<U>` is code of type `U`; a value
    -- of a literal type is the literal that builds it.
    let some code := parts[0]? | return .error
    let some (outer, _) := (← get).template | return ← expr code none
    let t ← apart (some (outer, true)) (expr code none)
    let t ← shallow t
    let key := (← read).w.lang["macros.expr"]?
    let placed : Option Ty := match t with
      | .adt k [x] => if some k == key then some x else none
      | .int _ | .bool | .char | .var _ => some t
      | _ => none
    match placed, t with
    | some placed, _ =>
      expect code placed exp
      return placed
    | none, .unknown | none, .error => return t
    | none, _ =>
      report "P0275" code
      return .error
  | "Fill" => fill n exp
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
      | some i => callSig n w.fns[i]! false exp
      | none =>
        report "P0270" last
        unknownArgs n
        return .error
    | .unresolved =>
      unknownArgs n
      return .unknown
    | _ =>
      report "P0270" last
      unknownArgs n
      return .error
  | "MethodCall" => methodCall n exp
  | "FieldExpr" =>
    -- `self.$f` in a template (`macro.value.identity`)
    let afterDot := (f.children n).toList.dropWhile (fun c => f.kind c != "Dot")
    if let some s := afterDot.find? (fun c => f.kind c == "Splice") then
      let t ← splicedField n parts[0]! s
      expect n t exp
      return t
    let t ← fieldOf n
    expect n t exp
    return t
  | "StructExpr" => structLit n exp
  | "IndexExpr" =>
    let base ← expr parts[0]! none
    let i := parts[1]!
    -- in logical code an array, a slice or std's `List` is indexed by a
    -- `Nat`, as `List`'s `get` (`logic.index`)
    let w := (← read).w
    if (← get).logic && f.kind i != "RangeExpr" && w.lang.contains "list.get" then
      let elem ← match ← shallow base with
        | .array e _ | .slice e => pure (some e)
        | .adt k [e] => pure (if w.lang.get? "list" == some k then some e else none)
        | _ => pure none
      if let some e := elem then
        let _ ← expr i (some .nat)
        expect n e exp
        return e
    -- arrays and slices are indexed by `usize`; what else is indexed, and
    -- by what, is its `Index` implementation's (`ops.index`)
    let (idx, t) ← match ← shallow base with
      | .array e _ => pure (Ty.int "usize", e)
      | .slice e => pure (Ty.int "usize", e)
      | .error => pure (Ty.unknown, Ty.error)
      | _ => pure (Ty.unknown, Ty.unknown)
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
  | "MatchesExpr" => matchesForm n exp
  | "RefExpr" =>
    if res && (← read).sig.retMode != .val then
      let place := parts[0]!
      let t ← exprR place exp false
      let mode := if f.has n "Mut" then Mode.mut else .shr
      checkYieldedPlace place (mode == .mut && mode == (← read).sig.retMode)
      if mode != (← read).sig.retMode then report "P0202" n
      return t
    else
      -- a borrow is not a value (`values.second-class`)
      report "P0211" n
      let _ ← expr parts[0]! none
      return .error
  | "TryExpr" =>
    let _ ← templateLeaves n
    let _ ← expr parts[0]! none
    return .unknown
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
          if let some pat := (f.nodes p).find? (fun c => isPatternKind (f.kind c)) then
            pattern pat ty .val
      if let some body := parts.find? (fun c => f.kind c != "Params") then
        let _ ← expr body (some .prop)
    expect n .prop exp
    return .prop
  | "Hole" =>
    if let some t := exp then
      if (← shallow t) == .proof then return .proof
    return .unknown
  -- `unfold!(f(args))`: a logical term of `f`'s result type, one layer
  -- of `f`'s body at `args` (`logic.unfold.application`)
  | "UnfoldExpr" =>
    let some c := parts[0]? | return .error
    if !(← get).logic then
      report "P0213" n
      logical (discard <| expr c none)
      return .error
    let t ← logical (expr c exp)
    if f.kind c != "CallExpr" && f.kind c != "MethodCall" then
      report "P0249" c
      return .error
    if let some (m, sig) := (← get).lastCall then
      if m == c then
        modify fun st => { st with unfolds := st.unfolds.push (c, sig) }
        -- a trait member's body is its implementation's, chosen by the
        -- access rules (`logic.unfold.lookup`)
        let w := (← read).w
        let hasBody := sig.traitOwner.isSome ||
          (sig.logic && (w.files[sig.file]!.src.child sig.node "Block").isSome)
        if !hasBody then
          report "P0249" c
          return .error
    return t
  | "ProveExpr" | "AssumeExpr" =>
    logical do
      if f.kind n == "ProveExpr" then
        if let some p := parts[0]? then let _ ← expr p (some .prop)
        if let some w := parts[1]? then
          if f.kind w != "ComputeProof" then let _ ← expr w (some .proof)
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
  -- `forall`: not yet.
  | "ClosureExpr" =>
    let isProof ← match exp with
      | some e => pure ((← shallow e) == .proof)
      | none => pure false
    if !(← get).logic || isProof then return .unknown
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
      let ret ← match parts.find? (fun c => f.kind c != "Params" && !isType (f.kind c)) with
        | some body => match expected with
          | some r => let _ ← expr body (some r); pure r
          | none => expr body none
        | none => pure .unknown
      let ty := params.foldr (fun a b => Ty.arrow a b) ret
      expect n ty exp
      return ty
  | "TakeExpr" => return .unknown
  -- `e # (p, q)`: the call, with what the logic passes it
  | "WithPerms" =>
    -- `v # (p)` ending a loop's `else` block (`ops.loop.gives`)
    if let some (_, gives) := (← get).exitTails.find? (·.1 == n) then
      modify fun s => { s with exitTails := s.exitTails.filter (·.1 != n) }
      let t ← expr parts[0]! exp
      exitEntries n gives
      return t
    let t ← expr parts[0]! exp
    if let some (c, s) := (← get).lastCall then
      if c == parts[0]! then contractArgs n s
    return t
  | k =>
    unsupported k
    return .unknown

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
  -- `Deed<C>(asset, stake)`: `asset` is logical code of type `Asset<C>`
  -- and `stake` of type `C` (`perm.deed`)
  if valueIndexed f cx.w.files[cx.fi]!.names n then
    -- `@P(e, ..)` of a declared `prop P(p: A, ..)`: each `e` of its
    -- parameter's type (`logic.prop.decl`)
    let names := cx.w.files[cx.fi]!.names
    let declaration := (((f.nodes n).filter (f.kind · == "PathSeg")).back?.bind
      (f.child · "Ident")).bind (names[·]?)
    if let some (.item key) := declaration then
      if let some (pfi, decl) := cx.w.locate key then
        let src := cx.w.files[pfi]!.src
        if src.kind decl == "PropItem" then
          let params : Array Ty := Id.run do
            let some ps := src.child decl "Params" | return #[]
            if (src.child decl "Generics").isSome then return #[]
            let sc : TyScope := {file := pfi, generics := #[], selfTy := none}
            let mut out := #[]
            for p in (src.nodes ps).filter (src.kind · == "Param") do
              let some ty := (src.nodes p).find? (isType <| src.kind ·) | return #[]
              out := out.push (readTy cx.w sc ty)
            return out
          let terms := match f.child n "ValueArgs" with
            | some args => f.nodes args
            | none => #[]
          for i in [:terms.size] do
            let exp := if params.size == terms.size then some params[i]! else none
            logical do let _ ← expr terms[i]! exp
          return
    match readTy cx.w (← scope) n, f.child n "ValueArgs" with
    | .adt "Deed" [c], some args =>
      let asset := match cx.w.adts.toList.find? (fun (key, _) =>
          standardItem cx.w (.item key) "perm" "StructItem" "Asset") with
        | some (key, _) => Ty.adt key [c]
        | none => .unknown
      for (term, ty) in (f.nodes args).zip #[asset, c] do
        logical do let _ ← expr term (some ty)
    | _, _ => pure ()
    return
  -- `@Name(e, ..)`: a declared `prop` applied to its arguments
  if let some path := f.child n "PathType" then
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

/-- The propositions written in a type in a body. -/
partial def propositions (t : Nat) : B Unit := do
  let f ← file
  let cx ← read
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
      else if spelling.startsWith "\"" || spelling.startsWith "r\"" then pure Ty.str
      else pure Ty.unknown
    | _ => pure Ty.unknown
  expect n t exp
  if f.kind tok == "Int" then
    if let some magnitude := intValue (f.text tok) then
      modify fun s => { s with literals := s.literals.push (n, t, magnitude, negative) }
  return t

/-- The name of a function where a function pointer is expected: its
address, at the type its signature gives (`fn.pointer.from`,
`fn.pointer.extern`, `trust.abi.pointer`). -/
partial def functionPointer (n last : Nat) (s : FnSig) (ext : Bool) (e : Ty) : B Ty := do
  let df := (← read).w.files[s.file]!.src
  if (df.has s.node "Extern") != ext then
    report "P0200" last
    return .error
  if s.logic || s.owner.isSome || s.traitOwner.isSome || df.has s.node "Needs" ||
      df.has s.node "Gives" || s.retMode != .val || s.generics.any (·.kind != .type) then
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
  let t := Ty.fnPtr ps (s.ret.subst vs) ext
  expect n t (some e)
  if !s.generics.isEmpty then noteRequirement n s vs
  return t

/-- A path used as a value. -/
partial def pathValue (n : Nat) (mexp : Option Ty := none) : B Ty := do
  let f ← file
  let w := (← read).w
  let some last := (pathToks f n).back? | return .error
  match ← nameOf last with
  | .loc d k =>
    match (← get).locals[d]? with
    | some l =>
      -- a variable of the macro's own code is not named in a template
      -- without `$`, nor one a template declares in a splice
      -- (`macro.value.identity`)
      if let some (outer, inSplice) := (← get).template then
        if outer.contains d != inSplice then
          report "P0274" last
          return .error
      return l.ty
    | none =>
      -- a type parameter is not a value; a constant one is a value this
      -- stage does not follow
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
      return .unknown
  | .item key =>
    match w.values[key]? with
    | some t => return t
    | none =>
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
        let (args, model) ← adtArguments key a.generics mexp
        match model, mexp with
        | some _, some e => return e
        | _, _ => return .adt key args.toList
      | some _ =>
        -- a variant that holds a payload is written with it
        report "P0209" last
        return .error
      | none => return .unknown
    | none => return .unknown
  -- the propositions `False` and `True`
  | .planned "logical" "False" | .planned "logical" "True" => return .prop
  | .builtin "prim" _ | .selfType =>
    report "P0209" last
    return .error
  | .module | .unresolved => return .error
  -- the layout of a type parameter is not known to a macro's own code
  -- (`macro.value.type`)
  | .builtin _ "size_of" | .builtin _ "align_of" | .planned _ "size_of" | .planned _ "align_of" =>
    if !(← codeThatRuns) then
      let sc ← scope
      let given := match (segments f n).2 with
        | some g => (f.nodes g).filter (fun a => isType (f.kind a))
        | none => #[]
      if given.any (fun a => opaqueParam (codeTypes w) sc.generics (readTy w sc a)) then
        report "P0279" n
    return .unknown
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
  endOpened n t (f.elems[n]!.next - 1)
  return t

partial def blockInner (n : Nat) (exp : Option Ty) (res : Bool) : B Ty := do
  let f ← file
  let stmts := (f.nodes n).filter (fun c => !itemKinds.contains (f.kind c))
  let mut value : Ty := unit
  let mut diverges := false
  for i in [0:stmts.size] do
    let s := stmts[i]!
    let last := i + 1 == stmts.size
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
        if (← shallow t) == .never then diverges := true
    | k => unsupported k
  let lastIsValue := match stmts.back? with
    | some s => f.kind s == "ExprStmt" && !f.has s "Semi"
    | none => false
  if lastIsValue then return value
  let t := if diverges then Ty.never else unit
  -- a block that ends without a value is reported where it ends
  expect (f.elems[n]!.next - 1) t exp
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
    for tok in notTypes cx.w cx.fi a do report "P0209" tok
    propositions a
  let mut t := Ty.unknown
  let mut mode := Mode.val
  let mut diverges := false
  match init with
  | some e =>
    if f.kind e == "RefExpr" then
      -- `let r = &p;` names a place (`values.alias`)
      t ← expr (f.nodes e)[0]! annTy
      mode := if f.has e "Mut" then .mut else .shr
      -- only a place is named (`values.alias`, `P0220`)
      if (← placeRoot (f.nodes e)[0]!).isNone then report "P0220" e
      else if mode == .mut then changeable (f.nodes e)[0]! e
    else
      let found ← expr e annTy
      diverges := (← shallow found) == .never
      t := annTy.getD found
  | none =>
    t ← match annTy with
      | some a => pure a
      | none => fresh
  if let some b := hiddenAs then t := b
  -- `let p = e else { b };` (`ops.match.let-else`): `b` must not finish
  let otherwise := ((f.children n).toList.dropWhile (fun c => f.kind c != "Else")).find?
    (fun c => !f.isToken c)
  if let some b := otherwise then
    let bt ← expr b none
    match ← shallow bt with
    | .never | .error => pure ()
    | _ => report "P0200" (((f.children b).back?).getD b)
  if let some p := pat then
    pattern p t mode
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
  -- `h: let p = e else { .. };` (`ops.match.named.let`)
  if let some h := f.child n "Ident" then
    modify fun s => { s with locals := s.locals.insert h { ty := .proof, mode := .val, mutable := false } }
    if let some e := init then namedLetValue h e
  return diverges

partial def ifExpr (n : Nat) (exp : Option Ty) (res : Bool) : B Ty := do
  let f ← file
  let parts := f.nodes n
  -- in logical code the condition is a proposition, a `bool` taken as one
  let _ ← expr parts[0]! (some (if (← get).logic then .prop else .bool))
  conditionLinks n parts[0]!
  match parts[2]? with
  | none =>
    let _ ← expr parts[1]! (some unit)
    let t := unit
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
    modify fun s => { s with locals := s.locals.insert t { ty := .proof, mode := .val, mutable := false } }

/-- Select the declared standard trait before asking the ordinary evidence
and normalization query for its associated value. -/
private partial def iterationProjection (receiver : Ty) (protocol member : String) : B (Except String (Option Ty)) := do
  let cx ← read
  for f in cx.w.files do
    unless f.standard && f.src.dirs == ["iter"] do continue
    for decl in f.src.nodes 0 do
      if f.src.kind decl == "TraitItem" && (f.src.child decl "Ident").map f.src.text == some protocol then
        return Queries.protocolMember cx.w (← scope) (← bounds) (keyOf f decl) member receiver
  return .error "missing standard iteration protocol"

/-- Give each number in `t` that nothing has fixed its default: `i32`, or
`f64` (`types.primitive`). -/
partial def settleNumbers (t : Ty) : B Unit := do
  match ← shallow t with
  | .var i =>
    match (← get).vkinds[i]! with
    | .int => discard <| unify (.var i) (.int "i32")
    | .float => discard <| unify (.var i) (.float 64)
    | .any => pure ()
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

private partial def iterationItem (head : Nat) (receiver : Ty) : B Ty := do
  let receiver ← zonk receiver
  let .ok direct ← iterationProjection receiver "Iterator" "Item" | return .unknown
  if let some item := direct then return item
  let .ok owned ← iterationProjection receiver "Consume" "IntoIter" | return .unknown
  if let some iter := owned then
    let .ok result ← iterationProjection iter "Iterator" "Item" | return .unknown
    if let some item := result then return item
  report "P0225" head
  return .error

/-- The item a `for` loop's head `h` yields, its iterator's `next` call
recorded at the loop `n` (`ops.for.iter`, `ops.for.place`). -/
partial def forHead (n h : Nat) : B Ty := do
  let f ← file
  if f.kind h == "RefExpr" then
    -- `for x in &mut it` steps the iterator `it` in place
    -- (`ops.for.place`); any other borrowed head lends (`ops.for.lend`)
    let t ← expr (f.nodes h)[0]! none
    if f.has h "Mut" then
      if let some item ← unsettledRange t then
        recordNext n item
        pure item
      else
      settleNumbers t
      let r ← zonk t
      match ← iterationProjection r "Iterator" "Item" with
      | .ok (some item) =>
        recordNext n item
        pure item
      | _ => pure .unknown
    else pure .unknown
  else
    -- the iterator is chosen at the head: a number nothing has fixed
    -- takes its default (`types.primitive`, `ops.range`), but for a
    -- range's ends, which its item's uses may fix
    let r ← expr h none
    if let some item ← unsettledRange r then
      recordNext n item
      pure item
    else
    settleNumbers r
    match ← iterationProjection (← zonk r) "Iterator" "Item" with
    | .ok (some item) =>
      recordNext n item
      pure item
    | _ => iterationItem h r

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
    | some h => forHead n h
    | none => pure .unknown
  if let some p := pat then
    pattern p elem .val
    requireKept p elem true
    requireIrrefutable p elem
  -- `for x # (st) in ..`: the step's proof (`ops.for.place`)
  bindProofNames (f.child n "PermBinds")
  let t ← loopValue n body els exp
  expect n t exp
  return t

/-- Checks macro code inside a template: a filler's header. -/
partial def inMacroCode (k : B Ty) : B Ty := do
  match (← get).template with
  | some (outer, _) => apart (some (outer, true)) k
  | none => k

/-- The variables declared since `before` are the macro's code's. -/
partial def ownVariables (before : List Nat) : B Unit := do
  let new := (← get).locals.fold (fun acc d _ => if before.contains d then acc else d :: acc) []
  modify fun s => { s with template := s.template.map fun (o, b) => (new.foldl (·.insert ·) o, b) }

/-- `$for` and a `$if` without `else`: `()`, and P0277 where a value is
expected (`macro.template.fill`). -/
partial def statementOnly (n : Nat) (exp : Option Ty) : B Ty := do
  match exp with
  | none => return unit
  | some t =>
    match ← shallow t with
    | .tuple [] | .var _ | .unknown | .error => return unit
    | _ =>
      report "P0277" n
      return .error

/-- `$for p in e { .. }`, `$if c { .. } else { .. }` or `$match v { .. }`
in a template (`macro.template.fill`): the header is the macro's own code,
what it binds is a variable of the macro's code, and each body is template
code, checked once here. -/
partial def fill (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let word := (f.children n)[1]?.map f.kind
  let parts := f.nodes n
  match word with
  | some "For" =>
    let head := parts.find? (fun c => !isPatternKind (f.kind c) && f.kind c != "Block")
    let elem ← match head with
      | none => pure .unknown
      | some h => inMacroCode (forHead n h)
    let before := (← get).locals.fold (fun acc d _ => d :: acc) []
    for p in parts.filter (fun c => isPatternKind (f.kind c)) do
      let _ ← inMacroCode do
        pattern p elem .val
        requireIrrefutable p elem
        pure .unknown
    ownVariables before
    if let some body := (parts.filter (fun c => f.kind c == "Block")).back? then
      let _ ← expr body (some unit)
    statementOnly n exp
  | some "If" =>
    if let some c := parts[0]? then
      let _ ← inMacroCode (expr c (some .bool))
    match parts[1]?, parts[2]? with
    | then_, none =>
      if let some t := then_ then let _ ← expr t (some unit)
      statementOnly n exp
    | none, some e => expr e exp
    | some t, some e =>
      let a ← expr t exp
      if (← shallow a) == .never then return ← expr e exp
      let _ ← expr e (some (exp.getD a))
      return a
  | _ =>
    let some head := parts[0]? | return .error
    let scrutinee ← inMacroCode (expr head none)
    let mut first : Option Ty := none
    let arms := parts.filter (fun c => f.kind c == "MatchArm")
    for arm in arms do
      let before := (← get).locals.fold (fun acc d _ => d :: acc) []
      let mut rest := #[]
      for c in f.nodes arm do
        if isPatternKind (f.kind c) then
          let _ ← inMacroCode (do pattern c scrutinee .val; pure .unknown)
        else rest := rest.push c
      -- the pattern's variables are the macro code's; a guard, the
      -- expression after `if`, is macro code that chooses the arm
      ownVariables before
      if rest.size == 2 then
        let _ ← inMacroCode (expr rest[0]! (some .bool))
      if let some b := rest.back? then
        let t ← expr b (exp.orElse fun _ => first)
        if first.isNone && (← shallow t) != .never then first := some t
    -- the macro's code chooses one arm for every value
    -- (`macro.template.fill`, `values.match.exhaustive`)
    checkArms n scrutinee arms
    match first, exp with
    | some t, _ => return t
    | none, some e => return e
    | none, none => return unit

/-- The declaration type a value's type is, by its language item
(`macro.value.decl`). -/
partial def declarationType (t : Ty) : B (Option String) := do
  let w := (← read).w
  match ← shallow t with
  | .adt k _ =>
    return ["macros.items", "macros.fields", "macros.struct", "macros.impl", "macros.field",
      "macros.field_of"].find? (fun name => w.lang[name]? == some k)
  | _ => return none

/-- A type only the run of the macro knows: a type parameter of the scope,
in no relation to any other type. -/
partial def opaqueType (name : String) : B Ty := do
  let f ← file
  let first := (← scope).generics.size
  let g : Generic := { decl := f.elems.size + 1 + first, name, kind := .type,
                       copyClass := false, maybeLinear := true }
  modify fun st => { st with opened := st.opened.push g }
  return .param first

/-- The type a field's value carries, named by the code that reads it:
`f.ty` and `$f` for a local `f` are one type (`macro.value.identity`). -/
partial def carriedType (code at_ : Nat) : B Ty := do
  let f ← file
  let holder := match f.kind code with
    | "FieldExpr" => (f.nodes code)[0]?
    | "PathExpr" => some code
    | _ => none
  let local_ ← match holder with
    | some h => do
      match ← placeRoot h with
      | some (some d) => pure (if f.kind h == "PathExpr" then some d else some d)
      | _ => pure none
    | none => pure none
  if let some d := local_ then
    if let some t := (← get).carried[d]? then return t
  let name := match holder, local_ with
    | some h, some _ => f.text h ++ ".ty"
    | _, _ => f.text at_
  let t ← opaqueType name
  if let some d := local_ then
    modify fun st => { st with carried := st.carried.insert d t }
  return t

/-- `$x` in type position: a `Type<T>` places `T`; a `Type<Any>` a type
the macro has not named (`macro.value.type`, `macro.value.any`). -/
partial def placedType (s : Nat) : B Ty := do
  let f ← file
  let some code := (f.nodes s)[0]? | return .error
  let t ← inMacroCode (expr code none)
  let w := (← read).w
  match ← shallow t with
  | .adt k [x] =>
    if w.lang["macros.type"]? == some k then
      match ← shallow x with
      | .adt a _ => if w.lang["macros.any"]? == some a then carriedType code s else pure x
      | x => pure x
    else do report "P0275" code; return .error
  | .unknown => return .unknown
  | .error => return .error
  | _ => do report "P0275" code; return .error

/-- A type written in a template: each splice in it is checked first, as
the macro's code, and is the type that code gives. -/
partial def templateType (t : Nat) : B Ty := do
  let f ← file
  for i in [t:f.elems[t]!.next] do
    if f.kind i == "Splice" then
      let placed ← placedType i
      modify fun st => { st with spliced := st.spliced.insert i placed }
  return readTy (← read).w (← scope) t

/-- `self.$f`: the field `f` of the subject, of the type `f` carries. -/
partial def splicedField (n base s : Nat) : B Ty := do
  let f ← file
  let _ ← expr base none
  let some code := (f.nodes s)[0]? | return .error
  let t ← inMacroCode (expr code none)
  let t ← shallow t
  match ← declarationType t with
  | some "macros.field_of" =>
    match t with
    | .adt _ [_, x] => return x
    | _ => return .error
  | some "macros.field" => carriedType code n
  | _ =>
    match t with
    | .unknown | .error => return t
    | _ => do report "P0275" code; return .error

/-- `$x` among declarations or fields: a value of the macro's code that is
what it places (`macro.template.splice`). -/
partial def placedDeclaration (n : Nat) (among : Among) : B Unit := do
  let f ← file
  let some code := (f.nodes n)[0]? | return
  let t ← inMacroCode (expr code none)
  let fits ← match among, ← declarationType t with
    | .items, some d => pure (["macros.items", "macros.struct", "macros.impl"].contains d)
    | .fields, some d => pure (["macros.fields", "macros.field", "macros.field_of"].contains d)
    | .members _, some _ => pure false
    | _, none => do
      match ← shallow t with
      | .unknown | .error => pure true
      | _ => pure false
  if !fits then report "P0275" code

/-- One declaration of a template, or a splice or filler among them. -/
partial def templateItem (n : Nat) (among : Among) : B Unit := do
  let f ← file
  match f.kind n, among with
  | "Splice", _ => placedDeclaration n among
  | "Fill", _ => declarationFill n among
  | "ImplItem", .items => templateImpl n
  | "StructItem", .items => templateStruct n
  | "FnItem", .members t => templateMethod n t
  | "Field", .fields =>
    if let some t := (f.nodes n).find? (fun c => isTemplateType (f.kind c)) then
      let _ ← templateType t
  | "Error", _ => pure ()
  | _, _ => pure ()  -- not built yet: P0272, which the compiler reports

/-- `$for`, `$if` or `$match` among declarations or fields: its header is
the macro's code, and each body holds what the place around it holds. -/
partial def declarationFill (n : Nat) (among : Among) : B Unit := do
  let f ← file
  let word := (f.children n)[1]?.map f.kind
  let parts := f.nodes n
  let before := (← get).locals.fold (fun acc d _ => d :: acc) []
  let mut bodies : Array Nat := #[]
  match word with
  | some "For" =>
    let head := parts.find? (fun c => !isPatternKind (f.kind c) && !isFillBody (f.kind c))
    let elem ← match head with
      | none => pure .unknown
      | some h => inMacroCode (forHead n h)
    for p in parts.filter (fun c => isPatternKind (f.kind c)) do
      let _ ← inMacroCode do
        pattern p elem .val
        requireIrrefutable p elem
        pure .unknown
    bodies := parts.filter (fun c => isFillBody (f.kind c))
  | some "If" =>
    for p in parts do
      if isFillBody (f.kind p) || f.kind p == "Fill" then bodies := bodies.push p
      else let _ ← inMacroCode (expr p (some .bool))
  | _ =>
    let some head := parts[0]? | return
    let scrutinee ← inMacroCode (expr head none)
    let arms := parts.filter (fun c => f.kind c == "MatchArm")
    for arm in arms do
      let mut rest := #[]
      for c in f.nodes arm do
        if isPatternKind (f.kind c) then
          let _ ← inMacroCode (do pattern c scrutinee .val; pure .unknown)
        else rest := rest.push c
      if f.has arm "If" && rest.size > 1 then
        let _ ← inMacroCode (expr rest[0]! (some .bool))
        rest := rest.extract 1 rest.size
      if let some b := rest.back? then bodies := bodies.push b
    checkArms n scrutinee arms
  ownVariables before
  for body in bodies do
    if f.kind body == "Fill" then declarationFill body among
    else for c in f.nodes body do templateItem c among

/-- A struct a template declares: its fields' types, and the fields its
splices place. -/
partial def templateStruct (n : Nat) : B Unit := do
  let f ← file
  -- not built yet: P0272, which the compiler reports
  if f.has n "Generics" then return
  for list in (f.nodes n).filter (f.kind · == "FieldList") do
    for c in f.nodes list do templateItem c .fields

/-- Whether the macro's result is the language's `Impl`, `Impl<S>` or
`Impl<S: X>` (`macro.value.impl`). -/
partial def resultIsImpl : B Bool := do
  let cx ← read
  let ret := (cx.sig.written.map (·.2)).getD cx.sig.ret
  match ret with
  | .adt k _ => return cx.w.lang["macros.impl"]? == some k
  | _ => return false

/-- Whether an `impl` a template declares is the one its macro's result
says: of the trait `X` of `Impl<S: X>`, or inherent for `Impl<S>`
(`macro.value.impl`). -/
partial def declaredImplementation (n : Nat) (iface : Option Nat) : B Bool := do
  if !(← resultIsImpl) then return true
  let cx ← read
  let tf := cx.w.files[cx.fi]!
  let written : Option String := do
    let i ← iface
    let tok ← (segments tf.src i).1.back?
    let .item key ← tf.names[tok]? | none
    return key
  -- a result whose bound was reported is not checked against
  let decl := cx.w.files[cx.sig.file]!.src
  let wrote := match decl.child cx.sig.node "Ret" with
    | some r => (List.range (decl.elems[r]!.next - r)).any (fun k => decl.kind (r + k) == "WherePred")
    | none => false
  if cx.sig.declares.isNone && wrote then return false
  match (cx.sig.declares.map (·.key)), iface with
  | none, none => return true
  | some x, some _ => if written == some x then return true
  | _, _ => pure ()
  report "P0284" (iface.getD n)
  return false

/-- Whether the type an `impl` a derive macro's template declares is for
is the subject's, `S` of `s: Struct<S>` (`macro.value.impl`). -/
partial def forSubject (target : Nat) (ty : Ty) : B Bool := do
  if !(← resultIsImpl) then return true
  let cx ← read
  let subject : Option Nat := match cx.sig.written with
    | some (ps, _) => match (ps[0]? : Option Ty) with
      | some (.adt _ [.param i]) => some i
      | _ => none
    | none => none
  let some i := subject | return true
  match ty with
  | .param j => if i == j then return true
  | .unknown | .error => return false
  | _ => pure ()
  report "P0284" target
  return false

/-- An `impl` a template declares: each method's signature in the macro's
scope, then its body (`macro.template.opaque`). -/
partial def templateImpl (n : Nat) : B Unit := do
  let f ← file
  -- not built yet: P0272, which the compiler reports
  if f.has n "Generics" then return
  let paths := (f.nodes n).filter (fun c => isTemplateType (f.kind c))
  let (iface, target) ← match f.has n "For", paths.toList with
    | true, i :: t :: _ => pure (some i, t)
    | false, t :: _ => pure (none, t)
    | _, _ => return
  if !(← declaredImplementation n iface) then return
  let selfTy ← templateType target
  if !(← forSubject target selfTy) then return
  let some list := f.child n "ItemList" | return
  for c in f.nodes list do
    match f.kind c with
    | "FnItem" => templateMethod c selfTy
    | "Splice" | "Fill" => templateItem c (.members selfTy)
    | _ => pure ()  -- not built yet: P0272, which the compiler reports

/-- A method of an `impl` in a template: its signature as written, with
`Self` the impl's type, and its body checked against it. -/
partial def templateMethod (n : Nat) (selfTy : Ty) : B Unit := do
  let f ← file
  -- not built yet: P0272, which the compiler reports
  if f.has n "Generics" || f.has n "Needs" || f.has n "Gives" || f.has n "Logic" then return
  withReader (fun cx => { cx with sc := { cx.sc with selfTy := some selfTy } }) do
    let mut bound : Array Nat := #[]
    if let some ps := f.child n "Params" then
      for p in f.nodes ps do
        match f.kind p with
        | "SelfParam" =>
          let mode : Mode := if f.has p "Amp" then (if f.has p "Mut" then .mut else .shr) else .val
          if let some tok := f.child p "SelfLower" then
            let l : Local := { ty := selfTy, mode, mutable := mode == .mut, origin := .exempt }
            modify fun st => { st with locals := st.locals.insert tok l }
            bound := bound.push tok
        | "Param" =>
          let (some name, some t) := (f.child p "Ident", (f.nodes p).find? (fun c => isTemplateType (f.kind c)))
            | continue
          let (mode, inner) := if f.kind t == "RefType" then
              ((if f.has t "Mut" then Mode.mut else .shr), (f.nodes t)[0]?)
            else (.val, some t)
          let ty ← match inner with
            | some i => templateType i
            | none => pure .unknown
          let l : Local := { ty, mode, mutable := f.has p "Mut" || mode == .mut, origin := .param }
          modify fun st => { st with locals := st.locals.insert name l }
          bound := bound.push name
        | _ => pure ()
    let retNode := (f.child n "Ret").bind fun r => (f.nodes r).find? (fun c => isTemplateType (f.kind c))
    let (ret, retMode) ← match retNode with
      | some t =>
        if f.kind t == "RefType" then do
          let m : Mode := if f.has t "Mut" then .mut else .shr
          match (f.nodes t)[0]? with
          | some i => pure ((← templateType i), m)
          | none => pure (.unknown, m)
        else pure ((← templateType t), Mode.val)
      | none => pure (unit, Mode.val)
    if let some body := f.child n "Block" then
      let savedRet := (← get).ret
      modify fun st => { st with ret := some ret }
      withReader (fun cx => { cx with sig := { cx.sig with retMode } }) do
        let _ ← exprR body (some ret) true
      modify fun st => { st with ret := savedRet }
    for d in bound do modify fun st => { st with locals := st.locals.erase d }

/-- A template whose written type is a declaration type: what it holds are
declarations, checked here, once (`macro.template`,
`macro.template.opaque`). -/
partial def declarationTemplate (n : Nat) (t : Ty) : B Ty := do
  let f ← file
  let outer : Std.HashSet Nat := (← get).locals.fold (fun acc d _ => acc.insert d) {}
  let _ ← apart (some (outer, false)) (do
    for c in f.nodes n do templateItem c .items
    pure unit)
  return t

/-- The right operand of a comparison in logical code, against the left
one's type: numbers meet at `Nat` or `Int`, anything else compares with its
own type. The right operand's type. -/
partial def logicCompare (lt : Ty) (r : Nat) : B Ty := do
  if (← number lt).isSome then
    let rt ← expr r none
    if (← numbers lt rt).isNone then expect r rt (some lt)
    return rt
  else
    expr r (some lt)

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
      lt ← logicCompare lt r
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
      let t := if op == "-" && (match t with | .nat | .var _ => true | _ => false) then .logicInt else t
      expect n t exp
      return t
    if ["==", "!=", "<", "<=", ">", ">=", "===", "!=="].contains op then
      let lt ← expr l none
      let _ ← logicCompare lt r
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
    modify fun st => {st with comparisons := st.comparisons.push (n,n,a,op == "==" || op == "!=")}
    let t := Ty.bool
    expect n t exp
    return t
  if ["&&", "||"].contains op then
    let _ ← expr l (some .bool)
    let _ ← expr r (some .bool)
    expect n .bool exp
    return .bool
  if ["<<", ">>"].contains op then
    let a ← expr l exp
    let _ ← expr r (some (.int "u32"))
    if !(← numeric a false false) then
      report "P0206" n
      return .error
    return a
  -- arithmetic and bits: both operands of one type
  let a ← expr l exp
  let _ ← expr r (some a)
  let logical := match ← shallow a with | .nat | .logicInt => true | _ => false
  if logical then
    -- the logic's numbers have `+`, `-` and `*`; a difference of naturals
    -- can be negative
    if !["+", "-", "*"].contains op then
      report "P0206" n
      return .error
    if op == "-" && (← shallow a) == .nat then return .logicInt
    return a
  let bits := ["&", "|", "^"].contains op
  if !(← numeric a bits (!bits)) then
    report "P0206" n
    return .error
  return a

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
  | .float _ => return names.contains "PartialEq" || names.contains "PartialOrd"
  | .str => return names.contains "PartialEq" || names.contains "Eq"
  | t@(.param _) | t@(.assoc ..) | t@(.opaqueTy ..) => abstractComparison t names
  | .someType .. => return false
  | .unknown | .error | .var _ | .never => return true
  -- logical values are compared in the logic, not at run time
  | .nat | .logicInt | .prop | .proof | .arrow .. | .snap _ => return false
  -- a trait value implements no comparison (`gen.any.no-impl`)
  | .any .. | .hidden .. | .hiddenValue _ | .trait .. | .equal .. | .bound .. => return false
  -- function pointers are not compared (`fn.pointer.limits`)
  | .fnPtr .. | .lent .. => return false
  -- std ships tuple comparisons for `()` and 1 to 12 components only (gen.std.tuple-impl).
  | .tuple ts => if ts.length > 12 then return false else ts.allM (hasComparison · names)
  | .array elem _ | .slice elem => hasComparison elem names
  | .adt k args =>
    if standardComparisonAggregate (← read).w k then args.allM (hasComparison · names)
    else implements k (.adt k args) names

partial def hasEq (t : Ty) : B Bool := hasComparison t ["PartialEq","Eq"]

partial def hasOrd (t : Ty) : B Bool := hasComparison t ["PartialOrd","Ord"]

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
  | "*" =>
    -- through `Deref`, the library's (`ops.deref`): a built-in type
    -- implements none
    let t ← expr inner none
    match ← shallow t with
    | .int _ | .float _ | .bool | .char | .str | .tuple _ | .array _ _ | .slice _ =>
      report "P0206" n
      return .error
    | _ => return .unknown
  | "-" =>
    -- a negative number is one literal
    let t ← if f.kind inner == "Lit" then literal inner exp true else expr inner exp
    match ← shallow t with
    | .int _ | .var _ =>
      modify fun s => { s with negations := s.negations.push (n, t) }
      return t
    | .float _ | .unknown | .error | .param _ | .logicInt => return t
    | _ =>
      report "P0206" n
      return .error
  | "!" =>
    let t ← expr inner exp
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

/-- Whether an expression is a place (`values.place`), and if it is, the
local it is rooted in, if any. A call is a place when the function returns
by `&` or `&mut`, or when this stage does not know it; a method call always
is (choice 6). -/
partial def placeRoot (n : Nat) : B (Option (Option Nat)) := do
  let f ← file
  let w := (← read).w
  match f.kind n with
  | "PathExpr" =>
    match (pathToks f n).back? with
    | some last => match ← nameOf last with
      | .loc d _ => return some (some d)
      | .item key => return (if w.kinds[key]? == some "StaticItem" then some none else none)
      | .unresolved => return some none
      | _ => return none
    | none => return none
  | "FieldExpr" | "IndexExpr" => placeRoot (f.nodes n)[0]!
  | "ParenExpr" | "WithPerms" | "ByExpr" => placeRoot (f.nodes n)[0]!
  | "PrefixExpr" => return some none
  | "MethodCall" => return some none
  | "CallExpr" =>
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
  | "PrefixExpr" => return f.has n "Star"
  | _ => return false

partial def checkYieldedPlace (place : Nat) (mutable : Bool) : B Unit := do
  let base := resultBase (← file) place
  if !(← borrowableResult base) then report "P0220" place
  else if mutable then
    if (← get).resultModes[base]? == some .shr then report "P0210" place
    else changeable place place

/-- An expression that names a place, as the compiler's `is_place`. -/
partial def isPlaceExpr (e : Nat) : B Bool := do
  let f ← file
  match f.kind e with
  | "Lit" => return (f.child e "Str").any fun t =>
      (f.text t).startsWith "\"" || (f.text t).startsWith "r\""
  | "PathExpr" | "FieldExpr" | "IndexExpr" | "MethodCall" => return true
  | "ParenExpr" | "WithPerms" | "ByExpr" =>
    match (f.nodes e)[0]? with
    | some i => isPlaceExpr i
    | none => return false
  | "PrefixExpr" => return f.has e "Star"
  | "CallExpr" => return (← placeRoot e).isSome
  | _ => return false

/-- A place changed: assigned, or borrowed by `&mut`. It is changed only
through `mut` or `&mut` (`values.local`, `P0210`). -/
partial def changeable (place : Nat) (at_ : Nat) : B Unit := do
  let f ← file
  if f.kind place == "Lit" && (f.child place "Str").isSome then
    report "P0210" place
    return
  match ← placeRoot place with
  | some (some d) =>
    -- a guard only tests (`ops.match.order`)
    let path := placePath f place
    if (← get).guarded.any (fun (g, held) => g == d && (held.isPrefixOf path || path.isPrefixOf held)) then
      report "P0243" place
      return
    match (← get).locals[d]? with
    | some l => if !(l.mutable || l.later) then report "P0210" at_
    | none => pure ()
  | _ => pure ()

/-- `p` after `by`: `_`, a procedure, or a proof term about operands
that have names in logic (`ops.by`, `P0323`, `P0324`). -/
partial def byCheck (e : Nat) (p : Option Nat) : B Unit := do
  let f ← file
  let target := throughParens f e
  let owes ← byOwes target
  if owes != 0 then report "P0323" target
  if let some p := p then
    if !["Hole", "ComputeProof"].contains (f.kind p) then
      logical do let _ ← expr p (some .proof)
      if owes == 0 then
        let operands := if f.kind target == "CastExpr" then #[(f.nodes target)[0]!]
          else if f.kind target == "ProveExpr" then #[] else f.nodes target
        if let some bad := operands.find? (fun o => !byNamed f o) then report "P0324" bad

partial def assign (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let parts := f.nodes n
  let op := operator f n
  let place := parts[0]!
  -- only a place is assigned (`P0220`)
  if (← placeRoot place).isNone then
    report "P0220" n
    let _ ← expr parts[1]! (some .unknown)
    expect n unit exp
    return unit
  changeable place n
  let a ← expr place none
  if op == "<<=" || op == ">>=" then
    let _ ← expr parts[1]! (some (.int "u32"))
  else
    let _ ← expr parts[1]! (some a)
  expect n unit exp
  return unit

/-- The arguments of a call against the parameters, each with its mode
(`values.modes.call-site`). -/
partial def args (n : Nat) (params : Array (Mode × Ty)) : B Unit := do
  let f ← file
  -- a use of a macro holds its arguments after its name (`macro.use.call`)
  let some given := (if f.kind n == "BangExpr" then some ((f.nodes n).extract 1)
    else (f.child n "Args").map f.nodes) | return
  if given.size != params.size then report "P0201" n
  for i in [0:given.size] do
    let g := given[i]!
    match params[i]? with
    | some (m, t) =>
      let (written, inner) :=
        if f.kind g == "RefExpr" then
          (if f.has g "Mut" then Mode.mut else .shr, (f.nodes g)[0]!)
        else if m == .shr && t == .str && f.kind g == "Lit" && (f.child g "Str").isSome then
          (.shr, g)
        else (.val, g)
      if written != m then report "P0202" g
      if written == .mut then changeable inner g
      let _ ← expr inner (some t)
    | none =>
      let inner := if f.kind g == "RefExpr" then (f.nodes g)[0]! else g
      let _ ← expr inner (some .unknown)

/-- `f(..) # (..)`: what is written for each entry of `f`'s `needs`, in
order or by label. A proof entry takes a proof; which proposition it proves
is the kernel's (`fn.contract`). -/
partial def contractArgs (n : Nat) (s : FnSig) : B Unit := do
  let f ← file
  let df := (← read).w.files[s.file]!.src
  let some needs := df.child s.node "Needs" | return
  let entries := (df.nodes needs).filter (df.kind · == "ContractItem")
  if entries.isEmpty then return
  let slots : Array (Option Nat) ← if let some list := f.child n "Args" then
      let given := f.nodes list
      if given.size != entries.size then report "P0201" list; return
      pure (given.map some)
    else if let some list := f.child n "NamedPerms" then
      let labels := entries.map fun e => (df.child e "Ident").map df.text
      let mut slots : Array (Option Nat) := entries.map fun _ => none
      for e in (f.nodes list).filter (f.kind · == "PermEntry") do
        let some l := f.child e "Ident" | return
        let some i := labels.findIdx? (· == some (f.text l)) | return
        if slots[i]!.isSome then return
        slots := slots.set! i ((f.nodes e)[0]?)
      pure slots
    else return
  for (entry, slot) in entries.toList.zip slots.toList do
    let some g := slot | continue
    if !df.has entry "ProofType" then continue
    let inner := if f.kind g == "RefExpr" then (f.nodes g)[0]! else g
    if f.kind g == "RefExpr" then report "P0202" g
    let _ ← expr inner (some .proof)

/-- The arguments of a call this stage does not know: each against a type
not known, which a number then takes. -/
partial def unknownArgs (n : Nat) : B Unit := do
  let f ← file
  let some given := (if f.kind n == "BangExpr" then some ((f.nodes n).extract 1)
    else (f.child n "Args").map f.nodes) | return
  for g in given do
    let inner := if f.kind g == "RefExpr" then (f.nodes g)[0]! else g
    let _ ← expr inner (some .unknown)

partial def callSig (n : Nat) (s : FnSig) (receiver : Bool) (exp : Option Ty)
    (application : Array Ty := #[]) : B Ty := do
  -- a compile-time-only function called in code that runs when the program
  -- runs (`macro.fn`)
  if s.compileTime && (← codeThatRuns) then report "P0278" n
  rememberCallMode n s.retMode
  modify fun st => { st with lastCall := some (n, s) }
  let vs ← callTypes n s
  for (v,t) in vs.toList.zip application.toList do let _ ← unify v t
  -- `Field::require` (`macro.require`)
  if s.name == "require" &&
      langAttr (← read).w.files[s.file]!.src s.node == some "macros.field.require" then
    if let some t := vs.back? then
      modify fun st => { st with requireCalls := st.requireCalls.push (n, t) }
  let ps := s.params.map fun p => (p.mode, p.ty.subst vs)
  let ps := if receiver then
      match s.receiver, s.writtenReceiver <|> s.owner with
      | some (m, _), some o => #[(m, o.subst vs)] ++ ps
      | _, _ => ps
    else ps
  args n ps
  if !s.generics.isEmpty then noteRequirement n s vs
  let t := s.ret.subst vs
  let t ← if s.compileTime && !s.opaques.isEmpty then callOpaques n s vs t else pure t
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

partial def call (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let callee := (f.nodes n)[0]!
  let w := (← read).w
  if f.kind callee == "QualifiedExpr" then
    let ts := (f.nodes callee).filter (fun c => isType (f.kind c))
    let some receiver := ts[0]? | return .error
    let some traitPath := ts[1]? | return .error
    let some last := (segments f traitPath).1.back? | return .error
    let tok := (f.child callee "Ident").getD callee
    let .item key ← nameOf last | report "P0203" tok; return .error
    let sc := (← scope)
    for (code,pos) in typeErrors w (← read).fi receiver (some sc) do report code pos
    let receiver := readTy w sc receiver
    let some arguments ← traitArguments w sc key traitPath (segments f traitPath).2 | do
      unknownArgs n
      return .error
    let app : TraitApplication := {key,receiver,arguments}
    let explicit := (← bounds).contains app
    let parameters := traitGenerics w key
    let ordinary (args : Array Ty) :=
      (parameters.zip args).toList.filterMap fun (param, arg) =>
        if param.kind == .logical then none else some arg
    let candidates := w.instances.filter fun inst =>
      inst.application.key == key && receiverMayMatch w
        (.tuple (inst.application.receiver :: ordinary inst.application.arguments))
        (.tuple (receiver :: ordinary arguments))
    let members := ((w.traitMembers[key]?).getD #[]).filter fun i => w.fns[i]!.name == f.text tok
    let inherited := !explicit && candidates.size != 1 && !(← bounds).isEmpty &&
      Queries.inheritedBound w sc (← bounds) app
    if members.size != 1 || (!explicit && !inherited && candidates.size != 1) then
      report (if candidates.size > 1 then "P0219" else "P0203") tok
      unknownArgs n
      return .error
    let sig := w.fns[members[0]!]!
    checkVisibility sig.vis sig.visFile tok
    return ← callSig n sig true exp (#[receiver] ++ arguments)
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
      if w.kinds[key]? == some "MacroItem" then
        -- a macro is used as `m!(..)`, not called
        report "P0270" last
        unknownArgs n
        return .error
      if let some i := w.fnOf[key]? then return ← callSig n w.fns[i]! false exp
      if let some a := (w.adts[key]?).filter (·.tuple) then
        -- `Name(e, ..)`: a tuple struct built by position (`types.struct.tuple.literal`)
        let mexp ← modelExpected exp
        let (vs, model) ← adtArguments key a.generics mexp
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
        let (vs, model) ← adtArguments key a.generics mexp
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
    | .member =>
      -- `Type::f(..)`: a declared associated function; a primitive's
      -- concrete trait implementations participate in the same lookup.
      if toks.size >= 2 then
        let qualifier := toks[toks.size - 2]!
        if let .item key ← nameOf qualifier then
          if w.kinds[key]? == some "TraitItem" then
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
            args n #[(.val, .int "u32")]
            expect n .char exp
            return .char
        if f.text last == "from_bits" then
          if let .builtin "prim" name := ← nameOf toks[0]! then
            if name == "f32" || name == "f64" then
              let r := Ty.float (if name == "f32" then 32 else 64)
              args n #[(.val, .int (if name == "f32" then "u32" else "u64"))]
              expect n r exp
              return r
        let sc := (← scope)
        let abstractReceiver := match ← nameOf toks[0]! with
          -- a type parameter, or a type a destructure introduced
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
          if candidates.size != 1 then
            report (if candidates.isEmpty then "P0203" else "P0219") last
            unknownArgs n
            return .error
          let (i,app) := candidates[0]!
          let sig := w.fns[i]!
          checkVisibility sig.vis sig.visFile last
          return ← callSig n sig true exp (#[app.receiver] ++ app.arguments)
      if toks.size == 2 && (← nameOf toks[0]!) == .selfType then
        if let some receiver := (← scope).selfTy then
          if let some segment := ((f.nodes callee).filter (fun c => f.kind c == "PathSeg"))[0]? then
            if (f.child segment "GenericArgs").isSome || (f.child segment "ValueArgs").isSome then
              report "P0201" segment
              unknownArgs n
              return .error
          let (own,legacy) := match receiver with
            | .adt key _ => (((w.methods[key]?).getD #[]), #[])
            | .int integer => (((w.intMethods[integer]?).getD #[]), ((w.intIfaceMethods[integer]?).getD #[]))
            | _ => (#[],#[])
          let candidates ← concreteMembers receiver (f.text last) own legacy
          if candidates.size != 1 then
            report (if candidates.isEmpty then "P0203" else "P0219") last
            unknownArgs n
            return .error
          return ← associatedConcreteCall n last receiver candidates[0]! exp
      if toks.size ≥ 2 then
        if let .builtin "prim" integer ← nameOf toks[toks.size - 2]! then
          if intNames.contains integer then
            let found := ((w.intMethods[integer]?).getD #[] ++
              (w.intIfaceMethods[integer]?).getD #[]).find? (fun i => w.fns[i]!.name == f.text last)
            if let some i := found then
              checkVisibility w.fns[i]!.vis w.fns[i]!.visFile last
              return ← callSig n w.fns[i]! true exp
            if ["truncate", "try_from", "narrow"].contains (f.text last) then
              unsupported "integer conversion method declarations await the conversion/generic work"
              unknownArgs n
              return .unknown
        let owner ← match ← nameOf toks[toks.size - 2]! with
          | .item key => pure (some key)
          | .selfType => match (← read).sig.owner with
            | some (.adt k _) => pure (some k)
            | _ => pure none
          | _ => pure none
        if let some key := owner then
          let name := f.text last
          let found := ((w.methods[key]?).getD #[]).find? (fun i => w.fns[i]!.name == name)
          if let some i := found then
            checkVisibility w.fns[i]!.vis w.fns[i]!.visFile last
            return ← callSig n w.fns[i]! true exp
          -- a member of a trait the type implements
          if let some a := w.adts[key]? then
            let receiver := Ty.adt key (← a.generics.toList.mapM fun _ => fresh)
            let candidates ← concreteMembers receiver name #[] #[]
            if candidates.size == 1 then
              return ← associatedConcreteCall n last receiver candidates[0]! exp
      if ["lend", "lend_mut", "acquire", "release"].contains (f.text last) then
        unsupported "universal place-method signatures are not represented"
      unknownArgs n
      return .unknown
    | _ => pure ()
  -- something this stage does not know how to call: a closure, a function
  -- pointer, a function of `std` still to be written
  let ty ← expr callee none
  match ← shallow ty with
  -- a proof of a `forall` applied to values: a proof of its body at them,
  -- whose proposition the kernel finds (`logic.prop.forall`)
  | .proof =>
    let was := (← get).logic
    modify fun st => { st with logic := true }
    -- each argument is a term, its type as found: a number nothing fixes
    -- is a `Nat` (`types.logical`)
    if let some a := f.child n "Args" then
      for g in f.nodes a do
        let _ ← expr g none
    modify fun st => { st with logic := was }
    expect n .proof exp
    return .proof
  -- through a function pointer (`fn.pointer.call`)
  | .fnPtr ps r ext =>
    if (← get).logic then
      report "P0206" callee
      unknownArgs n
      return .error
    -- `trust.abi.call`
    let sig := (← read).sig
    if ext && !((← read).w.files[sig.file]!.src.has sig.node "TrustedNote") then
      report "P0231" callee
    -- `fn.pointer.generic`: what the call passes by value has a layout
    -- known where the body is compiled
    let ps' ← ps.mapM zonk
    let held := Finite.callBoundary (← read).w.inline ps' (← zonk r)
    let gs := (← scope).generics
    if held.any fun i => !(gs[i]?.map (·.closed)).getD true then report "P0225" callee
    args n (ps.toArray.map fun p => match p with
      | .lent t true => (Mode.mut, t)
      | .lent t false => (Mode.shr, t)
      | t => (Mode.val, t))
    expect n r exp
    return r
  | .int _ | .float _ | .bool | .char | .str | .tuple _ | .array .. | .adt .. | .ptr _ =>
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

/-- A concrete call exposes the trait declaration, including default members.
Ordinary methods and trait applications share one ambiguity check. -/
partial def concreteMembers (actual : Ty) (name : String) (own : Array Nat)
    (legacy : Array Nat) : B (Array (Nat × Option Nat)) := do
  let w := (← read).w
  let mut out := #[]
  for i in own ++ legacy do
    let sig := w.fns[i]!
    if sig.implementedTrait.any w.traitMembers.contains then continue
    if sig.name == name && sig.owner.all (fun h => receiverMayMatch w h actual) then
      out := out.push (i,none)
  for j in [:w.instances.size] do
    let inst := w.instances[j]!
    if !receiverMayMatch w inst.application.receiver actual then continue
    for i in (w.traitMembers[inst.application.key]?).getD #[] do
      if w.fns[i]!.name == name then out := out.push (i,some j)
  return out

/-- A type path fixes the implementation receiver without supplying a value
receiver; any `self` parameter remains an explicit first call argument. -/
partial def associatedConcreteCall (n tok : Nat) (rt : Ty) (choice : Nat × Option Nat)
    (exp : Option Ty) : B Ty := do
  let w := (← read).w
  let sig := w.fns[choice.1]!
  checkVisibility sig.vis sig.visFile tok
  if let some j := choice.2 then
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
    (exp : Option Ty) : B Ty := do
  let f ← file
  let w := (← read).w
  let sig := w.fns[choice.1]!
  rememberCallMode n sig.retMode
  modify fun st => { st with lastCall := some (n, sig) }
  let tok := (f.child n "Ident").getD n
  checkVisibility sig.vis sig.visFile tok
  if sig.receiver.isNone then
    unknownArgs n
    report "P0203" tok
    return .error
  let vs ← callTypes n sig
  if let some j := choice.2 then
    let inst := w.instances[j]!
    let is ← instantiate inst.generics
    let app := inst.application
    let _ ← unify (app.receiver.subst is) rt
    for (v,t) in vs.toList.zip (app.receiver :: app.arguments.toList) do
      let _ ← unify v (t.subst is)
  else if let some selfTy := sig.owner then
    let _ ← unify (selfTy.subst vs) rt
  if let some written := sig.writtenReceiver then expect recv rt (some (written.subst vs))
  if let some (.mut, _) := sig.receiver then changeable recv recv
  args n (sig.params.map fun p => (p.mode,p.ty.subst vs))
  if !sig.generics.isEmpty then noteRequirement n sig vs
  let result := sig.ret.subst vs
  expect n result exp
  return result

partial def methodCall (n : Nat) (exp : Option Ty) : B Ty := do
  let f ← file
  let w := (← read).w
  let recv := (f.nodes n)[0]!
  let rt ← expr recv none
  let rt ← resolvedType rt
  let name := ((f.children n).find? (fun c => f.kind c == "Ident")).map f.text |>.getD ""
  let hasLength := match ← shallow rt with
    | .array .. | .slice _ | .str => true
    | _ => false
  if hasLength && name == "len" && ((f.child n "Args").map (fun a => (f.nodes a).isEmpty)).getD false then
    let result := Ty.int "usize"
    expect n result exp
    return result
  if name == "to_bits" then
    if let .float w := ← shallow rt then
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
    if candidates.size != 1 then
      unknownArgs n
      report (if candidates.isEmpty then "P0203" else "P0219") tok
      return .error
    let (i,bound) := candidates[0]!
    let sig := w.fns[i]!
    rememberCallMode n sig.retMode
    modify fun st => { st with lastCall := some (n, sig) }
    checkVisibility sig.vis sig.visFile tok
    if sig.receiver.isNone then
      unknownArgs n
      report "P0203" tok
      return .error
    let vs ← callTypes n sig
    for (v,t) in vs.toList.zip (bound.receiver :: bound.arguments.toList) do
      let _ ← unify v t
    if let some written := sig.writtenReceiver then expect recv rt (some (written.subst vs))
    if let some (.mut, _) := sig.receiver then changeable recv recv
    args n (sig.params.map fun p => (p.mode,p.ty.subst vs))
    if !sig.generics.isEmpty then noteRequirement n sig vs
    let result := sig.ret.subst vs
    expect n result exp
    return result
  let primitive := match ← shallow rt with
    | .int _ | .bool | .char | .float _ | .tuple _ => true
    | _ => false
  if primitive then
    let actual ← zonk rt
    let (own,legacy) := match actual with
      | .int integer => (((w.intMethods[integer]?).getD #[]), ((w.intIfaceMethods[integer]?).getD #[]))
      | _ => (#[],#[])
    let candidates ← concreteMembers actual name own legacy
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
    let candidates ← concreteMembers actual name
      ((w.methods[a.key]?).getD #[]) ((w.ifaceMethods[a.key]?).getD #[])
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
      -- the standard types' methods, and an interface's default methods,
      -- are not declared to this stage
      if (← read).w.files[a.file]!.standard then return .unknown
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
    -- a receiver whose type is not found yet: what it is will not be known
    if let .var _ := ← shallow rt then let _ ← unify rt .unknown
    unknownArgs n
    return (if (← shallow rt) == .error then .error else .unknown)

partial def fieldOf (n : Nat) : B Ty := do
  let f ← file
  let recv := (f.nodes n)[0]!
  let rt ← expr recv none
  let rt ← resolvedType rt
  let some tok := (f.children n).find? (fun c => f.kind c == "Ident" || f.kind c == "Int") | return .error
  let name := f.text tok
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
  let some a := w.adts[key]? | notStruct
  if a.kind != "StructItem" then
    -- an enum or union is built by a variant (`P0209`)
    report "P0209" last
    fields (fun _ => some .unknown)
    return .error
  let mexp ← modelExpected exp
  let (vs, model) ← adtArguments key a.generics mexp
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

/-- What a `match` or a `let` link takes apart: `&e` and `&mut e` hold `e`
in that mode, a place through a local held by `&` or `&mut` is held in that
mode, anything else is held by value. -/
partial def scrutineeOf (scrut : Option Nat) : B (Ty × Mode) := do
  let f ← file
  let some s := scrut | return (.unknown, .val)
  if f.kind s == "RefExpr" then
    let mode := if f.has s "Mut" then Mode.mut else .shr
    let some i := (f.nodes s)[0]? | return (.unknown, mode)
    let t ← expr i none
    if mode == .mut then changeable i s
    return (t, mode)
  -- a place reached through a local held by `&` or `&mut` is matched in
  -- that mode (`ops.pat.modes`)
  let t ← expr s none
  return (t, ← heldMode (some s) .val)

/-- How a scrutinee's value is held: through a local held by `&` or `&mut`,
in that mode (`ops.pat.modes`, `ops.pat.linear`). -/
partial def heldMode (scrut : Option Nat) (mode : Mode) : B Mode := do
  let some s := scrut | return mode
  if mode != .val || !(← isPlaceExpr s) then return mode
  match ← placeRoot s with
  | some (some d) => return (((← get).locals[d]?).map (·.mode)).getD .val
  | _ => return .val

/-- `let p = e` and a `let` link: `p` consumes `e` when `e` is a value, or a
place it moves a part out of. -/
partial def requireConsumedKept (value : Option Nat) (mode : Mode) (p : Nat) (t : Ty) : B Unit := do
  let some e := value | return
  if (← heldMode (some e) mode) != .val then return
  let consumed := !(← isPlaceExpr e) || (← bindsOwned p)
  requireKept p t consumed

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
      modify fun st => { st with armScope := some arm }
      pattern p st mode
      modify fun st => { st with armScope := outer }
    -- `h: p =>` (`ops.match.named`)
    let rest := ap.extract 1 ap.size
    if let some h := f.child arm "Ident" then
      namedArm h pat (if rest.size == 2 then rest[0]? else none) st place
    -- a guard, then the body
    if rest.size == 2 then
      let outer := (← get).guarded
      let mut guarded := (scrutRoot.map (·, placePath f inner)).toArray
      if let some p := pat then guarded := guarded ++ (binderToks f p).map (·, [])
      modify fun s => { s with guarded }
      let _ ← expr rest[0]! (some .bool)
      modify fun s => { s with guarded := outer }
    if let some body := rest.back? then
      let t ← exprR body result res
      endOpened arm t body
      if (← shallow t) != .never && found.isNone then
        found := some t
        if result.isNone then result := some t
  checkArms n st (parts.extract 1 parts.size)
  -- a by-value arm consumes a value, and a place when the arm moves out of
  -- it; an arm that moves nothing leaves the place whole (`values.match.move`)
  if held == .val then
    let pats := (parts.extract 1 parts.size).filterMap fun arm =>
      if f.kind arm == "MatchArm" then (f.nodes arm)[0]?.filter (fun p => isPatternKind (f.kind p)) else none
    for p in pats do
      let consumed := !place || (← bindsOwned p)
      requireKept p st consumed
  return found.getD .never

/-- A pattern against the type of what it matches, binding its names with
the mode the value is held by. -/
partial def pattern (n : Nat) (t : Ty) (mode : Mode) : B Unit := do
  let f ← file
  let w := (← read).w
  match f.kind n with
  | "IdentPat" =>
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
    -- `x @ p` (`ops.pat.bind`), or the proof pattern `Arm @ h`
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
    else if let some h := subs[1]?.bind (f.child · "Ident") then
      modify fun s => { s with locals := s.locals.insert h { ty := .proof, mode := .val, mutable := false } }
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
      | .array e k => pure (e, k)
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
              | some k, .val => Ty.array elem (some (k - parts.size))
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

private def hasTypedDeedPort (s : FnSig) : Bool :=
  let isToken : Ty → Bool := fun t => match t with
    | .adt "Deed" [_] => true
    | _ => false
  s.params.any (fun p => isToken p.ty) || match s.ret with
    | .tuple parts => parts.any isToken
    | ty => isToken ty

/-- A type's outermost constructor, as `logic.unfold.context` compares
them: none for a parameter or a projection. -/
def unfoldHead : Ty → Option String
  | .adt k _ => some ("adt " ++ k)
  | .tuple ts => some s!"tuple {ts.length}"
  | .array .. => some "array"
  | .slice _ => some "slice"
  | .ptr _ => some "ptr"
  | .snap _ => some "snap"
  | .fnPtr _ _ ext => some s!"fn {ext}"
  | .param _ | .assoc .. | .var _ | .unknown | .error | .never | .arrow .. | .proof => none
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
is known and supplies the member. -/
def unfoldAccess (w : World) (s : FnSig) (c : Nat) (callee : FnSig) : B Unit := do
  let here := (← read).fi
  let impl? : Option (Option String × Nat) ← match callee.traitOwner, callee.owner with
    | none, none =>
      if !inModuleOf w callee.file here then report "P0250" c
      pure none
    | some tr, _ =>
      let args := ((← get).requirements.find? (·.1 == c)).map (·.2.2) |>.getD #[]
      let receiver ← match callee.bounds[0]? with
        | some b => some <$> zonk (b.receiver.subst args)
        | none => pure none
      match receiver.bind unfoldHead with
      | none => report "P0250" c; pure none
      | some head =>
        match w.instances.find? (fun i => i.application.key == tr &&
            unfoldHead i.application.receiver == some head) with
        | none => pure none
        | some inst =>
          let src := w.files[inst.file]!.src
          let supplied := match src.child inst.node "ItemList" with
            | some l => (src.nodes l).any fun m => src.kind m == "FnItem" &&
                ((src.child m "Ident").map src.text) == some callee.name
            | none => false
          if !supplied then report "P0250" c; pure none
          else pure (some (some head, inst.file))
    | none, some t => pure (some (unfoldHead t, callee.file))
  let some (head, file) := impl? | return
  let mine := if s.traitOwner.isNone then s.owner.bind unfoldHead else none
  if !(head.isSome && mine == head) then report "P0250" c
  else if !inModuleOf w file here then report "P0250" c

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
  | .ptr p, .ptr a | .snap p, .snap a | .slice p, .slice a => matchTy p a sub
  | .array p n, .array a m => if n == m then matchTy p a sub else none
  | .lent p x, .lent a y => if x == y then matchTy p a sub else none
  | .fnPtr ps r x, .fnPtr as q y => if x == y then (lists ps as).bind (matchTy r q ·) else none
  | _, _ => if p == a then some sub else none

/-- What the bounds of each implementation a requirement is met by fix,
`impl<I: Tr<N = U>> ..`, holds at the arguments it is used at. -/
partial def implEqualitiesHold (goal : TraitApplication) : Nat → B Bool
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
      let args := sub.map (·.getD .unknown)
      let sc : TyScope := {file := j.file, generics := j.generics, selfTy := some j.application.receiver,
                           traitContext := some j.application}
      for e in declarationEqualities w sc j.node do
        let p ← resolvedType (e.projection.subst args)
        let v ← resolvedType (e.value.subst args)
        if !(← unify p v) then return false
      for b in declarationBounds w sc j.node do
        let b := {b with receiver := b.receiver.subst args, arguments := b.arguments.map (·.subst args)}
        if !(← implEqualitiesHold b fuel) then return false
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
  let mut classes : List (Ty × Bool × Bool) := []
  let mut required : Array TraitApplication := #[]
  let mut fixed : Array (Ty × Ty) := #[]
  for (h, i) in binders.zipIdx do
    let .hidden entries flags := h | continue
    classes := classes ++ [(ws[i]!, flags &&& hiddenCopy != 0, flags &&& hiddenLinear == 0)]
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

/-- Each argument for a parameter bounded `Closed` mentions no open name
(`gen.any.closed`). -/
def closedArguments (n : Nat) (callee : FnSig) (arguments : Array Ty) : B Unit := do
  for (g, a) in callee.generics.zip arguments do
    if g.closed && !(← openNames a).isEmpty then report "P0225" n

/-- What checking a body does once the body is walked: defaults, numbers
nothing fixed, comparisons, literals and call requirements. -/
def finishChecks (w : World) (s : FnSig) (sc : TyScope) : B Unit := do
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
      | .any => pure ()
  let exprs ← (← get).exprs.mapM fun (n, t) => do return (n, ← resolvedType t)
  let mut locals : Std.HashMap Nat Local := {}
  for (d, l) in (← get).locals.toList do
    let t ← resolvedType l.ty
    locals := locals.insert d { l with ty := t }
  modify fun st => { st with exprs, locals }
  -- a type parameter is opaque to a macro's own code: a call there gives
  -- one only inside a code type, or to a function that builds code
  -- (`macro.value.type`)
  for (n, callee, vs) in (← get).macroCalls do
    if callee.compileTime then continue
    let mut computes := false
    for v in vs do
      if opaqueParam (codeTypes w) sc.generics (← zonk v) then computes := true
    if computes then report "P0279" n
  let mut failed : List Nat := []
  for (n, group, t, equality) in (← get).comparisons do
    let ok ← if equality then hasEq t else hasOrd t
    -- a chain whose operands do not compare is one error
    if !ok && !failed.contains group then
      report "P0206" n
      failed := group :: failed
  for (n, t) in (← get).negations do
    if let .int name ← zonk t then
      if !signed name then report "P0206" n
  for (n, t, magnitude, negative) in (← get).literals do
    if let .int name ← zonk t then
      -- The unsigned-minus error already explains this invalid operand.
      if !(negative && !signed name) && !literalFits name magnitude negative w.pointerBits then
        report "P0207" n
  for (c, callee) in (← get).unfolds do unfoldAccess w s c callee
  anyWitnesses w
  for (n,callee,arguments) in (← get).requirements do
    if (← get).errorNodes.any (fun pos => n ≤ pos && pos < f.elems[n]!.next) then continue
    let actual ← arguments.mapM zonk
    closedArguments n callee actual
    match Queries.callRequirements w (← scope) (← bounds) callee actual with
    | .ok (some _) => report "P0225" n
    | .ok none =>
      -- what the bounds of the implementations it uses fix holds
      let required := callee.bounds.map fun b =>
        {b with receiver := b.receiver.subst actual, arguments := b.arguments.map (·.subst actual)}
      if w.implEqualities then
        for b in required do
          if !(← implEqualitiesHold b 16) then report "P0225" n
    | .error _ => unsupported "generic call requirements use unrepresented metadata"
    -- what the callee's bounds fix, `T: Tr<N = U>`, holds here
    for e in callee.equalities do
      let p ← resolvedType (e.projection.subst actual)
      let v ← resolvedType (e.value.subst actual)
      if !(← unify p v) then report "P0225" n

/-- Whether a value of a type may be used without being named: a proof,
which search may use, or a permission, which a call may take from scope
(`names.unused`). -/
def implicitTy (w : World) : Ty → Bool
  | .proof | .adt "Alive" _ | .adt "Deed" _ => true
  | .adt key _ => ["Abort", "Heap", "Globals"].any (standardItem w (.item key) "perm" "PermItem")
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
  let fixed := s.traitOwner.isSome || s.implementedTrait.isSome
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
      | .exempt => none
    let some code := code | continue
    let maybeLinear ← match t with
      | .param i => pure ((s.generics[i]?).any (genericMaybeLinear tf))
      | _ => linearTy t
    if maybeLinear || implicitTy w t then continue
    modify fun st => { st with warnings := st.warnings.push (code, f.line d) }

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

/-- The requirements the `require` calls state (`macro.require`): each
call's type argument must be the hidden type of a binder of a `Some` a
`let` states; it is then `Any`, and the bound is met at each use. Any
other call is `P0282`. -/
def requireLinks (w : World) : B Unit := do
  let calls := (← get).requireCalls
  if calls.isEmpty then return
  let some anyKey := w.lang.get? "macros.any" | return
  for (n, t) in calls do
    let t ← resolvedType (← zonk t)
    let mut found := none
    if let .var _ := t then
      for (_, some_, binders) in (← get).letSomes do
        for (_, v) in binders do
          if (← resolvedType (← zonk v)) == t then found := some some_
      -- or of the function's own `Some` result, its binders in order
      let mut first := 0
      for some_ in (← read).sig.somes do
        let .someType bs _ := some_ | continue
        for i in [:bs.length] do
          if let some v := (← get).hidingVars[first + i]? then
            if (← resolvedType (← zonk v)) == t then found := some some_
        first := first + bs.length
    match found with
    | some some_ =>
      let _ ← unify t (.adt anyKey [])
      modify fun st => { st with required := st.required.push some_ }
    | none => report "P0282" n

/-- The hidden types of the `Some` types `let`s state, once the body is
typed: each meeting its binder's bound (`gen.some.hide`). Each binder's
parameter, with its hidden type. -/
def letHidden (w : World) : B (Array (Nat × Ty)) := do
  let mut out := #[]
  for (n, some_, binders) in (← get).letSomes do
    let hidden ← binders.mapM fun (_, v) => do resolvedType (← zonk v)
    if hidden.any (fun h => match h with | .var _ | .unknown | .error => true | _ => false) then continue
    -- one a `require` call's result is hidden in is met at each use
    let required := (← get).required.contains some_
    if let .someType bs _ := some_ then
      if !required then hiddenWitnesses w n some_ bs hidden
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
  for (p, h) in lets do by_ := by_.set! p h
  let mut hidden := #[]
  for v in (← get).hidingVars do
    hidden := hidden.push ((← resolvedType (← zonk v)).subst by_)
  let mut found := true
  for h in hidden do
    match h with
    | .var _ =>
      found := false
      report "P0256" at_
    | .unknown | .error => found := false
    | _ =>
      if (Finite.mentionedParams h).any (· ≥ s.generics.size) then
        found := false
        report "P0256" at_
  if !found then return
  -- each `Some` written in the result: its binders' bounds
  let mut first := 0
  for some_ in s.somes do
    let .someType bs _ := some_ | continue
    -- one a `require` call's result is hidden in is met at each use
    if !(← get).required.contains some_ then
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

/-- `P0255`, as (file, code, node), for each `Some` type written where it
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
      if (f.kind n != "FnItem" && f.kind n != "MacroItem") || f.has n "Logic" then continue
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
        out := out.push (fi, "P0255", ret[0]!)
      if let some b := f.child n "Block" then
        for m in [b:f.elems[b]!.next] do
          if f.kind m != "LetStmt" then continue
          for t in (f.nodes m).filter (fun c => isType (f.kind c)) do
            allowed := allowed ++ writtenSomes tf t
    for m in [:f.elems.size] do
      if !writesTraitValue tf m "Some" then continue
      if !allowed.contains m then
        out := out.push (fi, "P0255", m)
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
            out := out.push (fi, "P0255", p)
  return out

/-- `P0256`, as (file, code, node), for each function whose `Some` result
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
        out := out.push (fi, "P0256", (w.files[fi]!.src.child node "Ret").getD node)
  return out

/-- The types found in one function's body, or why it was not checked. -/
def checkFn (w : World) (s : FnSig) : Option (Except String BSt) := do
  let f := w.files[s.file]!.src
  let block := f.child s.node "Block"
  if let some pos := externFunctionError w s then
    return .ok { errors := #[("P0221", f.line pos)] }
  let runtime := block.filter (!toCome f ·)
  -- a logic fn's body is logical code (`logic.fn`)
  let mut logicBody := false
  if s.logic && !hasPermissionContract w s then
    if block.isSome && hasTypedDeedPort s then
      return .error "typed deed bodies are checked by the Core reference"
    logicBody := true
  let props := signaturePropositions f w.files[s.file]!.names s.node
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
      modify fun st => { st with hidingVars, ret := some (hiddenAs (keyOf w.files[s.file]! s.node) hidingVars s.ownRet) }
    let ret := (← get).ret.getD s.ownRet
    for i in [:s.params.size] do
      let p := s.params[i]!
      -- a macro's own body has its parameters as written
      let ty := ((s.written.bind (·.1[i]?))).getD p.ty
      let l : Local := { ty, mode := p.mode, mutable := p.mutable || p.mode == .mut, origin := .param }
      modify fun st => { st with locals := st.locals.insert p.decl l }
    if let some needs := f.child s.node "Needs" then
      for item in f.nodes needs do
        if f.kind item != "ContractItem" then continue
        let some name := f.child item "Ident" | continue
        if f.has item "ProofType" then
          modify fun st => { st with locals := st.locals.insert name { ty := .proof, mode := .val, mutable := false, origin := .exempt } }
          continue
        let some written := (f.child item "RefType").orElse (fun _ => f.child item "PathType") | continue
        let (mode, ty) := modeTy w sc written
        if (match ty with | .adt "Alive" [_] | .adt "Deed" [_] => true | _ => false) then
          let l : Local := { ty, mode, mutable := mode == .mut, origin := .exempt }
          modify fun st => { st with locals := st.locals.insert name l }
    if let some (m, tok) := s.receiver then
      let l : Local := { ty := (s.writtenReceiver <|> s.owner).getD .unknown, mode := m, mutable := m == .mut, origin := .exempt }
      modify fun st => { st with locals := st.locals.insert tok l }
    -- the signature's propositions, with the named results in scope
    if !props.isEmpty then
      if let some named := (f.child s.node "Ret").bind (f.child · "NamedRet") then
        let names := ((f.nodes named).filter (f.kind · == "Param")).filterMap (f.child · "Ident")
        let parts := match ret with
          | .tuple ts => if names.size != 1 then ts.toArray else #[ret]
          | t => #[t]
        let whole := parts.size == names.size
        for k in [:names.size] do
          let ty := if whole then parts[k]! else .unknown
          modify fun st => { st with locals := st.locals.insert names[k]! { ty, mode := .val, mutable := false, origin := .exempt } }
      for p in props do proposition p
    -- `#[decreases(e)]` (`logic.fn.total`): logical code over the
    -- parameters, a `Nat` or an `Int`, on a logic function; the one
    -- attribute holding a node
    let measure := ((f.nodes s.node).filter (f.kind · == "Attr")).findSome? fun a => (f.nodes a)[0]?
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
        let _ ← exprR b (some ret) true
    finishChecks w s sc
    -- the hidden types of `let`s' and of a result's `Some` types
    -- (`gen.some.let`, `gen.some.result`)
    requireLinks w
    let lets ← letHidden w
    hiddenResults w lets
    if runtime.isSome then unusedLocals
  let ((), st) := (run { w, fi := s.file, sig := s, sc }).run {}
  match st.unsupported with
  | some why => some (.error why)
  | none =>
    if signatureHasLogicalIndices w s ||
       st.exprs.any (fun e => hasLogicalIndices w e.2) ||
       st.locals.toList.any (fun l => hasLogicalIndices w l.2.ty) then
      some (.error "logical type-index identity is not represented by the runtime reference")
    else some (.ok st)

/-- The logical code of an implementation's value of an associated type
with indices, `type Bound<p: Prop> = @(p && q);`: checked in the
implementation's scope, each index a value of the type it is declared with
(`gen.assoc`). -/
def checkAssociated (w : World) (i : TraitInstance) (m : Nat) : Option (Except String BSt) := do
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
    finishChecks w s sc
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

/-- The logical code of a struct's field types, `small: @(n < 100)`:
checked in the struct's scope, each field a value of its type
(`types.struct.fields`). -/
def checkStruct (w : World) (a : Adt) : Option (Except String BSt) := do
  if a.kind != "StructItem" then none
  let f := w.files[a.file]!.src
  let names := w.files[a.file]!.names
  let fields := namedFields f a.node
  let props := fields.flatMap fun (_, t) =>
    if f.kind t == "ProofType" then #[t] else propositionsIn f names t
  if props.isEmpty then none
  let some first := a.fields[0]? | none
  let sc : TyScope := {file := a.file, generics := a.generics, selfTy := none}
  let s : FnSig := {
    vis := 0, visFile := a.file, name := a.name, file := a.file, node := a.node,
    generics := a.generics, receiver := none, params := #[], ret := first.ty,
    retMode := .val, logic := true, owner := none, bounds := boundsOf w sc }
  let run : B Unit := do
    for ((name, _), fl) in fields.zip a.fields do
      modify fun st => { st with locals := st.locals.insert name { ty := fl.ty, mode := .val, mutable := false } }
    for p in props do proposition p
    finishChecks w s sc
  let ((), st) := (run { w, fi := a.file, sig := s, sc }).run {}
  match st.unsupported with
  | some why => some (.error why)
  | none => some (.ok st)

def codes : List String :=
  ["P0200", "P0201", "P0202", "P0203", "P0204", "P0205", "P0206", "P0207", "P0209", "P0210", "P0211", "P0212", "P0213", "P0214",
   "P0219", "P0220", "P0221", "P0222", "P0226", "P0231", "P0235", "P0236", "P0247", "P0248", "P0249", "P0250", "P0238", "P0225", "P0323", "P0324", "P0240", "P0241", "P0242", "P0243", "P0244", "P0245", "P0246", "P0254", "P0255", "P0256", "P0270", "P0271", "P0273", "P0274", "P0275", "P0276", "P0277", "P0278", "P0279", "P0280", "P0281", "P0282", "P0283", "P0284", "P0285", "P0286", "W0002", "W0003", "W0005"]

/-- Whether a type mentions a parameter. -/
partial def mentions (i : Nat) : Ty → Bool
  | .param j => i == j
  | .tuple ts | .adt _ ts | .assoc _ _ ts => ts.any (mentions i)
  | .array e _ | .slice e | .ptr e | .snap e | .lent e _ => mentions i e
  | .arrow a b => mentions i a || mentions i b
  | .fnPtr ps r _ => ps.any (mentions i) || mentions i r
  | _ => false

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
      -- the parameter node holds its name; its type follows `:`
      let some param := (List.range g.decl).reverse.find? (fun j => f.kind j == "ConstParam" && f.elems[j]!.next > g.decl) | continue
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
      for b in g.boundNodes do
        let some path := f.child b "PathType" | continue
        let some tok := (segments f path).1.back? | continue
        match tf.names[tok]? with
        | some (.builtin _ "Copy") | some (.planned _ "Copy") => copy := true
        | some (.builtin _ "Discard") | some (.planned _ "Discard") =>
          if f.has b "Question" then discard := false
        | _ => pure ()
      if traitScope && i == 0 then discard := false
      match Queries.checkRequirements w sc declared [(ty, copy, discard)] goals with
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
occurrence counted; logical arguments count nothing. -/
partial def measure (gs : Array Generic) : Ty → Measure
  | .param i =>
    if (gs[i]?).all (·.kind == .type) then {size := 1, occurs := (Array.replicate (i+1) 0).set! i 1}
    else {}
  | .tuple ts | .adt _ ts | .assoc _ _ ts => ts.foldl (fun m t => m.add (measure gs t)) {size := 1}
  | .array e _ | .slice e | .ptr e | .snap e => ({size := 1} : Measure).add (measure gs e)
  | .arrow a b => (({size := 1} : Measure).add (measure gs a)).add (measure gs b)
  | _ => {size := 1}

def measureAll (gs : Array Generic) (ts : List Ty) : Measure :=
  ts.foldl (fun m t => m.add (measure gs t)) {}

/-- Whether a type names an associated type. -/
partial def namesAssociated : Ty → Bool
  | .assoc .. => true
  | .tuple ts | .adt _ ts => ts.any namesAssociated
  | .array e _ | .slice e | .ptr e | .snap e => namesAssociated e
  | .arrow a b => namesAssociated a || namesAssociated b
  | _ => false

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
  let selfParam : Generic := {decl := w.files[fi]!.src.elems.size, name := "Self", kind := .type}
  let selfApp : TraitApplication :=
    {key, receiver := .param 0, arguments := (Array.range gs.size).map (fun i => .param (i+1))}
  let sc : TyScope := {file := fi, generics := #[selfParam] ++ gs, selfTy := some (.param 0),
                       traitContext := some selfApp}
  return (fi, decl, sc)

/-- What a trait requires of `Self`: its parameters' bounds, its `where`
clause and its supertraits. -/
def traitBounds (w : World) (key : String) : Array TraitApplication := Id.run do
  let some (fi, decl, sc) := traitScope w key | return #[]
  let f := w.files[fi]!.src
  let mut out := declarationBounds w sc decl
  for b in ((f.child decl "Bounds").map f.nodes).getD #[] do
    if f.kind b != "Bound" then continue
    if let some a := boundApplication w sc (.param 0) b then out := out.push a
  return out

def instanceScope (i : TraitInstance) : TyScope :=
  {file := i.file, generics := i.generics, selfTy := some i.application.receiver, traitContext := some i.application}

def substApp (args : Array Ty) (a : TraitApplication) : TraitApplication :=
  {a with receiver := a.receiver.subst args, arguments := a.arguments.map (·.subst args)}

/-- Whether an associated type definition names only projections below
the head (`core.check.impl.founded.assoc`). -/
partial def definitionOk (gs : Array Generic) (head : List Ty) : Ty → Bool
  | .assoc _ _ goal => !goal.any namesAssociated && below gs goal head
  | .tuple ts | .adt _ ts => ts.all (definitionOk gs head)
  | .array e _ | .slice e | .ptr e | .snap e => definitionOk gs head e
  | .arrow a b => definitionOk gs head a && definitionOk gs head b
  | _ => true

/-- What the checks below read many times, read once: each trait's
requirements, each implementation's bounds, and the implementations of
each trait. -/
structure Tables where
  traits : Std.HashMap String (Array TraitApplication)
  bounds : Array (Array TraitApplication)
  byTrait : Std.HashMap String (Array Nat)

def tables (w : World) : Tables := Id.run do
  let mut traits : Std.HashMap String (Array TraitApplication) := {}
  for (k, kind) in w.kinds.toList do
    if kind == "TraitItem" then traits := traits.insert k (traitBounds w k)
  let mut byTrait : Std.HashMap String (Array Nat) := {}
  for j in [:w.instances.size] do
    let key := w.instances[j]!.application.key
    byTrait := byTrait.insert key ((byTrait.getD key #[]).push j)
  return {traits, byTrait,
          bounds := w.instances.map fun i => declarationBounds w (instanceScope i) i.node}

/-- The form checks of each implementation, as (file, code, node), and the
traits whose implementations define an associated type against the rule. -/
def check (w : World) (tb : Tables) : Array (Nat × String × Nat) × List String := Id.run do
  let mut out := #[]
  let mut rejected : List String := []
  for ix in [:w.instances.size] do
    let i := w.instances[ix]!
    let f := w.files[i.file]!.src
    let gs := i.generics
    let head := i.application.receiver :: i.application.arguments.toList
    if head.any namesAssociated then
      out := out.push (i.file, "P0236", i.node); continue
    let headParams := params gs head
    for b in tb.bounds[ix]! do
      let goal := b.receiver :: b.arguments.toList
      if goal.any namesAssociated || (params gs goal).any (!headParams.contains ·) || !below gs goal head then
        out := out.push (i.file, "P0236", i.node)
    -- a binding `N = U` of a bound names no associated type, and only
    -- parameters the implemented type and trait name
    for e in declarationEqualities w (instanceScope i) i.node do
      if namesAssociated e.value || (params gs [e.value]).any (!headParams.contains ·) then
        out := out.push (i.file, "P0236", e.node)
    let own := (((f.child i.node "ItemList").map f.nodes).getD #[]).filter (f.kind · == "TypeItem")
    let ownNames := own.filterMap fun m => (f.child m "Ident").map f.text
    for m in own do
      let some v := (f.nodes m).find? (fun c => isType (f.kind c)) | continue
      if !definitionOk gs head (readTy w (instanceScope i) v) then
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
      if !definitionOk gs head ((readTy w tsc v).subst head.toArray) then
        out := out.push (i.file, "P0236", i.node)
        rejected := i.application.key :: rejected
  return (out, rejected)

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

def normalApp (w : World) (s : FnSig) (a : TraitApplication) : TraitApplication :=
  {a with receiver := directProjection w s 65 a.receiver,
          arguments := a.arguments.map (directProjection w s 65)}

/-- Assume each bound and what its trait requires, in turn, normalized. -/
partial def assume (w : World) (tb : Tables) (s : FnSig) :
    List TraitApplication → Array TraitApplication → Array TraitApplication
  | [], out => out
  | b :: rest, out =>
    if out.contains b || out.size > 256 then assume w tb s rest out
    else
      let args := #[b.receiver] ++ b.arguments
      let more := (tb.traits.getD b.key #[]).toList.map (substApp args)
      assume w tb s (more.reverse ++ rest) (out.push (normalApp w s b))

/-- Whether a requirement holds by single lookups: an assumed bound, or the
implementation whose head matches with its own bounds holding in turn. -/
partial def holds (w : World) (tb : Tables) (s : FnSig) (assumed : Array TraitApplication)
    (goal : TraitApplication) : Nat → Bool
  | 0 => false
  | fuel+1 =>
    if w.lang.get? "model" == some goal.key then true else
    let goal := normalApp w s goal
    if assumed.contains goal then true else
    let actual := goal.receiver :: goal.arguments.toList
    (tb.byTrait.getD goal.key #[]).any fun jx =>
      let j := w.instances[jx]!
      j.application.arguments.size == goal.arguments.size &&
      let pattern := j.application.receiver :: j.application.arguments.toList
      match (pattern.zip actual).foldlM (fun sub (p, a) => matchTy p a sub)
          (Array.replicate j.generics.size none) with
      | none => false
      | some sub =>
        match (sub.zip j.generics).mapM (fun (t, g) => t.orElse fun _ => if g.kind != .type then some .unknown else none) with
        | none => false
        | some args => tb.bounds[jx]!.all fun b => holds w tb s assumed (substApp args b) fuel

/-- Each requirement of an implementation's trait met where the
implementation is declared, by its own bounds or by implementations
(`P0225`), as (file, code, node). -/
def requirements (w : World) (tb : Tables) : Array (Nat × String × Nat) := Id.run do
  let mut out := #[]
  for ix in [:w.instances.size] do
    let i := w.instances[ix]!
    let required := tb.traits.getD i.application.key #[]
    let some (_, tdecl, tsc) := traitScope w i.application.key | continue
    let fixes := traitDeclEqualities w tsc tdecl
    if required.isEmpty && fixes.isEmpty then continue
    if tsc.generics.size - 1 != i.application.arguments.size then continue
    -- a signature inside the implementation, so its own projections are known
    let s : FnSig := {(default : FnSig) with file := i.file, node := i.node + 1}
    let assumed := assume w tb s tb.bounds[ix]!.toList.reverse #[]
    let head := #[i.application.receiver] ++ i.application.arguments
    for r in required do
      if !holds w tb s assumed (substApp head r) 257 then out := out.push (i.file, "P0225", i.node)
    -- what the trait's bounds fix, `trait A: B<N = U>`, holds of the
    -- implemented type: by its implementations or its own bounds
    let own := declarationEqualities w (instanceScope i) i.node
    let fixed (t : Ty) : Ty :=
      let t := directProjection w s 65 t
      ((own.find? (·.projection == t)).map (·.value)).getD t
    for e in fixes do
      if fixed (e.projection.subst head) != fixed (e.value.subst head) then
        out := out.push (i.file, "P0225", i.node)
  return out

end Founded

/-! ## Finite types (`types.decl.finite`, RFC 0045)

A struct, enum or union never holds a value of its own type inline. The
graph of what holds what inline is followed once over the declarations:
a struct or enum holds the arguments for the parameters it holds inline,
and an associated type holds every part of its receiver and arguments and
what each definition of it holds inline. -/
namespace Finite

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

/-- Which parameters each struct, enum or union holds at a call boundary
(`gen.any.fn-type`), to a fixed point: those a function pointer in a field
passes by value, through the arguments of what it holds there. -/
def atCallOf (w : World) (inline : Std.HashMap String (Array Bool)) : Std.HashMap String (Array Bool) := Id.run do
  let adts := adtsOf w
  let mut atCall : Std.HashMap String (Array Bool) :=
    adts.foldl (fun m a => m.insert a.key (Array.replicate a.generics.size false)) {}
  let mut changed := true
  while changed do
    changed := false
    for a in adts do
      let held := (partsOf a).flatMap fun t =>
        (boundary atCall [] 0 t).flatMap fun (u, _, all) =>
          if all then mentionedParams u else (reach inline u).2
      let own := atCall.getD a.key #[]
      let own' := own.mapIdx fun i h => h || held.contains i
      if own' != own then
        atCall := atCall.insert a.key own'
        changed := true
  return atCall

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
  let atCall := atCallOf w inline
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
      let atCall := (boundary atCall binders 0 body).any fun (u, d, all) =>
        if all then (mentionedBound d u).isSome else (held inline binders u d none 0).isSome
      if (held inline binders body 0 none 0).isSome || atCall then out := out.push (fi, "P0254", form)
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

/-- Whether a type holds something not understood here. -/
partial def unclearTy : Ty → Bool
  | .unknown | .error | .var _ => true
  | .tuple ts | .adt _ ts | .assoc _ _ ts => ts.any unclearTy
  | .array e _ | .slice e | .ptr e | .snap e => unclearTy e
  | .arrow a b => unclearTy a || unclearTy b
  | _ => false

/-- An implementation's members against their trait's declarations
(`gen.trait.contract`): own parameters of the same kinds, the same
receiver, parameters and result, modes and types, with `Self` and the
trait's parameters in place, the member's own renamed in order, and the
projections of exactly known implementations taken. The first difference
of each member, as (file, code, node). -/
def memberErrors (w : World) : Array (Nat × String × Nat) := Id.run do
  let mut out := #[]
  for i in w.instances do
    let key := i.application.key
    let some (tfi, tdecl) := w.locate key | continue
    let traitGenerics := genericsIn w.files[tfi]!.src tdecl
    if traitGenerics.any (·.kind != .type) || i.application.arguments.size != traitGenerics.size then continue
    let declaredFns := ((w.traitMembers[key]?).getD #[]).map (w.fns[·]!)
    let f := w.files[i.file]!.src
    let some items := f.child i.node "ItemList" | continue
    for m in f.nodes items do
      if f.kind m != "FnItem" then continue
      let some own := w.fns.find? (fun s => s.file == i.file && s.node == m) | continue
      let some declared := declaredFns.find? (·.name == own.name) | continue
      let nameAt := (f.child m "Ident").getD m
      if own.logic != declared.logic then
        out := out.push (i.file, "P0200", nameAt); continue
      let implCount := i.generics.size
      let ownGenerics := own.generics.extract implCount own.generics.size
      let declaredGenerics := declared.generics.extract (1 + traitGenerics.size) declared.generics.size
      if ownGenerics.map (·.kind) != declaredGenerics.map (·.kind) then
        out := out.push (i.file, "P0201", nameAt); continue
      let args := #[i.application.receiver] ++ i.application.arguments ++
        (Array.range ownGenerics.size).map (fun j => Ty.param (implCount + j))
      let same (a b : Ty) : Bool :=
        let a := directProjection w own 65 a
        let b := directProjection w own 65 (b.subst args)
        a == b || unclearTy a || unclearTy b
      match own.receiver, declared.receiver with
      | some (a, _), some (b, _) =>
        if a != b then out := out.push (i.file, "P0202", nameAt); continue
      | some _, none | none, some _ => out := out.push (i.file, "P0201", nameAt); continue
      | none, none => pure ()
      if let (some a, some b) := (own.writtenReceiver, declared.writtenReceiver) then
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
      if own.retMode != declared.retMode then out := out.push (i.file, "P0202", retAt); continue
      if !same own.ret declared.ret then out := out.push (i.file, "P0200", retAt)
  return out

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

def checkAll (files : Array TFile) (alone : Bool) (pointerBits : Nat := 64)
    (runs : Array Run := #[]) : Array FileResult × Array String := Id.run do
  let mut w := inject (build files pointerBits) runs
  w := { w with inline := Finite.inlineOf w }
  w := { w with atCall := Finite.atCallOf w w.inline }
  let mut out : Array FileResult := files.map fun tf =>
    { pkg := tf.pkg, path := tf.path, uses := #[], errors := #[], skipped := #[] }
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
        | some (.builtin _ name) | some (.planned _ name) => ["Copy","Discard"].contains name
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
  -- A type argument with a bound, `S: X`, is written only as the argument
  -- of a derive macro's result `Impl` (`macro.value.impl`).
  for fi in [:files.size] do
    let tf := files[fi]!
    let f := tf.src
    let mut allowed : Array Nat := #[]
    for n in [:f.elems.size] do
      if f.kind n != "MacroItem" then continue
      let some i := w.fnOf[keyOf tf n]? | continue
      if let some (arg, _) := declaredArg w fi n w.fns[i]!.generics then
        allowed := allowed.push arg
    -- in a macro's result, a name resolution did not find is reported
    -- there
    let mut unresolved : Array Nat := #[]
    for n in [:f.elems.size] do
      if f.kind n != "MacroItem" then continue
      let some r := f.child n "Ret" | continue
      for c in [r:f.elems[r]!.next] do
        if f.kind c != "WherePred" then continue
        let some tp := f.child c "PathType" | continue
        let some tok := (segments f tp).1.back? | continue
        let missing := match tf.names[tok]? with
          | none | some .unresolved => true
          | _ => false
        if missing then unresolved := unresolved.push c
    for n in [:f.elems.size] do
      if f.kind n != "GenericArgs" then continue
      for c in f.nodes n do
        if f.kind c == "WherePred" && !allowed.contains c && !unresolved.contains c then
          out := out.modify fi fun r => {r with errors := r.errors.push ("P0284", f.line c)}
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
      let model := isModelTrait w ((tf.names[name]?).getD .unresolved)
      if !model then
        out := out.modify fi fun r => {r with errors := r.errors.push ("P0240", f.line args)}
      else
        for a in f.nodes args do
          if f.kind a != "DeriveArg" then continue
          let some word := f.child a "Ident" | continue
          if f.text word != "derive" then
            out := out.modify fi fun r => {r with errors := r.errors.push ("P0240", f.line word)}
  -- `derive X using m;` (`macro.derive`): `m`, whose result is
  -- `Impl<S: X>`, derives the trait `X`, written in `X`'s package, once.
  let mut derivers : Std.HashMap String String := {}
  for fi in [:files.size] do
    let tf := files[fi]!
    let f := tf.src
    for d in f.nodes 0 do
      if f.kind d != "DeriveItem" then continue
      let paths := (f.nodes d).filter (f.kind · == "PathType")
      let (some ip, some mp) := (paths[0]?, paths[1]?) | continue
      let defOf (p : Nat) : Option RDef := (segments f p).1.back?.bind (tf.names[·]?)
      let bad (n : Nat) := out.modify fi fun r => {r with errors := r.errors.push ("P0285", f.line n)}
      let t ← match defOf ip with
        | some (.item k) => if w.kinds[k]? == some "TraitItem" then pure k else do out := bad ip; continue
        | none | some .unresolved => continue
        | some _ => do out := bad ip; continue
      let samePackage := match w.locate t with
        | some (tfi, _) => files[tfi]!.pkg == tf.pkg
        | none => false
      if !samePackage then out := bad d; continue
      let m : Option String ← match defOf mp with
        | some (.item k) => pure (match w.fnOf[k]? with
          | some i => if w.fns[i]!.isMacro then some k else none
          | none => none)
        | none | some .unresolved => continue
        | some _ => pure none
      let some m := m | out := bad mp; continue
      let declares := (w.fnOf[m]?).bind (fun i => w.fns[i]!.declares.map (·.key))
      if declares != some t then out := bad mp; continue
      if derivers.contains t then out := bad d; continue
      derivers := derivers.insert t m
  -- A derive list's macro (`macro.use.attribute`): a macro whose result
  -- is declarations and whose first parameter takes this kind of item; a
  -- trait is derived by its derive macro (`macro.derive`).
  for fi in [:files.size] do
    let tf := files[fi]!
    let f := tf.src
    for n in [:f.elems.size] do
      let kind := f.kind n
      if !["StructItem", "EnumItem", "UnionItem"].contains kind then continue
      let some list := f.child n "Bounds" | continue
      for b in f.nodes list do
        let some path := f.child b "PathType" | continue
        let some name := (segments f path).1.back? | continue
        let some (.item key) := tf.names[name]? | continue
        let key ← if w.kinds[key]? != some "TraitItem" then pure key
          else if isModelTrait w (.item key) then continue
          else match derivers[key]? with
            | some m => pure m
            | none =>
              out := out.modify fi fun r => {r with errors := r.errors.push ("P0286", f.line path)}
              continue
        let some i := w.fnOf[key]? | continue
        let m := w.fns[i]!
        if !m.isMacro then continue
        let some (params, result) := m.written | continue
        let lang (l : String) (k : String) : Bool := w.lang[l]? == some k
        let declaring := match (result : Ty) with
          | .adt k _ => ["macros.items", "macros.impl", "macros.struct"].any (lang · k)
          | _ => false
        let takes : Option String := match (params[0]? : Option Ty) with
          | some (.adt k [.param _]) => if lang "macros.struct" k then some "StructItem" else none
          | _ => none
        if !declaring || takes != some kind then
          out := out.modify fi fun r => {r with errors := r.errors.push ("P0280", f.line path)}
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
    for id in (w.methods[key]?).getD #[] do
      let sig := w.fns[id]!
      -- a generated method is the subject's, at its use
      let home := (sig.generatedAt.map (·.1)).getD sig.file
      let source := w.files[home]!
      if source.pkg != declared.pkg || source.src.dirs != declared.src.dirs then continue
      if seen.contains sig.name then
        let tok := (source.src.child sig.node "Ident").getD sig.node
        out := out.modify sig.file fun r => {r with errors := r.errors.push ("P0219",source.src.line tok)}
      else seen := sig.name :: seen
  -- A generated method whose name its subject has already, written or
  -- generated by an earlier use, is not entered (`inject`): its use is
  -- rejected (`macro.collision`).
  for id in [:w.fns.size] do
    let sig := w.fns[id]!
    let (some (fi, node), some (.adt key _)) := (sig.generatedAt, sig.owner) | continue
    let methods := (w.methods[key]?).getD #[]
    if !methods.contains id && methods.any (fun i => w.fns[i]!.name == sig.name) then
      out := out.modify fi fun r => {r with errors := r.errors.push ("P0281", w.files[fi]!.src.line node)}
  -- what each run required of a subject's field (`macro.require`): the
  -- bound of the `Some` the `let` of the macro's `j`th `require` call
  -- states, met by the field's type
  for r in runs do
    let some adt := w.adts[r.subject]? | continue
    for (owner, j, k) in r.requires do
      let some mi := w.fnOf[owner]? | continue
      let m := w.fns[mi]!
      let f := w.files[m.file]!.src
      let stop := f.elems[m.node]!.next
      -- the `require` calls of the function, each with the type written
      -- where its result goes: a `let`'s, or the function's result's
      let mut lets : Array (Nat × Nat) := #[]
      for n in [m.node:stop] do
        if f.kind n != "MethodCall" then continue
        let some name := (f.children n).find? (fun c => f.kind c == "Ident") | continue
        if f.text name != "require" then continue
        let enclosing := (List.range n).reverse.find? fun p =>
          f.kind p == "LetStmt" && p ≥ m.node && f.elems[p]!.next > n
        let ann := match enclosing with
          | some l => (f.nodes l).find? (fun c => isType (f.kind c))
          | none => (f.child m.node "Ret").bind fun r => (f.nodes r)[0]?
        if let some ann := ann then lets := lets.push (n, ann)
      let sc : TyScope := { file := m.file, generics := m.generics, selfTy := none, someAt := .value }
      let (some (_, ann), some field) := (lets[j]?, adt.fields[k]?) | continue
      let .someType [.hidden entries flags] _ := readTy w sc ann | continue
      let mut required : Array TraitApplication := #[]
      for e in entries do
        if let .trait key args := e then
          required := required.push
            { key, receiver := field.ty, arguments := (args.map (·.instantiate #[field.ty])).toArray }
      let _ := flags
      -- at the field, as written
      let src := w.files[adt.file]!.src
      let named := ((src.child adt.node "FieldList").map fun l =>
        (src.nodes l).filter (fun c => src.kind c == "Field")).getD #[]
      let at_ := (named[k]?.bind (src.child · "Ident")).getD adt.node
      let line := src.line at_
      match Queries.checkRequirements w sc #[] [] required with
      | .ok (some _) =>
        out := out.modify adt.file fun res => {res with errors := res.errors.push ("P0283", line)}
      | .ok none => pure ()
      -- a requirement the reference cannot decide leaves the field's
      -- line uncompared
      | .error _ =>
        let skipped := (at_, at_ + 1, line, line, "generic call requirements use unrepresented metadata", false)
        out := out.modify adt.file fun res => {res with skipped := res.skipped.push skipped}
  let (heads, _) := implementationHeads w
  for h in heads do
    if let some (.variable _) := h.parts.head? then
      let source := w.files[h.file]!.src
      if (source.children h.node).any (fun c => source.kind c == "Ident" && source.text c == "derive") then continue
      out := out.modify h.file fun r => {r with errors := r.errors.push ("P0238", source.line h.node)}
  let (headErrors, headSkipped) := coherenceErrors w
  for (fi, pos) in headErrors do
    out := out.modify fi fun r => { r with errors := r.errors.push ("P0235", w.files[fi]!.src.line pos) }
  for (fi, pos) in headSkipped do
    let f := w.files[fi]!.src
    let stop := f.elems[pos]!.next
    let skipped := (pos, stop, f.line pos, f.line (stop - 1),
      "implementation head uses a type not represented by structural coherence checking", true)
    out := out.modify fi fun r => { r with skipped := r.skipped.push skipped }
  -- termination of implementations by their form (RFC 0044)
  let tb := Founded.tables w
  let (founded, rejected) := Founded.check w tb
  w := {w with invalidAssociated := rejected}
  for (fi, code, pos) in founded ++ Founded.acyclic w tb ++ Founded.requirements w tb ++ Finite.check w ++
      Finite.traitValues w (fun fi => !alone && files[fi]!.standard) ++
      someTypes w (fun fi => !alone && files[fi]!.standard) do
    out := out.modify fi fun r => {r with errors := r.errors.push (code, w.files[fi]!.src.line pos)}
  -- what a function's bounds fix through their traits' bounds, in turn
  w := impliedEqualities w tb
  w := {w with implEqualities := w.instances.any fun j =>
    !(declarationEqualities w (Founded.instanceScope j) j.node).isEmpty}
  -- the defaults of generic parameters (`gen.param.default.check`)
  for (_, a) in w.adts.toList do
    let sc : TyScope := {file := a.file, generics := a.generics, selfTy := none}
    for (code, pos) in defaultErrors w sc 0 (boundsOf w sc) false do
      out := out.modify a.file fun r => {r with errors := r.errors.push (code, w.files[a.file]!.src.line pos)}
  for (key, kind) in w.kinds.toList do
    if kind != "TraitItem" then continue
    let some (fi, decl) := w.locate key | continue
    let selfParam : Generic := {decl := w.files[fi]!.src.elems.size, name := "Self", kind := .type}
    let sc : TyScope := {file := fi, generics := #[selfParam] ++ genericsOf w fi decl, selfTy := some (.param 0)}
    for (code, pos) in defaultErrors w sc 1 (boundsOf w sc) true do
      out := out.modify fi fun r => {r with errors := r.errors.push (code, w.files[fi]!.src.line pos)}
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
      for b in ((ttf.src.child d "Bounds").map ttf.src.nodes).getD #[] do
        if ttf.src.kind b != "Bound" then continue
        let some path := ttf.src.child b "PathType" | continue
        let some tok := (segments ttf.src path).1.back? | continue
        match ttf.names[tok]? with
        | some (.builtin _ "Copy") | some (.planned _ "Copy") => copy := true
        | some (.builtin _ "Discard") | some (.planned _ "Discard") =>
          if ttf.src.has b "Question" then discard := false
        | _ => pure ()
      if !copy && !discard then continue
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
      match Queries.checkRequirements w sc (boundsOf w sc) [(ty, copy, discard)] #[] with
      | .ok (some (.copy _)) | .ok (some (.discard _)) =>
        out := out.modify i.file fun r => {r with errors := r.errors.push ("P0225", f.line v)}
      | _ => pure ()
  for (fi, code, pos) in memberErrors w do
    out := out.modify fi fun r => {r with errors := r.errors.push (code, w.files[fi]!.src.line pos)}
  for (fi, pos) in externTypeErrors w do
    out := out.modify fi fun r => { r with errors := r.errors.push ("P0222", w.files[fi]!.src.line pos) }
  -- The standard library's own declarations are checked in a case of
  -- their own (`alone`): in a package's case their results are dropped,
  -- so they are not checked again (the compiler, too, checks std once).
  let skipped (fi : Nat) : Bool := !alone && files[fi]!.standard
  -- the hidden types of each function's `Some` result (`gen.some.result`)
  let mut hidden : Array (String × Array Ty) := #[]
  for s in w.fns do
    if skipped s.file then continue
    -- a generated method's signature is reported at its use; its body is
    -- its template's, checked with the macro
    if let some (fi, node) := s.generatedAt then
      out := out.modify fi fun r => { r with uses := r.uses.push (node, "generated " ++ s.text) }
      continue
    let f := w.files[s.file]!.src
    -- a trait's method has one member table entry, so its own parameters
    -- are not specialized: none is `Closed` (`gen.any.closed`)
    if s.traitOwner.isSome then
      let own := (genericsIn f s.node).size
      for g in s.generics.extract (s.generics.size - own) s.generics.size do
        if g.closed then
          out := out.modify s.file fun r => {r with errors := r.errors.push ("P0225", f.line g.decl)}
    let sc : TyScope := {file := s.file,generics := s.generics,selfTy := s.owner,traitContext := s.traitContext}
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
    out := out.modify s.file fun r => { r with uses := r.uses.push (s.node, s.text) }
    -- the errors of the types the signature writes
    let written := ((f.child s.node "Params").map (fun ps => (f.nodes ps).flatMap (f.nodes ·))).getD #[] ++
      ((f.child s.node "Ret").map (fun r => (f.nodes r) ++
        ((f.child r "NamedRet").map (fun nr => (f.nodes nr).flatMap (f.nodes ·))).getD #[])).getD #[] ++
      -- each permission entry's annotation in `needs` and `gives`
      (#["Needs", "Gives"].flatMap fun clause => ((f.child s.node clause).map fun c =>
        (f.nodes c).filterMap fun entry =>
          if (f.child entry "ProofType").isSome || (f.child entry "If").isSome then none
          else (f.child entry "RefType").orElse fun _ => f.child entry "PathType").getD #[])
    for t in written do
      if isType (f.kind t) then
        let errs := (typeErrors w s.file t (some {file := s.file,generics := s.generics,selfTy := s.owner,traitContext := s.traitContext})).map fun (c, tok) => (c, f.line tok)
        out := out.modify s.file fun r => { r with errors := r.errors ++ errs }
    match checkFn w s with
    | none => pure ()
    | some (.error why) =>
      let stop := f.elems[s.node]!.next
      out := out.modify s.file fun r =>
        { r with skipped := r.skipped.push (s.node, stop, f.line s.node, f.line (stop - 1), why, false) }
    | some (.ok st) =>
      if let some h := st.hidden then hidden := hidden.push (keyOf w.files[s.file]! s.node, h)
      let uses := st.exprs.map (fun (n, t) => (n, "expr " ++ t.text)) ++
        st.locals.toArray.map (fun (d, l) =>
          (d, "local " ++ (if l.mutable then "mut " else "") ++ l.mode.text ++ l.ty.text))
      out := out.modify s.file fun r => { r with uses := r.uses ++ uses, errors := r.errors ++ st.errors, warnings := r.warnings ++ st.warnings }
  for (fi, code, pos) in ownResults w hidden do
    out := out.modify fi fun r => {r with errors := r.errors.push (code, w.files[fi]!.src.line pos)}
  -- the logical code of struct field types
  for (_, a) in w.adts.toList do
    if skipped a.file then continue
    let f := w.files[a.file]!.src
    match checkStruct w a with
    | none => pure ()
    | some (.error why) =>
      let stop := f.elems[a.node]!.next
      out := out.modify a.file fun r =>
        { r with skipped := r.skipped.push (a.node, stop, f.line a.node, f.line (stop - 1), why, false) }
    | some (.ok st) =>
      let uses := st.exprs.map (fun (n, t) => (n, "expr " ++ t.text))
      out := out.modify a.file fun r => { r with uses := r.uses ++ uses, errors := r.errors ++ st.errors, warnings := r.warnings ++ st.warnings }
  -- the logical code of associated values with indices
  for i in w.instances do
    if skipped i.file then continue
    let f := w.files[i.file]!.src
    let some items := f.child i.node "ItemList" | continue
    for m in f.nodes items do
      if f.kind m != "TypeItem" then continue
      match checkAssociated w i m with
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
