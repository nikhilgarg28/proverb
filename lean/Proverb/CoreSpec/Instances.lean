import Proverb.CoreSpec.Erase

/-!
# The instances a program needs (`gen.recursion`, `mem.block.uninit`)

A program is rejected if it needs a generic function at a type that nests
more than 128 deep. This is the rule as the chapter states it: every
instance is followed, from every function at unknown types and from every
default method for each implementation that inherits it.

A program is also rejected if an instance hands out the bytes of a mem block
that has none, or whose alignment no block has (`mem.block.uninit`). What
hands them out proves that there are some, for blocks of every size.

An unknown type is a type parameter no program can write (`unknown`,
`hidden`), so that `normTy` reads its bounds as it reads those of any other
parameter. Implementations are never looked for in a body: a call names the
one it runs by its evidence (`core.check.evidence`). Only the bounds of an
inherited default method, which no call states, are looked up (`prove`).

The compiler's check (`core/src/generics/instances.rs`) finds
implementations by their types instead, and shares the parts of types. Here
types are trees, so a program in which a type doubles its size with each step
is out of reach.
-/
namespace Proverb.CoreSpec.Kernel
open Proverb.CoreSpec

namespace Instances

/-- The rules this check is of. -/
def rules : List String := ["gen.recursion", "mem.block.uninit", "core.check.const.order"]

/-- How deep the type of an instance may nest. -/
def nestingLimit : Nat := 128

/-- How many instances of one function are followed before giving up. -/
def instanceLimit : Nat := 1000000

/-- How deep a type nests: one more than the deepest of its parts. What is
left of an associated type after normalizing has no definition here, and is
an unknown type. -/
partial def nesting : Ty → Nat
  | .array t n => 1 + deepest [t, .const n]
  | .ptr t | .static t | .slice t => 1 + nesting t
  | .tuple ts _ | .named _ ts _ _ => 1 + deepest ts
  | .fnPtr _ ps r | .externFn _ ps r => 1 + deepest (r :: ps)
  | .any bs _ t => 1 + deepest (t :: bs.flatMap fun b => b.1.flatMap fun e => e.2.1 ++ e.2.2.map Prod.snd)
  | T => 1 + deepest (constTypes T)
where
  deepest (ts : List Ty) : Nat := (ts.map nesting).foldl max 0

/-- The unknown type that stands for the type parameter `a` of `owner`. -/
def unknown (owner a : String) : String := s!"{owner}'{a}"

/-- The unknown type that opening a trait value in `f` introduces as `a`:
the same in every instance of `f`. -/
def hidden (f a : String) : String := s!"{f}'any {a}"

/-- The type comes out of a trait value: it is one a trait value hides, which
`hidden` names in a body and `anyBinder` in the type of a value that ends, or
an associated type of one. -/
partial def isHidden : Ty → Bool
  | .param a => (anyBinderDepth? a).isSome || (a.splitOn "'").getLast?.any (·.startsWith "any ")
  | .assoc _ _ (t :: _) _ _ => isHidden t
  | _ => false

def _root_.Proverb.CoreSpec.Mode.key : Mode → String
  | .val => "val"
  | .shr => "&"
  | .mut => "&mut"

/-- Tells types apart, up to logical indices and evidence. Every associated
type left in a normalized type is one unknown type, or one more where it
comes out of a trait value. -/
partial def key : Ty → String
  | .ptr t => s!"*({key t})"
  | .static t => s!"&({key t})"
  | .array t (.lit n) => s!"[{key t}; {n}]"
  | .array t (.param n) => s!"[{key t}; {n}]"
  | .array t (.named k) => s!"[{key t}; {atKey k}]"
  | .const (.lit n) => s!"{n}"
  | .const (.param n) | .value _ (.param n) => n
  | .value _ (.data d) => datumKey d
  | .const (.named k) | .value _ (.named k) => atKey k
  | .slice t => s!"[{key t}]"
  | .tuple ts _ => s!"({keys ts})"
  | .named n ts _ _ => s!"{n}<{keys ts}>"
  | .fnPtr ms ps r => s!"fn {ms.map (·.key)}({keys ps}) {key r}"
  | .externFn ms ps r => s!"extern {ms.map (·.key)}({keys ps}) {key r}"
  | t@(.assoc ..) => if isHidden t then "?any" else "?"
  | .param n => n
  | .any bs ls t =>
    let bound := fun (b : String × List Ty × List (String × Ty)) =>
      s!"{b.1}<{keys b.2.1}>" ++ String.join (b.2.2.map fun (n,t) => s!" {n}={key t}")
    let binders := bs.map fun b => s!"{b.2.maybeLinear} {b.2.maybeLocal} {b.1.map bound}"
    s!"any<{binders} {ls.length}| {key t}>"
  | .int w s z => s!"int {w} {s} {z}"
  | .bool => "bool"
  | .char => "char"
  | .float w => s!"float {w}"
  | .str => "str"
  | .never => "!"
  | .logical .. => "logical"
where
  keys (ts : List Ty) : String := ", ".intercalate (ts.map key)
  atKey : ConstAt KTm KTy → String
    | .mk g ts _ => s!"constant {g}<{keys ts}>"

/-- A runtime function with a type for each type parameter, the evidence for
their bounds, and the bounds of unknown types. -/
structure Instance where
  fn : String
  types : List Ty
  evidence : List Ev := []
  scope : List TyParam := []

/-- The type and const parameters that `key` shows of a type. -/
partial def shown : Ty → List String
  | .param a | .const (.param a) | .value _ (.param a) => [a]
  | .array t (.param n) => n :: shown t
  | U@(.array t (.named _)) => (t :: constTypes U).flatMap shown
  | U@(.const (.named _)) | U@(.value _ (.named _)) => (constTypes U).flatMap shown
  | .ptr t | .static t | .array t _ | .slice t => shown t
  | .tuple ts _ | .named _ ts _ _ => ts.flatMap shown
  | .fnPtr _ ps r | .externFn _ ps r => (ps ++ [r]).flatMap shown
  | .any bs _ t => (t :: bs.flatMap fun b => b.1.flatMap fun e => e.2.1 ++ e.2.2.map Prod.snd).flatMap shown
  | _ => []

/-- The entries of the scope that say something of the parameters `as`. -/
partial def about (scope : List TyParam) (as : List String) : List TyParam :=
  let more := (scope.filter (as.contains ·.name)).flatMap fun p =>
    p.bounds.flatMap fun b => (b.args ++ b.bindings.map (·.2)).flatMap shown
  let more := more.eraseDups.filter (!as.contains ·)
  if more.isEmpty then scope.filter (as.contains ·.name) else about scope (as ++ more)

/-- What the scope says of the unknown types in `types`. -/
def known (scope : List TyParam) (types : List Ty) : List String :=
  (about scope (types.flatMap shown)).map fun p =>
    let bound := fun (b : Bound) =>
      s!"{b.trait}<{key.keys b.args}| {b.bindings.map fun x => s!"{x.1} = {Instances.key x.2}"}>"
    s!"{p.name}: {p.bounds.map bound}"

/-- Tells instances apart: by their types, and by what the bounds of the
unknown types among them say. -/
def Instance.key (i : Instance) : String :=
  s!"{i.fn}<{key.keys i.types}> {known i.scope i.types}"

/-! ## What a body needs -/

/-- What a body asks for, before its type parameters are replaced. -/
inductive Need where
  /-- A call. -/
  | call (f : Target KTm KTy)
  /-- The address of a function. -/
  | address (g : String) (types : List Ty) (evidence : List Ev)
  /-- The trait value type and the types and evidence a trait value of it
  is made with. -/
  | trait (ty : Ty) (witnesses : List Ty) (evidence : List Ev)

def operandNeeds : Operand KTm KTy → List Need
  | .fnAddr g types _ evidence => [.address g types evidence]
  | _ => []

def argNeeds : Arg KTm KTy → List Need
  | .val o => operandNeeds o
  | _ => []

def rvalNeeds : RVal KTm KTy → List Need
  | .call f args .. => .call f :: args.flatMap argNeeds
  | .callPtr o args => operandNeeds o ++ args.flatMap argNeeds
  | .use o | .repeated o _ | .replace _ o | .transport o .. => operandNeeds o
  | .struct _ fields _ => fields.flatMap (operandNeeds ·.2)
  | .variant _ _ os _ | .tuple os .. | .array _ os => os.flatMap operandNeeds
  | .anyMk ty witnesses _ evidence o => .trait ty witnesses evidence :: operandNeeds o
  | .term _ | .len _ => []

/-- What a body asks for, whether or not it can run. -/
partial def needs : Stmt KTm KTy → List Need
  | .assign _ r s => rvalNeeds r ++ needs s
  | .holdCall _ f args _ _ _ s => .call f :: args.flatMap argNeeds ++ needs s
  | .enter _ f _ args _ s => .call f :: args.flatMap argNeeds ++ needs s
  | .case o _ arms => operandNeeds o ++ arms.flatMap (needs ·.2.2)
  | .casePlace _ _ _ arms => arms.flatMap (needs ·.2)
  | .selectVal o _ _ _ _ s => operandNeeds o ++ needs s
  | .ret o _ => operandNeeds o
  | .join _ _ _ body s | .loop _ _ _ _ _ _ body s => needs body ++ needs s
  | .var _ _ s | .letE _ _ _ s | .bind _ _ s | .unpack _ s | .destruct _ s | .pack _ _ s
  | .openAny _ _ _ _ s | .select _ _ _ s | .endE _ s | .clear _ s | .hold _ _ _ _ s
  | .release _ _ s => needs s
  | .jump .. | .continue .. | .break .. | .retPlaces .. | .absurd .. => []

/-! ## What an instance needs -/

section
variable (P : Program)

/-- The type parameters a declaration sees, replaced. -/
structure Env where
  params : List TyParam
  types : List (String × Ty)
  evidence : List (String × List Ev)
  /-- The bounds of the unknown types that `types` mentions. -/
  scope : List TyParam

def Env.of (params : List TyParam) (types : List Ty) (evidence : List Ev) (scope : List TyParam) : Env :=
  { params, types := (params.map (·.name)).zip types, evidence := evidenceFor params evidence, scope }

def Env.ty (E : Env) (t : Ty) : Ty :=
  normTy { P with scope := E.scope } (P.substTyEv E.types [] E.evidence E.params t)

/-- Evidence with its types normalized. An associated type left in one would
hold evidence of its own, and that of the next call twice as much. -/
partial def normEv (P : Program) : Ev → Ev
  | .impl n types indices reqs => .impl n (types.map (normTy P)) indices (reqs.map (normEv P))
  | .bound t k via => .bound t k via

def Env.ev (E : Env) (e : Ev) : Ev :=
  normEv { P with scope := E.scope } ((P.substEv E.types [] E.evidence E.params e).getD e)

def Env.bound (E : Env) (b : Bound) : Bound :=
  { b with args := b.args.map (E.ty P), bindings := b.bindings.map fun (b : String × Ty) => (b.1, E.ty P b.2) }

/-- The type parameter `p`, called `a`, meets its bounds by those bounds. -/
def ownBounds (p : TyParam) (a : String) : List Ev :=
  p.bounds.zipIdx.map fun (_, k) => .bound (.param a) k []

/-- Parameters that stay unknown: each gets the name `as` gives it, meets
its bounds by those same bounds, and is added to the scope. -/
def Env.leave (E : Env) (ps : List TyParam) (as : String → String) : Env :=
  let E := { E with
    params := E.params ++ ps
    types := E.types ++ ps.map fun (p : TyParam) => (p.name, { p with name := as p.name }.arg)
    evidence := E.evidence ++ ps.map fun (p : TyParam) => (p.name, ownBounds p (as p.name)) }
  let kept : List TyParam :=
    ps.map fun p => { p with name := as p.name, bounds := p.bounds.map (E.bound P) }
  { E with scope := E.scope.filter (fun p => !kept.any (·.name == p.name)) ++ kept }

/-- What following one instance adds to: the instances it needs, and the
types whose member tables and records it passes. -/
structure Found where
  instances : List Instance := []
  /-- Each step that hands out the bytes of a mem block no program may
  have, with what is wrong. -/
  blocks : List (String × String) := []
  passed : List Ty := []
  /-- The functions that abort, for `core.check.const.order`. -/
  aborts : List String := []
  /-- The types ended so far, and the tables passed, by their keys. -/
  seen : List String := []

abbrev M := StateM Found

/-- Whether this is the first time. -/
def first (what : String) : M Bool := do
  if (← get).seen.contains what then return false
  modify fun s => { s with seen := what :: s.seen }
  return true

/-- What is wrong with a mem block of `n` bytes aligned to `al`
(`mem.block.uninit`), as far as they are known. -/
def badBlock : List Ty → Option String
  | [.const n, .const al] =>
    if n == .lit 0 then some "a mem block that has no bytes"
    else match al with
      | .lit a => if isAlignment a then none else some "a mem block whose alignment is not a power of two of at most 2^28"
      | .param _ | .named _ => none
  | _ => none

/-- An instance of `g`, if a program runs it as a function: not an erased
one, whose calls are removed, nor a primitive operation. Of those, one that
hands out the bytes of a mem block says what is wrong with the block. -/
def ask (g : String) (types : List Ty) (evidence : List Ev) (scope : List TyParam) : M Unit := do
  let some sig := P.fnSig g | return
  if let some (.mem op) := sig.intrinsic then
    if let (true, some why) := (op.lendsBytes, badBlock types) then
      modify fun s => { s with blocks := s.blocks ++ [(g, why)] }
  if sig.intrinsic == some .abort then modify fun s => { s with aborts := s.aborts ++ [g] }
  if sig.erased || sig.intrinsic.isSome then return
  modify fun s => { s with instances := s.instances ++ [{ fn := g, types, evidence, scope }] }

/-- Ending a value of the closed type `t` runs the `drop` of every type that
has one of its own among all that the value can hold. -/
partial def ends (scope : List TyParam) (t : Ty) : M Unit := do
  unless ← first s!"end {key t}" do return
  let inside := fun (ps : List TyParam) (ts : List Ty) (es : List Ev) (fields : List Ty) => do
    let E := Env.of ps ts es scope
    for f in fields do ends scope (E.ty P f)
  -- a derived `drop` only ends the parts, and one that borrows or gives a
  -- permission runs only where it is called (`values.drop.discard`)
  let own := fun (ps : List TyParam) (ts : List Ty) (es : List Ev) (derived : Bool) (f : Option String) => do
    let some f := f | return
    let some sig := P.fnSig f | return
    if !derived && isDiscardByDrop { P with scope } 64 ps ts es f then
      ask P f ts (dropEvidence ps ts es sig) scope
  match t with
  | .tuple ts _ => for t in ts do ends scope t
  | .array t _ => ends scope t
  | .any bs _ t =>
    let P' := { P with scope }.inAny bs
    ends P'.scope t
  | .named n ts _ es =>
    if let some d := P.structs.find? (·.name == n) then
      own d.typeParams ts es d.derivedDrop d.drop
      inside d.typeParams ts es (d.fields.map (·.2))
    else if let some d := P.enums.find? (·.name == n) then
      own d.typeParams ts es d.derivedDrop d.drop
      inside d.typeParams ts es (d.variants.flatMap (·.2))
  | _ => return

mutual
/-- What the member table of the bound `b` at the closed type `t` leads to:
each runtime member that `e`, the evidence for the bound, names, one body for
all of the member's own types; and the end of each associated type. -/
partial def table (scope : List TyParam) (b : Bound) (t : Ty) (e : Ev) : M Unit := do
  let .impl .. := e | return
  unless ← first s!"table {b.trait}<{key.keys (t :: b.args)}>" do return
  modify fun s => { s with passed := t :: b.args ++ s.passed }
  let some d := P.traits.find? (·.name == b.trait) | return
  for (m, sig) in d.members do
    if sig.erased then continue
    let E := (Env.of d.lead (t :: b.args) [e] scope).leave P sig.typeParams (unknown s!"{b.trait}::{m}")
    let evs := e :: sig.typeParams.flatMap fun p => (E.evidence.lookup p.name).getD []
    member E.scope b.trait (t :: b.args) m (sig.typeParams.map fun p => E.ty P p.arg) evs
  for a in d.assocs do
    ends P scope (normTy { P with scope } (.assoc b.trait a (t :: b.args) [] [e]))

/-- What passing the closed type `t` for the parameter `p` through a member
table takes: its record, and the table of each of `p`'s bounds, which the
evidence `es` proves. -/
partial def pass (E : Env) (p : TyParam) (t : Ty) (es : List Ev) : M Unit := do
  modify fun s => { s with passed := t :: s.passed }
  ends P E.scope t
  for b in Erase.boundRefs { P with scope := E.params } p do
    let found := fun (c : Bound) => c.trait == b.trait && c.args.map (normTy { P with scope := E.params }) == b.args
    if let some e := P.broughtEv p es found then
      table E.scope (E.bound P b) t e

/-- What a call of the member `m` of the trait `I` runs at the closed `args`,
receiver first. A bound only says that there is an implementation, so the
call needs nothing here; but through a trait value it passes the member's own
types, of which the table behind it knows nothing. -/
partial def member (scope : List TyParam) (I : String) (args : List Ty) (m : String) (types : List Ty)
    (evs : List Ev) : M Unit := do
  match evs with
  | .impl .. :: _ =>
    if let .ok (g, types, evs) := Erase.memberFn { P with scope } I args m types evs then
      -- the `drop` of a type that is `Discard` is the primitive one
      if g == discardDropName then
        for t in types do ends P scope t
      else ask P g types evs scope
  | _ =>
    unless args.head?.any isHidden do return
    let some d := P.traits.find? (·.name == I) | return
    let some sig := d.members.lookup m | return
    let own := d.ownEv m evs
    let E := Env.of (d.lead ++ sig.typeParams) (args ++ types) (evs.take 1 ++ own) scope
    for (p, t) in sig.typeParams.zip types do
      pass E p t ((E.evidence.lookup p.name).getD [])
end

/-- What the need `n` of a body is at the types of its instance. -/
def follow (E : Env) : Need → M Unit
  | .address g types evidence => ask P g (types.map (E.ty P)) (evidence.map (E.ev P)) E.scope
  | .call f => do
    let types := f.types.map (E.ty P)
    let evs := f.evidence.map (E.ev P)
    match f.callee with
    | .fn g =>
      if (P.fnSig g).any (·.intrinsic == some .drop) then
        for t in types do ends P E.scope t
      else ask P g types evs E.scope
    | .member I args m _ => member P E.scope I (args.map (E.ty P)) m types evs
  | .trait ty witnesses evidence => do
    let .any bs _ _ := ty | return
    let ps := (P.inAny bs).scope.drop P.scope.length
    let evs := evidence.map (E.ev P)
    let ws := witnesses.map (E.ty P)
    let F : Env := { params := E.params ++ ps, types := E.types ++ (ps.map (·.name)).zip ws
                     evidence := E.evidence ++ evidenceFor ps evs, scope := E.scope }
    for (p, w) in ps.zip ws do
      pass P F p w ((F.evidence.lookup p.name).getD [])

/-- What an instance needs: the instances, and the types whose tables and
records it passes. -/
def Instance.needs (i : Instance) : Found :=
  match P.fnSig i.fn, P.bodyOf i.fn with
  | some sig, some body =>
    let E := (Env.of sig.typeParams i.types i.evidence i.scope).leave P
      (body.openedScope (logic P)) (hidden i.fn)
    ((Instances.needs body).forM (follow P E) |>.run {}).2
  | _, _ => {}

/-! ## Where a program starts -/

/-- The function at an unknown type for each type parameter. -/
def atUnknown (g : String) (sig : FnSig KTm KTy) : Instance :=
  let E := (Env.of [] [] [] []).leave P sig.typeParams (unknown g)
  { fn := g, types := E.types.map (·.2), evidence := E.evidence.flatMap (·.2), scope := E.scope }

/-- Evidence that `t` meets the bound `b`, by the bounds in scope or by an
implementation whose own requirements are met the same way. The search ends,
since each requirement is below the implementation's head
(`core.check.impl.founded`). -/
partial def prove (P : Program) (t : Ty) (b : Bound) : Option Ev := do
  let t := normTy P t
  let args := b.args.map (normTy P)
  let own := fun (bs : List Bound) => do
    let (k, via) ← P.pathTo t bs fun c => c.trait == b.trait && c.args.map (normTy P) == args
    pure (Ev.bound t k via)
  let e ← match t with
    | .param a => own ((P.scope.find? (·.name == a)).map (·.bounds) |>.getD [])
    | .assoc J N (r@(.param _) :: js) [] _ => own (assocRequirements P (← P.traits.find? (·.name == J)) N r js [])
    | _ =>
      let tuple := match t with | .tuple ts _ => (P.tupleScopeImpl (tupleScopeImplName ts.length)).toList | _ => []
      (tuple ++ P.impls).findSome? fun i => do
        guard (i.trait == b.trait)
        let σ ← matchTys (i.typeParams.map (·.name)) [] (i.ty :: i.args) (t :: args)
        let ι ← implIndices i (t :: args) (some b.indices)
        let types ← i.typeParams.mapM fun p => σ.lookup p.name
        let reqs ← i.typeParams.flatMapM fun p => p.bounds.mapM fun r => do
          prove P (← σ.lookup p.name) (r.subst σ)
        let idx ← i.indices.mapM fun (x, _) => ι.lookup x
        pure (Ev.impl i.name types idx reqs)
  -- a binding to a logical type says nothing of what runs
  guard (b.bindings.all fun (n, u) => match normTy P u with
    | .logical .. => true
    | u => normTy P (.assoc b.trait n (t :: args) [] [e]) == u)
  pure e

/-- The default body `g` of the member `m` at the implementation `i`, which
inherits it: the implementation's parameters are unknown, and so are the
method's own, except for one that stands for an associated type of an
earlier one, which is that type (`gen.trait.where`). None if `i` does not
meet the bounds the method has beyond the trait's. -/
def inherited (i : Impl) (d : TraitDecl) (g : String) (sig : FnSig KTm KTy) : Option Instance := do
  let E := (Env.of [] [] [] []).leave P i.typeParams (unknown i.name)
  let mut F := Env.of [] [] [] E.scope
  let lead := (i.ty :: i.args).map (E.ty P)
  for (p, j) in sig.typeParams.zipIdx do
    let known : Option Ty := lead[j]? <|> (F.params.findSome? fun q =>
      (q.bounds.zip ((F.evidence.lookup q.name).getD [])).findSome? fun (b, e) =>
        (b.bindings.find? (·.2 == .param p.name)).bind fun (n, _) => do
          pure (normTy { P with scope := F.scope }
            (.assoc b.trait n ((← F.types.lookup q.name) :: b.args.map (F.ty P)) [] [e])))
    match known with
    | none => F := F.leave P [p] (unknown s!"{i.name}::{g}")
    | some t =>
      let S := { P with scope := F.scope }
      -- a binding to a parameter not reached yet says what that one is
      let later := (sig.typeParams.drop j).map (·.name)
      let es ← p.bounds.mapM fun b =>
        let b := { b with bindings := b.bindings.filter fun (_, t) => !later.any (t == .param ·) }
        let b := { F with types := F.types ++ [(p.name, t)], params := F.params ++ [p] }.bound P b
        prove S t b
      guard (p.maybeLinear || isDiscardF S 64 t)
      guard (!p.copy || isCopyF S 64 t)
      F := { F with params := F.params ++ [p], types := F.types ++ [(p.name, t)]
                    evidence := F.evidence ++ [(p.name, es)] }
  guard (d.lead.length == lead.length)
  pure { fn := g, types := F.types.map (·.2), evidence := F.evidence.flatMap (·.2), scope := F.scope }

/-- The instances every program needs, used or not; with `all`, erased
functions are among them. -/
def roots (all : Bool := false) : List Instance :=
  let runs := fun (sig : FnSig KTm KTy) => (all || !sig.erased) && sig.intrinsic.isNone
  let fns := if all then P.fns ++ P.erasedFns.map fun (g, sig, _) => (g, sig) else P.fns
  let functions := (fns.filter fun (_, sig) => runs sig).map fun (g, sig) => atUnknown P g sig
  functions ++ P.impls.flatMap fun i => ((P.traits.find? (·.name == i.trait)).map fun d =>
    d.defaults.filterMap fun (m, g) => do
      guard (i.members.lookup m).isNone
      let sig ← P.fnSig g
      guard (runs sig)
      inherited P i d g sig).getD []

/-! ## The check -/

/-- `gen.recursion`: no instance the program needs is at a type that nests
more than `limit` deep; and `mem.block.uninit`: none hands out the bytes of a
mem block that has none. Gives how many instances each function has. -/
def followAt (limit : Nat := nestingLimit) (many : Nat := instanceLimit) : Chk (Std.HashMap String Nat) := do
  let tooDeep := fun (t : Ty) => nesting t > limit
  let bad := fun (decl detail : String) =>
    (throw { decl, rule := "gen.recursion", detail } : Chk Unit)
  let mut seen : Std.HashSet String := {}
  let mut count : Std.HashMap String Nat := {}
  for root in roots P do
    if root.types.any tooDeep then
      bad root.fn s!"{root.fn} is needed at a type that nests more than {limit} deep"
    let mut todo := [root]
    while !todo.isEmpty do
      let i :: rest := todo | break
      todo := rest
      if seen.contains i.key then continue
      seen := seen.insert i.key
      let n := count.getD i.fn 0 + 1
      if n > many then bad i.fn s!"{i.fn} is needed at more than {many} lists of types"
      count := count.insert i.fn n
      let found := i.needs P
      for j in found.instances do
        if j.types.any tooDeep then
          bad i.fn s!"{i.fn} needs {j.fn} at a type that nests more than {limit} deep"
      if found.passed.any tooDeep then
        bad i.fn s!"{i.fn} passes the members of a type that nests more than {limit} deep"
      if let (g, why) :: _ := found.blocks then
        throw { decl := i.fn, rule := "mem.block.uninit", detail := s!"{i.fn} calls {g} on {why}" }
      todo := found.instances ++ todo
  pure count

def checkAt (limit : Nat := nestingLimit) (many : Nat := instanceLimit) : Chk Unit := do
  let _ ← followAt P limit many

end

end Instances

end Proverb.CoreSpec.Kernel
