import Proverb.CoreSpec.Instances

/-!
# No constant is defined by itself (`core.check.const.order`)

A length may be a constant at its arguments, `[u8; C::BLOCK]`, and a constant
may ask for a size. So a constant, a static or a type could need itself. This
check follows what a program names, at the arguments that it gives, as
`Instances` does for `gen.recursion`, and refuses a circle.

What a constant needs is read from the function that computes it, and not
from its definition in the logic, where types are gone. The function promises
that its result is what the definition says (`Program.constantsOk`). It has no
loop and nothing else that hides what it runs (`ends`). So where no circle is
found, running it ends, and the constant has a value that satisfies its
definition.

A type that needs itself has no size, and a proof about it could show
anything. The terms of a proof do not say at which types it is, so proof
functions and the laws of implementations are followed like the functions that
run.
-/
namespace Proverb.CoreSpec.Kernel
open Proverb.CoreSpec

namespace ConstOrder
open Instances

/-- What is followed. -/
inductive Node where
  /-- A type at known or unknown arguments. -/
  | type (scope : List TyParam) (T : Ty)
  /-- A constant at its arguments. -/
  | const (scope : List TyParam) (k : ConstAt KTm KTy)
  /-- A function at its types, which is called or named. -/
  | fn (i : Instance)
  /-- One that runs to compute a constant, which has no value before that. -/
  | run (i : Instance)
  | static (d : StaticDecl)

def Node.key : Node → String
  | .type scope T => s!"type {constKey.bareKey T} {known scope [T]}"
  | .const scope k => s!"const {constKey k} {known scope (match k with | .mk _ ts _ => ts)}"
  | .fn i => s!"fn {i.key}"
  | .run i => s!"run {i.key}"
  | .static d => s!"static {d.name}"

/-- What a node leads to: all that it names, and of that what it needs. -/
structure Out where
  names : List Node := []
  needs : List Node := []

/-- The constants and the types that a type is written with. Of a type, its
own parts only: each is a node, which leads to the parts of its own. The body
of a trait value type is read with what its binders say of the hidden types. -/
partial def written (P : Program) (scope : List TyParam) (T : Ty) : List Node × List Node :=
  let len : Len KTm KTy → List Node
    | .named k => [.const scope k]
    | _ => []
  let ty (T : Ty) : Node := .type scope T
  match T with
  | .ptr A | .static A | .slice A => ([ty A], [])
  | .array A n => ([], ty A :: len n)
  | .tuple As _ => ([], As.map ty)
  | .fnPtr _ As R | .externFn _ As R => ((R :: As).map ty, [])
  | .named _ As _ _ | .assoc _ _ As _ _ =>
    let isConst : Ty → Bool := fun | .const _ | .value .. => true | _ => false
    ((As.filter (!isConst ·)).map ty, (As.filter isConst).flatMap fun
      | .const n => len n
      | .value _ (.named k) => [.const scope k]
      | _ => [])
  | .const n => ([], len n)
  | .value _ (.named k) => ([], [.const scope k])
  | .logical _ f => ((forms f).map ty, [])
  | .any bs _ body => (bs.flatMap fun b => b.1.flatMap fun (_, args, eqs) => (args ++ eqs.map (·.2)).map ty,
      let P := { P with scope }.inAny bs
      [.type P.scope (normTy P body)])
  | .int .. | .bool | .char | .float _ | .str | .never | .param _ | .value .. => ([], [])
where
  forms : Form KTm KTy → List Ty
    | .plain => []
    | .snap T | .model T | .self T => [T]
    | .parts fs => fs.flatMap forms

section
variable (P : Program)

/-- What a type leads to. Its fields are inline, so it needs them; what a
pointer in them leads to is only named. -/
def ofType (scope : List TyParam) (T : Ty) : Out :=
  let P := { P with scope }
  let (names, needs) := written P scope T
  let fields : List Ty := match T with
    | .named n ts _ es => match P.structs.find? (·.name == n), P.enums.find? (·.name == n) with
      | some d, _ => (d.fields.map (·.2) ++ (d.align.map CTy.const).toList).map (P.partTyAt d.typeParams ts es)
      | none, some d => (d.variants.flatMap (·.2) ++ d.tag.toList).map (P.partTyAt d.typeParams ts es)
      | none, none => []
    | _ => []
  { names, needs := needs ++ fields.map fun F => .type scope (normTy P F) }

/-- A function that the program declares, erased ones included, and its body. -/
def fnOf (g : String) : Option (FnSig KTm KTy × Option (Stmt KTm KTy)) :=
  match P.fnSig g with
  | some sig => some (sig, P.bodyOf g)
  | none => P.erasedFns.lookup g

/-- The types in the bounds of the type parameters `ps`. -/
def boundTys (ps : List TyParam) : List Ty :=
  ps.flatMap fun p => p.bounds.flatMap fun b => b.args ++ b.bindings.map (·.2)

/-! ## What can lead to a constant

A circle passes through a constant, since types and logical definitions that
need themselves without one are refused with their declarations. A
declaration that leads to no constant, whatever its arguments are, is not
followed. This is judged by names alone. -/

/-- The declarations that a type names, `const` for any constant. -/
partial def tyNames : Ty → List String
  | .ptr T | .static T | .slice T => tyNames T
  | .array T n => tyNames T ++ lenNames n
  | .tuple Ts _ => Ts.flatMap tyNames
  | .fnPtr _ Ts R | .externFn _ Ts R => (R :: Ts).flatMap tyNames
  | .named n Ts _ es => s!"type {n}" :: Ts.flatMap tyNames ++ es.flatMap evNames
  | .assoc I _ Ts _ es => s!"trait {I}" :: Ts.flatMap tyNames ++ es.flatMap evNames
  | .const n => lenNames n
  | .value T (.named _) => "const" :: tyNames T
  | .value T _ => tyNames T
  | .logical _ f => (written.forms f).flatMap tyNames
  | .any bs _ body => tyNames body ++ bs.flatMap fun b => b.1.flatMap fun (I, args, eqs) =>
      s!"trait {I}" :: (args ++ eqs.map (·.2)).flatMap tyNames
  | .int .. | .bool | .char | .float _ | .str | .never | .param _ => []
where
  lenNames : Len KTm KTy → List String
    | .named _ => ["const"]
    | _ => []
  evNames : Ev → List String
    | .impl m types _ reqs => s!"impl {m}" :: types.flatMap tyNames ++ reqs.flatMap evNames
    | .bound T _ _ => tyNames T

def boundNames (ps : List TyParam) : List String :=
  ps.flatMap fun p => p.bounds.flatMap fun b =>
    s!"trait {b.trait}" :: (b.args ++ b.bindings.map (·.2)).flatMap tyNames

def targetNames (f : Target KTm KTy) : List String :=
  f.types.flatMap tyNames ++ f.evidence.flatMap tyNames.evNames ++ match f.callee with
    | .fn g => [s!"fn {g}"]
    | .member I args _ _ => s!"trait {I}" :: args.flatMap tyNames

def needNames : Need → List String
  | .call f => targetNames f
  | .address g types evidence => s!"fn {g}" :: types.flatMap tyNames ++ evidence.flatMap tyNames.evNames
  | .trait T witnesses evidence => (T :: witnesses).flatMap tyNames ++ evidence.flatMap tyNames.evNames

def fnNames (sig : FnSig KTm KTy) (body : Option (Stmt KTm KTy)) : List String :=
  (sigTys sig).flatMap tyNames ++ boundNames sig.typeParams ++ match body with
    | some body => (stmtTys body).flatMap tyNames ++ (Instances.needs body).flatMap needNames
        ++ boundNames (body.openedScope (logic P))
    | none => []

/-- What each declaration names. -/
def declared : List (String × List String) :=
  P.structs.map (fun d => (s!"type {d.name}",
      (d.fields.map (·.2) ++ (d.align.map CTy.const).toList).flatMap tyNames
        ++ boundNames d.typeParams ++ d.drop.toList.map (s!"fn {·}")))
    ++ P.enums.map (fun d => (s!"type {d.name}",
      (d.variants.flatMap (·.2) ++ d.tag.toList).flatMap tyNames
        ++ boundNames d.typeParams ++ d.drop.toList.map (s!"fn {·}")))
    ++ P.traits.map (fun t => (s!"trait {t.name}",
      (P.impls.filter (·.trait == t.name)).map (s!"impl {·.name}")
        ++ (t.supers ++ t.assocBounds.map (·.2)).flatMap (fun b =>
          s!"trait {b.trait}" :: (b.args ++ b.bindings.map (·.2)).flatMap tyNames)
        ++ t.members.flatMap (fun m => fnNames P m.2 none) ++ t.defaults.map (s!"fn {·.2}")))
    ++ P.impls.map (fun i => (s!"impl {i.name}",
      (i.ty :: i.args ++ i.assocTys.map (·.2)).flatMap tyNames ++ boundNames i.typeParams
        ++ i.members.map (s!"fn {·.2}")
        ++ ((P.traits.find? (·.name == i.trait)).map fun t => t.defaults.map (s!"fn {·.2}")
            -- what it has to meet beyond the trait
            ++ (t.supers ++ t.assocBounds.map (·.2)).map (s!"trait {·.trait}")).getD []))
    ++ P.fns.map (fun f => (s!"fn {f.1}", fnNames P f.2 (P.bodies.lookup f.1)))
    ++ P.erasedFns.map (fun f => (s!"fn {f.1}", fnNames P f.2.1 f.2.2))

/-- The declarations that lead to a constant. -/
def leading : Std.HashSet String := Id.run do
  let mut named : Std.HashMap String (List String) := {}
  for (d, names) in declared P do
    for n in names do named := named.insert n (d :: named.getD n [])
  let mut out : Std.HashSet String := Std.HashSet.ofList ["const"]
  let mut todo := ["const"]
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    for d in named.getD n [] do
      unless out.contains d do
        out := out.insert d
        todo := d :: todo
  return out

def Node.names : Node → List String
  | .type _ T => tyNames T
  | .const .. => ["const"]
  | .fn i | .run i => s!"fn {i.fn}" :: i.types.flatMap tyNames ++ i.evidence.flatMap tyNames.evNames
  | .static d => tyNames d.ty

/-! ## What stands behind evidence -/

/-- What evidence leads to, also through what the supertraits and the
associated types have to meet. The laws of an implementation can be used
wherever it is known, so they are named, and so are the types that the
evidence is at. Behind a trait value (`all`) the associated types are named
as well: it hides the type, and code that opens it may ask for the size of
any of these. An implementation that leads to no constant is not followed. -/
partial def behind (leads : Std.HashSet String) (all : Bool) (scope : List TyParam) (seen : List String) :
    Ev → List Node × List String
  | .bound .. => ([], seen)
  | e@(.impl m types _ reqs) => Id.run do
    let some i := P.implNamed m | return ([], seen)
    let at' := s!"{m}<{types.map constKey.bareKey}>"
    if seen.contains at' || !(tyNames.evNames e).any leads.contains then return ([], seen)
    let mut seen := at' :: seen
    let E := Env.of i.typeParams types reqs scope
    let mut out := (types ++ boundTys i.typeParams).map fun T => Node.type scope (E.ty P T)
    -- the search refuses such a type
    if types.any (nesting · > nestingLimit) then return (out, seen)
    if all then out := out ++ i.assocTys.map fun (_, T) => Node.type scope (E.ty P T)
    if let some d := P.traits.find? (·.name == i.trait) then
      let args := (i.ty :: i.args).map (E.ty P)
      for (m, sig) in d.members do
        if sig.erased then
          let E := (Env.of d.lead args [e] scope).leave P sig.typeParams (Instances.unknown s!"{i.trait}::{m}")
          let evs := e :: sig.typeParams.flatMap fun p => (E.evidence.lookup p.name).getD []
          if let .ok (g, types, evs) := Erase.memberFn { P with scope := E.scope } i.trait args m
              (sig.typeParams.map fun p => E.ty P p.arg) evs then
            out := out ++ [.fn { fn := g, types, evidence := evs, scope := E.scope }]
    for e in reqs ++ (i.supers ++ i.assocEvidence.flatMap (·.2)).map (E.ev P) do
      let (more, seen') := behind leads all scope seen e
      out := out ++ more
      seen := seen'
    return (out, seen)

/-- The evidence that a body hides in a trait value, or gives to a method
with type parameters of its own that it calls through one. -/
def hides (E : Env) : Need → List Ev
  | .trait _ _ evidence => evidence.map (E.ev P)
  | .call f => match f.callee with
    | .member .. => f.evidence.map (E.ev P)
    | .fn _ => []
  | .address .. => []

/-- The erased function that a call names: a proof function, or a law. -/
def lemma (E : Env) : Need → Option Instance
  | .call f => do
    let types := f.types.map (E.ty P)
    let evs := f.evidence.map (E.ev P)
    let (g, types, evidence) ← match f.callee with
      | .fn g => some (g, types, evs)
      | .member I args m _ => (Erase.memberFn { P with scope := E.scope } I (args.map (E.ty P)) m types evs).toOption
    let (sig, _) ← fnOf P g
    guard sig.erased
    pure { fn := g, types, evidence, scope := E.scope }
  | _ => none

/-- What a function at its types leads to: what it needs, its signature, and
what it uses. One that runs to compute a constant needs that too. Its type
arguments, what it knows of them by its bounds, and what its evidence brings
are only named. -/
def ofFn (leads : Std.HashSet String) (i : Instance) : Out × List Node := Id.run do
  let some (sig, body) := fnOf P i.fn | return ({}, [])
  let E := Env.of sig.typeParams i.types i.evidence i.scope
  let ty (E : Env) (T : Ty) : Node := .type E.scope (E.ty P T)
  let signature := (sigTys sig).map (ty E)
  let known := i.types.map (.type i.scope) ++ (boundTys sig.typeParams).map (ty E)
  let along (all : Bool) (scope : List TyParam) (es : List Ev) : List Node :=
    (es.foldl (init := (([], []) : List Node × List String)) fun (out, seen) e =>
      let (more, seen) := behind P leads all scope seen e
      (out ++ more, seen)).1
  let brought := along false i.scope i.evidence
  let some body := body | return ({ needs := signature, names := known ++ brought }, [])
  let E := E.leave P (body.openedScope (logic P)) (hidden i.fn)
  let asked := Instances.needs body
  let given := asked.flatMap fun
    | .call f => f.types ++ match f.callee with
      | .member _ args _ _ => args
      | .fn _ => []
    | .address _ types _ => types
    | .trait _ witnesses _ => witnesses
  let found := i.needs P
  let aborts := found.aborts.map fun g => Node.fn { fn := g, types := [], evidence := [], scope := [] }
  let calls := found.instances.map Node.fn ++ aborts ++ (asked.filterMap (lemma P E)).map .fn
  return ({ needs := signature
            names := known ++ brought ++ given.map (ty E) ++ along true E.scope (asked.flatMap (hides P E)) },
          (stmtTys body).map (ty E) ++ calls)

/-- Whether every run of a function that computes a constant ends, if those
that it calls do: its body has no loop, calls through no pointer, opens no
trait value, and it has a body. A function that calls itself needs itself.
After a call that aborts, a function would promise anything, so that one does
not end, whether it is called by its name or as the member of a trait. -/
partial def ends (g : String) : Bool :=
  match fnOf P g with
  | none => false
  | some (sig, body) => sig.erased || sig.intrinsic.any (· != .abort) || body.any straight
where
  straight : Stmt KTm KTy → Bool
    | .assign _ (.callPtr ..) _ | .loop .. | .openAny .. => false
    | .var _ _ s | .letE _ _ _ s | .bind _ _ s | .unpack _ s | .destruct _ s | .pack _ _ s
    | .select _ _ _ s | .selectVal _ _ _ _ _ s | .endE _ s | .clear _ s | .hold _ _ _ _ s
    | .release _ _ s | .assign _ _ s | .holdCall _ _ _ _ _ _ s | .enter _ _ _ _ _ s => straight s
    | .case _ _ arms => arms.all fun a => straight a.2.2
    | .casePlace _ _ _ arms => arms.all fun a => straight a.2
    | .join _ _ _ b s => straight b && straight s
    | .jump .. | .continue .. | .break .. | .ret .. | .retPlaces .. | .absurd .. => true

/-- What a constant needs: all that the function that computes it uses. The
type of a constant is the function's result. Its arguments are only named. -/
def ofConst (scope : List TyParam) : ConstAt KTm KTy → Out
  | .mk g types evidence => match P.constants.find? (·.name == g) with
    | none => {}
    | some d => { needs := [.run { fn := d.fn, types, evidence, scope }], names := types.map (.type scope) }

def Node.out (leads : Std.HashSet String) : Node → Out
  | .type scope T => ofType P scope T
  | .const scope k => ofConst P scope k
  | .fn i =>
    let (o, uses) := ofFn P leads i
    { o with names := uses ++ o.names }
  | .run i =>
    let (o, uses) := ofFn P leads i
    { o with needs := o.needs ++ uses.map fun | .fn i => .run i | n => n }
  | .static d => { needs := [.type [] (normTy P d.ty)] }

/-- Where the check starts: each declaration with its parameters unknown. -/
def roots : List Node :=
  let declared (owner : String) (ps : List TyParam) (Ts : List Ty) : List Node :=
    let E := (Env.of [] [] [] []).leave P ps (Instances.unknown owner)
    Ts.map fun T => .type E.scope (E.ty P T)
  let self (n : String) (ps : List TyParam) : List Node :=
    let E := (Env.of [] [] [] []).leave P ps (Instances.unknown n)
    [.type E.scope (.named n (E.types.map (·.2)) [] (E.evidence.flatMap (·.2)))]
  P.structs.flatMap (fun d => self d.name d.typeParams)
    ++ P.enums.flatMap (fun d => self d.name d.typeParams)
    ++ P.impls.flatMap (fun i => declared i.name i.typeParams (i.ty :: i.args ++ i.assocTys.map (·.2)))
    ++ P.constants.map (fun d =>
        let E := (Env.of [] [] [] []).leave P d.typeParams (Instances.unknown d.name)
        .const E.scope (.mk d.name (E.types.map (·.2)) (E.evidence.flatMap (·.2))))
    ++ P.constValues.map (fun v => .const [] v.const)
    ++ (Instances.roots P true).map .fn
    ++ P.statics.map .static

/-- Whether some constant may be a const argument: only then can a size
depend on one that only an implementation knows. -/
def applies : Bool := !P.constants.isEmpty

/-- Nothing that a program names needs itself: the names are followed first,
then a circle is looked for among the needs. -/
def checkAt (limit : Nat := nestingLimit) (many : Nat := instanceLimit) : Chk Unit := do
  unless applies P do return
  let bad (detail : String) : Chk Unit := throw { decl := "", rule := "core.check.const.order", detail }
  -- without the table, a constant is named also where its value is known
  let P := { P with constValues := [] }
  let leads := leading P
  let mut found : Std.HashMap String (List String) := {}
  let mut order : List String := []
  let mut todo := roots P
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if found.contains n.key then continue
    -- what computes a constant has to end, whatever it names
    let computes := match n with | .run _ => true | _ => false
    unless computes || (n.names).any leads.contains do continue
    let deep : Bool := match n with
      | .type _ T => nesting T > limit
      | .const _ (.mk _ ts _) => ts.any (nesting · > limit)
      | .fn i | .run i => i.types.any (nesting · > limit)
      | .static _ => false
    if deep then bad s!"the program names a type that nests more than {limit} deep"
    if found.size ≥ many then bad s!"the program names more than {many} types, constants and functions"
    if let .run i := n then
      unless ends P i.fn do bad "a function that computes a constant may run without end"
    let o := n.out P leads
    found := found.insert n.key (o.needs.map (·.key))
    order := n.key :: order
    todo := o.names ++ o.needs ++ todo
  -- depth first; `onWay` are those on the way here
  let mut done : Std.HashSet String := {}
  for root in order.reverse do
    let mut stack : List (String × List String) := [(root, [])]
    let mut onWay : Std.HashSet String := {}
    while !stack.isEmpty do
      let (k, _) :: rest := stack | break
      if done.contains k && !onWay.contains k then
        stack := rest
        continue
      let some needs := found[k]?
        -- it leads to no constant, and was not followed
        | done := done.insert k
          stack := rest
          continue
      onWay := onWay.insert k
      if needs.any onWay.contains then bad "a constant, a static or a type needs itself"
      match needs.find? (!done.contains ·) with
      | some next => stack := (next, []) :: stack
      | none =>
        done := done.insert k
        onWay := onWay.erase k
        stack := rest
end

end ConstOrder

/-- What chapter 13, `gen.recursion` and `core.check.const.order` ask of a
whole program: a body is checked at unknown types once, and the instances it
needs are followed from there. -/
def Program.checkWhole (P : Program) : Chk Unit := do
  P.check
  ConstOrder.checkAt P
  Instances.checkAt P

end Proverb.CoreSpec.Kernel
