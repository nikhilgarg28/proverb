import Reference.Shared
import Reference.RuleSite

namespace Reference.Shared
open Proverb.CoreSpec

inductive Problem where
  | reject (id : String)
  | rejectMany (ids : List String)
  | modelError (reason : String)
  | gap (why : String)
  | silent (part : String)
  | conflict (part left right : String)
  deriving DecidableEq, Repr

abbrev Names := List (String × Ty)

def atomType (w : World) (env : Names) : Atom → Option Ty
  | .unit => some .unit
  | .negativeUnsigned _ bits => some (.int bits false)
  | .applied f _ => (w.functions.lookup f).map Header.result
  | .num _ n s => some (.int n s)
  | .bool _ => some .bool
  | .localVar x => env.lookup x
  | .field x f => do
    let .record t ← env.lookup x | none
    (← w.records.lookup t).fields.lookup f
  | .construct t _ => some (.record t)
  | .element x _ => do
    let .array t _ ← env.lookup x | none
    return t

def fits (v : Int) (w : Nat) (s : Bool) : Bool :=
  if s then decide (-(2 ^ (w-1)) ≤ v ∧ v < 2 ^ (w-1)) else decide (0 ≤ v ∧ v < 2 ^ w)

def scalar : Ty → Bool
  | .int .. | .bool | .unit => true
  | _ => false

abbrev Status := Option Problem
def status : Work.Outcome α → Status
  | .accept _ => none
  | .reject n => some (if n.otherRules.isEmpty then .reject n.rule else .rejectMany (n.rule::n.otherRules))
  | .unspecified _ (.unmodelled why) | .unspecified _ (.disabled why) => some (.gap why)
  | .unspecified _ (.modelError why) => some (.modelError why)
  | .unspecified _ (.silent part) => some (.silent part)
  | .unspecified _ (.conflict part left right) => some (.conflict part left right)

-- One structural traversal supplies child continuations to node-local
-- algebras. A continuation receives its own state, never the sibling's.
inductive Layer (α : Type u) where
  | done
  | implicitReturn
  | afterTerminal (terminal following : α)
  | ret (a : Atom)
  | bind (x : String) (a : Atom) (k : α)
  | call (f x : String) (k : α)
  | elements (f x i j : String) (k : α)
  | branch (c : String) (l r k : α)
  | loop (written : List String) (body next : α)
  | transfer (way : Direction)
  | tailIf (c : String) (l r : α)
  | statement (a : Atom) (k : α)
  | pending (x : String) (ty : Ty) (k : α)
  | assign (x : String) (a : Atom) (k : α)
  | valueIf (c : String) (a b : Atom) (discard : Bool) (k : α)

-- Only element calls mutate existing bindings in the fragment.
def Tree.written : Tree → List String
  | .elements _ x _ _ k => x :: k.written
  | .branch _ a b k => a.written ++ b.written ++ k.written
  | .loop a b | .tailIf _ a b => a.written ++ b.written
  | .assign x _ k => x :: k.written
  | .bind _ _ k | .call _ _ k | .statement _ k | .pending _ _ k | .valueIf _ _ _ _ k => k.written
  | .afterTerminal _ _ | .ret _ | .done | .implicitReturn | .transfer _ => []

def Tree.fold (alg : String → Layer α → α) (p : String) : Tree → α
  | .transfer d => alg p (.transfer d)
  | .loop body k => alg p (.loop body.written (body.fold alg (p ++ ".body")) (k.fold alg (p ++ ".next")))
  | .done => alg p .done
  | .implicitReturn => alg p .implicitReturn
  | .afterTerminal t k => alg p (.afterTerminal (t.fold alg (p ++ ".end")) (k.fold alg (p ++ ".next")))
  | .ret a => alg p (.ret a)
  | .bind x a k => alg p (.bind x a (k.fold alg (p ++ ".next")))
  | .call f x k => alg p (.call f x (k.fold alg (p ++ ".next")))
  | .elements f x i j k => alg p (.elements f x i j (k.fold alg (p ++ ".next")))
  | .branch c l r k => alg p (.branch c (l.fold alg (p ++ ".yes")) (r.fold alg (p ++ ".no"))
      (k.fold alg (p ++ ".next")))
  | .tailIf c l r => alg p (.tailIf c (l.fold alg (p ++ ".yes")) (r.fold alg (p ++ ".no")))
  | .statement a k => alg p (.statement a (k.fold alg (p ++ ".next")))
  | .pending x t k => alg p (.pending x t (k.fold alg (p ++ ".next")))
  | .assign x a k => alg p (.assign x a (k.fold alg (p ++ ".next")))
  | .valueIf c a b d k => alg p (.valueIf c a b d (k.fold alg (p ++ ".next")))

abbrev Bindings := List (String × String)

-- Resolve the initializer before introducing the new binder.
def resolve (p : String) (layer : Layer (Bindings → Tree)) (env : Bindings) : Tree :=
  let name := fun x => (env.lookup x).getD x
  let fresh := fun x => if (env.lookup x).isSome then "$local." ++ p else x
  let use : Atom → Atom := fun a => match a with
    | .localVar x => .localVar (name x)
    | .field x f => .field (name x) f
    | .applied f x => .applied f (name x)
    | .element x i => .element (name x) i
    | _ => a
  match layer with
  | .transfer d => .transfer d
  | .loop _ b k => .loop (b env) (k env)
  | .done => .done
  | .implicitReturn => .implicitReturn
  | .afterTerminal t k => .afterTerminal (t env) (k env)
  | .ret a => .ret (use a)
  | .bind x a k => .bind (fresh x) (use a) (k ((x,fresh x)::env))
  | .pending x t k => .pending (fresh x) t (k ((x,fresh x)::env))
  | .assign x a k => .assign (name x) (use a) (k env)
  | .statement a k => .statement (use a) (k env)
  | .call f x k => .call f (name x) (k env)
  | .elements f x i j k => .elements f (name x) (name i) (name j) (k env)
  | .branch c a b k => .branch (name c) (a env) (b env) (k env)
  | .tailIf c a b => .tailIf (name c) (a env) (b env)
  | .valueIf c a b d k => .valueIf (name c) (use a) (use b) d (k env)

def atType (p rule : String) := Node.at .typing p rule

inductive TypeSite where
  | statement (node : Layer Unit)
  | atom (a : Atom)
  | expect (actual expected : Option Ty)
  | call (fn : String) (args : List (Mode × Option Ty))
  | ignored (result : Ty) (conditional : Bool)
  | array (base : String)
  | record (name : String)
  | declarations
  | need (q : Need)

structure TypeInput where
  node : TypeSite
  world : World
  locals : Names := []
  reachable : Bool := true

-- spec: ops.reachable
def opsReachable : Rule TypeInput Ty where
  id := "ops.reachable"
  checkParts := ["statement reachable"]
  applies input := match input.node with
    | .statement .done | .statement .implicitReturn | .statement (.afterTerminal ..) => false
    | .statement _ => true
    | _ => false
  says input := {checks := [("statement reachable",input.reachable)]}

-- spec: types.primitive
def typesPrimitive : Rule TypeInput Ty where
  id := "types.primitive"
  checkParts := ["type agreement", "contract operand types"]
  applies input := match input.node with
    | .atom .unit | .atom (.bool _) | .atom (.num ..) | .expect .. | .need _ => true
    | _ => false
  says input := match input.node with
    | .atom a => {answers := (atomType input.world input.locals a).toList.map ("expression type", ·)}
    | .expect actual expected => {checks := [("type agreement",decide (actual = expected))]}
    | .need q =>
      let word := fun x => decide (input.locals.lookup x = some Ty.word)
      {checks := [("contract operand types", match q with
        | .bound x _ => word x
        | .apart x y | .lt x y => word x && word y)]}
    | _ => {}

-- spec: types.literal.range
def typesLiteralRange : Rule TypeInput Ty where
  id := "types.literal.range"
  checkParts := ["literal fits"]
  applies input := match input.node with | .atom (.num ..) => true | _ => false
  says input := match input.node with
    | .atom (.num n b s) => {checks := [("literal fits",fits n b s)]}
    | _ => {}

-- spec: ops.int.neg
def opsIntNeg : Rule TypeInput Ty where
  id := "ops.int.neg"
  checkParts := ["signed negation"]
  applies input := match input.node with | .atom (.negativeUnsigned ..) => true | _ => false
  says _ := {checks := [("signed negation",false)]}

-- spec: values.place
def valuesPlace : Rule TypeInput Ty where
  id := "values.place"
  applies input := match input.node with | .atom (.localVar _) | .atom (.field ..) => true | _ => false
  says input := match input.node with
    | .atom a => {answers := (atomType input.world input.locals a).toList.map ("expression type", ·)}
    | _ => {}

-- spec: values.modes.call-site
def valuesModesCallSite : Rule TypeInput Ty where
  id := "values.modes.call-site"
  checkParts := ["argument modes and types"]
  applies input := match input.node with | .call .. => true | _ => false
  says input := match input.node with
    | .call f args => match input.world.functions.lookup f with
      | none => {}
      | some h =>
        {checks := [("argument modes and types",decide (h.params.map (fun (_,m,t) => (m,some t)) = args))]
         answers := [("call result type",h.result)]}
    | _ => {}

-- spec: types.struct.literal
def typesStructLiteral : Rule TypeInput Ty where
  id := "types.struct.literal"
  checkParts := ["literal fields"]
  applies input := match input.node with | .atom (.construct ..) => true | _ => false
  says input := match input.node with
    | .atom (.construct t fs) => match input.world.records.lookup t with
      | none => {}
      | some d =>
        let names := fs.map Prod.fst
        {checks := [("literal fields",d.fields.length == names.length &&
          d.fields.all (names.contains ·.1) && names.eraseDups.length == names.length)]}
    | _ => {}

-- spec: values.element.move
def valuesElementMove : Rule TypeInput Ty where
  id := "values.element.move"
  checkParts := ["element can be copied"]
  applies input := match input.node with | .atom (.element ..) => true | _ => false
  says input := match input.node with
    | .atom a => {checks := [("element can be copied",(atomType input.world input.locals a).any input.world.copyTy)]}
    | _ => {}

-- spec: types.array
def typesArray : Rule TypeInput Ty where
  id := "types.array"
  checkParts := ["array element type"]
  applies input := match input.node with | .array _ => true | _ => false
  says input := match input.node with
    | .array x => match input.locals.lookup x with
      | some (.array elem _) => {answers := [("array element type",elem)]}
      | _ => {checks := [("array element type",false)]}
    | _ => {}

-- spec: ops.statement.value
def opsStatementValue : Rule TypeInput Ty where
  id := "ops.statement.value"
  checkParts := ["statement result"]
  applies input := match input.node with | .ignored _ false => true | _ => false
  says input := match input.node with
    | .ignored t _ => {checks := [("statement result",t == .unit)]}
    | _ => {}

-- spec: ops.statement.result
def opsStatementResult : Rule TypeInput Ty where
  id := "ops.statement.result"
  checkParts := ["statement result"]
  applies input := match input.node with | .ignored _ true => true | _ => false
  says input := match input.node with
    | .ignored t _ => {checks := [("statement result",t == .unit)]}
    | _ => {}

-- spec: types.class.copy
def typesClassCopy : Rule TypeInput Ty where
  id := "types.class.copy"
  checkParts := ["Copy declaration"]
  applies input := match input.node with | .record _ => true | _ => false
  says input := match input.node with
    | .record x => match input.world.records.lookup x with
      | some d => {checks := [("Copy declaration",!d.copy || (!d.drop && d.fields.all (input.world.copyTy ·.2)))]}
      | none => {}
    | _ => {}

def uniqueNames (names : List String) := names.eraseDups.length == names.length

-- spec: mod.names.collision
def modNamesCollision : Rule TypeInput Ty where
  id := "mod.names.collision"
  checkParts := ["distinct declarations"]
  applies i := match i.node with | .declarations => true | _ => false
  says i := {checks := [("distinct declarations",
    uniqueNames (i.world.functions.map Prod.fst) &&
    uniqueNames (i.world.records.map Prod.fst) &&
    i.world.functions.all (fun (_,h) => uniqueNames (h.params.map Prod.fst)) &&
    i.world.records.all (fun (_,r) => uniqueNames (r.fields.map Prod.fst)))]}

def inlineRecords : Ty → List String
  | .record x => [x]
  | .array t _ => inlineRecords t
  | _ => []

def finiteRecord (w : World) : Nat → List String → String → Bool
  | 0, _, _ => false
  | n+1, path, x =>
    !path.contains x && ((w.records.lookup x).map fun r =>
      r.fields.all fun (_,t) => (inlineRecords t).all (finiteRecord w n (x::path))).getD true

-- spec: types.decl.finite
def typesDeclFinite : Rule TypeInput Ty where
  id := "types.decl.finite"
  checkParts := ["finite inline records"]
  applies i := match i.node with | .declarations => true | _ => false
  says i := {checks := [("finite inline records", i.world.records.all fun (x,_) =>
    finiteRecord i.world (i.world.records.length + 1) [] x)]}

def knownType (w : World) (t : Ty) : Bool :=
  (inlineRecords t).all fun x => (w.records.lookup x).isSome

def knownDeclarations (w : World) : Bool :=
  w.records.all (fun (_,r) => r.fields.all fun (_,t) => knownType w t) &&
  w.functions.all (fun (_,h) => knownType w h.result && h.params.all fun (_,_,t) => knownType w t)

def typingRules : List (Rule TypeInput Ty) :=
  [opsReachable, typesPrimitive, typesLiteralRange, opsIntNeg, valuesPlace, valuesModesCallSite,
   typesStructLiteral, valuesElementMove, typesArray, opsStatementValue, opsStatementResult, typesClassCopy,
   modNamesCollision, typesDeclFinite]

def typeCheck (p : String) (input : TypeInput) (parts : List String) : Build Unit :=
  RuleSite.check .typing p parts input typingRules

def typeAnswer (p : String) (input : TypeInput) (part : String) (checks : List String := []) : Build Ty := do
  let ans ← RuleSite.run .typing p (part::checks) input typingRules
  match ans.lookup part with
  | some t => pure t
  | none => RuleSite.silent .typing p part

def typeCall (w : World) (p f : String) (args : List (Mode × Option Ty)) : Build Ty :=
  do
    let some sig := w.functions.lookup f
      | return ← .blocked (atType p "mod.names.lookup") "mod.names.lookup"
    let result ← typeAnswer p ⟨.call f args,w,[],true⟩ "call result type" ["argument modes and types"]
    if !sig.needs.isEmpty then
      return ← .blocked (atType p "fn.contract.discharge") "fn.contract.discharge"
    return result

def typeAtom (w : World) (env : Names) (p : String) (a : Atom) : Build Ty := do
  let here : TypeInput := {node := .atom a, world := w, locals := env}
  match a with
  | .unit | .bool _ => typeAnswer p here "expression type"
  | .negativeUnsigned .. =>
    typeCheck p here ["signed negation"]
    RuleSite.modelError .typing p "unsigned negation permitted"
  | .num .. => typeAnswer p here "expression type" ["literal fits"]
  | .localVar _ | .field .. =>
    if (atomType w env a).isNone then .blocked (atType p "mod.names.lookup") "mod.names.lookup"
    else typeAnswer p here "expression type"
  | .applied f x => typeCall w p f [(.val,env.lookup x)]
  | .construct t _ =>
    if (w.records.lookup t).isNone then
      return ← .blocked (atType p "types.struct.literal") "record resolution"
    typeCheck p here ["literal fields"]
    .blocked (atType p "core.check.pack") "aggregate packing"
  | .element .. =>
    typeCheck p here ["element can be copied"]
    .blocked (atType p "core.check.element") "by-value element"

abbrev Typing := Names → Build Unit

def typeNode (implicit : List String) (w : World) (r : Ty) (p : String) (layer : Layer Typing) :
    Typing := fun env => do
  let site := fun n => ({node := n,world := w,locals := env} : TypeInput)
  let check := fun a b => typeCheck p (site (.expect a b)) ["type agreement"]
  let ignored := fun t cond => typeCheck p (site (.ignored t cond)) ["statement result"]
  match layer with
  | .transfer _ | .done => pure ()
  | .loop _ b k => b env; k env
  | .implicitReturn => if implicit.contains p then check (some .unit) (some r) else pure ()
  | .afterTerminal t k => t env; k env
  | .ret a => check (some (← typeAtom w env p a)) (some r)
  | .bind x a k => k ((x,← typeAtom w env p a)::env)
  | .call f x k =>
    ignored (← typeCall w p f [(.val,env.lookup x)]) false
    k env
  | .elements f x i j k =>
    check (env.lookup i) (some Ty.word)
    check (env.lookup j) (some Ty.word)
    let elem ← typeAnswer p (site (.array x)) "array element type"
    ignored (← typeCall w p f [(.mut,some elem),(.mut,some elem)]) false
    k env
  | .branch c l b k =>
    check (env.lookup c) (some .bool)
    l env; b env; k env
  | .tailIf c l b =>
    check (env.lookup c) (some .bool)
    l env; b env
  | .statement a k =>
    ignored (← typeAtom w env p a) false
    k env
  | .pending .. => .blocked (atType p "values.local") "deferred initialization"
  | .assign .. => .blocked (atType p "values.local") "reassignment"
  | .valueIf c a b discardResult k =>
    check (env.lookup c) (some .bool)
    let left ← typeAtom w env (p ++ ".yes") a
    check (some left) (some (← typeAtom w env (p ++ ".no") b))
    if discardResult then
      return ← .blocked (atType p "elab.join.value") "discarded conditional result"
    ignored left true
    k env

def Layer.syntax : Layer α → Layer Unit
  | .done => .done
  | .implicitReturn => .implicitReturn
  | .afterTerminal .. => .afterTerminal () ()
  | .ret a => .ret a
  | .bind x a _ => .bind x a ()
  | .call f x _ => .call f x ()
  | .elements f x i j _ => .elements f x i j ()
  | .branch c .. => .branch c () () ()
  | .loop w .. => .loop w () ()
  | .transfer d => .transfer d
  | .tailIf c .. => .tailIf c () ()
  | .statement a _ => .statement a ()
  | .pending x t _ => .pending x t ()
  | .assign x a _ => .assign x a ()
  | .valueIf c a b d _ => .valueIf c a b d ()

structure Reach where
  finishes : Bool := true
  breaksHere : Bool := false
  check : Bool → Build Unit := fun _ => pure ()
  implicit : List String := []

-- Written control flow, independent of values and proof search. A block
-- consumes its inner loop's breaks. The implicit unit return isn't a statement.
def Reach.thenBlock (a b : Reach) : Reach :=
  ⟨a.finishes && b.finishes, a.breaksHere || (a.finishes && b.breaksHere), fun canEnter => do
    a.check canEnter
    b.check (canEnter && a.finishes), a.implicit ++ if a.finishes then b.implicit else []⟩

def reachNode (w : World) (p : String) (node : Layer Reach) : Reach :=
  let check := fun r =>
    RuleSite.check .typing p ["statement reachable"] {node := .statement node.syntax, world := w, reachable := r}
      typingRules
  let statement : Reach := {check}
  match node with
  | .done => {}
  | .implicitReturn => {implicit := [p]}
  | .afterTerminal a b => a.thenBlock b
  | .ret _ => { statement with finishes := false }
  | .transfer d => { statement with finishes := false, breaksHere := d == .leave }
  | .loop _ body next =>
    (⟨body.breaksHere,false,fun r => check r *> body.check r,body.implicit⟩ : Reach).thenBlock next
  | .branch _ yes no next =>
    (⟨yes.finishes || no.finishes, yes.breaksHere || no.breaksHere,
      fun r => check r *> yes.check r *> no.check r,yes.implicit ++ no.implicit⟩ : Reach).thenBlock next
  | .tailIf _ yes no =>
    ⟨false, yes.breaksHere || no.breaksHere,fun r => check r *> yes.check r *> no.check r,yes.implicit ++ no.implicit⟩
  | .bind _ _ k | .call _ _ k | .elements _ _ _ _ k | .statement _ k
  | .pending _ _ k | .assign _ _ k | .valueIf _ _ _ _ k => statement.thenBlock k

def typing (p : Input) : Build Input := do
  typeCheck "declarations" {node := .declarations,world := p.world} ["distinct declarations","finite inline records"]
  if !knownDeclarations p.world || !knownType p.world p.header.result ||
      !(p.header.params.all fun (_,_,t) => knownType p.world t) then
    return ← .blocked (atType "declarations" "mod.names.lookup") "mod.names.lookup"
  let reach := p.body.fold (reachNode p.world) "body"
  reach.check true
  let env := p.header.params.map fun (x,_,t) => (x,t)
  for (x,_) in p.world.records do
    typeCheck x ⟨.record x,p.world,env,true⟩ ["Copy declaration"]
  for q in p.header.needs do
    typeCheck "needs" ⟨.need q,p.world,env,true⟩ ["contract operand types"]
  p.body.fold (typeNode reach.implicit p.world p.header.result) "body" env
  return p

end Reference.Shared
