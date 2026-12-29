import Reference.Shared
import Reference.RuleSite

namespace Reference.Shared
open Proverb.CoreSpec

inductive Problem where
  | reject (id : String)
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
  | .reject n => some (.reject n.rule)
  | .unspecified _ (.unmodelled why) | .unspecified _ (.disabled why) => some (.gap why)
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

def atType (p rule : String) := Node.mk .typing p rule

def typeCall (w : World) (p f : String) (args : List (Mode × Option Ty)) : Build Ty :=
  let node := atType p "values.modes.call-site"
  match w.functions.lookup f with
  | none => .blocked node "callee resolution"
  | some h =>
    if h.params.map (fun (_,m,t) => (m,some t)) = args then Build.act node h.result
    else .reject node

def typeAtom (w : World) (env : Names) (p : String) (a : Atom) : Build Ty := do
  match a with
  | .unit | .bool _ => pure ()
  | .negativeUnsigned .. => return ← .reject (atType p "ops.int.neg")
  | .num n b s => Build.test (atType p "types.literal.range") (fits n b s)
  | .localVar _ | .field .. =>
    let n := atType p "values.place"
    let some t := atomType w env a | return ← .blocked n "binding resolution"
    return ← Build.act n t
  | .applied f x => return ← typeCall w p f [(.val,env.lookup x)]
  | .construct t fs =>
    let n := atType p "types.struct.literal"
    let some d := w.records.lookup t | return ← .blocked n "record resolution"
    let names := fs.map Prod.fst
    Build.test n (d.fields.length == names.length && d.fields.all (names.contains ·.1) &&
      names.eraseDups.length == names.length)
    return ← .blocked (atType p "core.check.pack") "aggregate packing"
  | .element .. =>
    Build.test (atType p "values.element.move") ((atomType w env a).any w.copyTy)
    return ← .blocked (atType p "core.check.element") "by-value element"
  return ← Build.act (atType p "types.primitive") ((atomType w env a).getD .unit)

abbrev Typing := Names → Build Unit

def typeNode (w : World) (r : Ty) (p : String) (layer : Layer Typing) : Typing := fun env => do
  let check := fun (t u : Option Ty) => Build.test (atType p "types.primitive") (decide (t = u))
  match layer with
  | .transfer _ => pure ()
  | .loop _ b k => b env; k env
  | .done => pure ()
  | .implicitReturn => check (some .unit) (some r)
  | .afterTerminal t k => t env; k env
  | .ret a => check (some (← typeAtom w env p a)) (some r)
  | .bind x a k =>
    let t ← typeAtom w env p a
    k (← Build.act (atType p "values.local") ((x,t)::env))
  | .call f x k =>
    let result ← typeCall w p f [(.val,env.lookup x)]
    Build.test (atType p "ops.statement.value") (decide (result = .unit))
    k env
  | .elements f x i j k =>
    check (env.lookup i) (some Ty.word)
    check (env.lookup j) (some Ty.word)
    let some (.array t _) := env.lookup x | return ← .reject (atType p "types.array")
    let elem ← Build.act (atType p "types.array") (some t)
    let result ← typeCall w p f [(.mut,elem),(.mut,elem)]
    Build.test (atType p "ops.statement.value") (decide (result = .unit))
    k env
  | .branch c l b k =>
    check (env.lookup c) (some .bool)
    l env; b env; k env
  | .tailIf c l b =>
    check (env.lookup c) (some .bool)
    l env; b env
  | .statement a k =>
    Build.test (atType p "ops.statement.value") (decide ((← typeAtom w env p a) = .unit))
    k env
  | .pending .. => .blocked (atType p "values.local") "deferred initialization"
  | .assign .. => .blocked (atType p "values.local") "reassignment"
  | .valueIf c a b ignored k =>
    check (env.lookup c) (some .bool)
    let left ← typeAtom w env (p ++ ".yes") a
    check (some left) (some (← typeAtom w env (p ++ ".no") b))
    if ignored then return ← .blocked (atType p "elab.join.value") "discarded conditional result"
    Build.test (atType p "ops.statement.result") (decide (left = .unit))
    k env

-- spec: ops.reachable
def opsReachable : Rule Bool Bool where
  id := "ops.reachable"
  applies _ := true
  says reachable := {checks := [reachable], answers := [("statement reachable", reachable)]}

structure Reach where
  finishes : Bool := true
  breaksHere : Bool := false
  check : Bool → Build Unit := fun _ => pure ()

-- Written control flow, independent of values and proof search. A block
-- consumes its inner loop's breaks. The implicit unit return isn't a statement.
def Reach.thenBlock (a b : Reach) : Reach :=
  ⟨a.finishes && b.finishes, a.breaksHere || (a.finishes && b.breaksHere), fun canEnter => do
    a.check canEnter
    b.check (canEnter && a.finishes)⟩

def reachNode (p : String) (node : Layer Reach) : Reach :=
  let check := fun r => RuleSite.one .typing p "statement reachable" r [opsReachable] *> pure ()
  let statement : Reach := {check}
  match node with
  | .done | .implicitReturn => {}
  | .afterTerminal a b => a.thenBlock b
  | .ret _ => { statement with finishes := false }
  | .transfer d => { statement with finishes := false, breaksHere := d == .leave }
  | .loop _ body next =>
    (⟨body.breaksHere,false,fun r => check r *> body.check r⟩ : Reach).thenBlock next
  | .branch _ yes no next =>
    (⟨yes.finishes || no.finishes, yes.breaksHere || no.breaksHere,
      fun r => check r *> yes.check r *> no.check r⟩ : Reach).thenBlock next
  | .tailIf _ yes no =>
    ⟨false, yes.breaksHere || no.breaksHere,fun r => check r *> yes.check r *> no.check r⟩
  | .bind _ _ k | .call _ _ k | .elements _ _ _ _ k | .statement _ k
  | .pending _ _ k | .assign _ _ k | .valueIf _ _ _ _ k => statement.thenBlock k

def typing (p : Input) : Build Input := do
  (p.body.fold reachNode "body").check true
  let env := p.header.params.map fun (x,_,t) => (x,t)
  for (x,d) in p.world.records do
    Build.test (atType x "types.class.copy") (!d.copy || (!d.drop && d.fields.all (p.world.copyTy ·.2)))
  for q in p.header.needs do
    let word := fun x => decide (env.lookup x = some Ty.word)
    Build.test (atType "needs" "types.primitive") (match q with
      | .bound x _ => word x
      | .apart x y | .lt x y => word x && word y)
  p.body.fold (typeNode p.world p.header.result) "body" env
  return p

end Reference.Shared
