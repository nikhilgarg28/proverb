import Proverb.CoreSpec.Instances

/-!
# No constant is defined by itself (`core.check.const.order`)

A length may be a constant at its arguments, `[u8; C::BLOCK]`, and a constant
may ask for a size. So a constant, a static or a type could need itself. This
check follows what a program names, at the arguments that it gives, as
`Instances` does for `gen.recursion`, and refuses a circle.

What a constant needs is read from the function that computes it, and not
from its definition in the logic, where types are gone. The function promises
that its result is what the definition says (`Program.constantsOk`). So where
no circle is found, running it ends, and the constant has a value that
satisfies its definition.

A proof that names a type or a constant that needs itself is refused where
it is checked: the logic has no term for such a type (`constUnfolded`).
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
  | .type _ T => s!"type {constKey.bareKey T}"
  | .const _ k => s!"const {constKey k}"
  | .fn i => s!"fn {i.key}"
  | .run i => s!"run {i.key}"
  | .static d => s!"static {d.name}"

def Node.shown : Node → String
  | .type _ T => s!"the type {Instances.key T}"
  | .const _ (.mk g ts _) => if ts.isEmpty then g else s!"{g}<{Instances.key.keys ts}>"
  | .fn i | .run i => i.fn
  | .static d => d.name

/-- What a node leads to: all that it names, and of that what it needs. -/
structure Out where
  names : List Node := []
  needs : List Node := []

/-- The constants and the types that a type is written with. Of a type, its
own parts only: each is a node, which leads to the parts of its own. -/
partial def written (scope : List TyParam) (T : Ty) : List Node × List Node :=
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
  | .any bs _ body => (bs.flatMap fun b => b.1.flatMap fun (_, args, eqs) => (args ++ eqs.map (·.2)).map ty, [ty body])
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
  let (names, needs) := written scope T
  let fields : List Ty := match T with
    | .named n ts _ es => match P.structs.find? (·.name == n), P.enums.find? (·.name == n) with
      | some d, _ => (d.fields.map (·.2) ++ (d.align.map CTy.const).toList).map (P.partTyAt d.typeParams ts es)
      | none, some d => (d.variants.flatMap (·.2) ++ d.tag.toList).map (P.partTyAt d.typeParams ts es)
      | none, none => []
    | _ => []
  { names, needs := needs ++ fields.map fun F => .type scope (normTy P F) }

/-- The associated types that evidence leads to, also through what each of
them and the supertraits have to meet: a trait value hides the type, and
code that opens it may ask for the size of any of these. -/
partial def hiddenTypes (scope : List TyParam) (seen : List String) : Ev → List Node × List String
  | .bound .. => ([], seen)
  | .impl m types _ reqs => Id.run do
    let some i := P.implNamed m | return ([], seen)
    let at' := s!"{m}<{types.map constKey.bareKey}>"
    if seen.contains at' then return ([], seen)
    let E := Env.of i.typeParams types reqs scope
    let mut seen := at' :: seen
    let mut out := i.assocTys.map fun (_, T) => Node.type scope (E.ty P T)
    for e in reqs ++ (i.supers ++ i.assocEvidence.flatMap (·.2)).map (E.ev P) do
      let (more, seen') := hiddenTypes scope seen e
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

/-- What a function at its types leads to. It needs its signature, and one
that runs to compute a constant needs all that it names. -/
def ofFn (i : Instance) : Out := Id.run do
  let some sig := P.fnSig i.fn | return {}
  let E := Env.of sig.typeParams i.types i.evidence i.scope
  let ty (E : Env) (T : Ty) : Node := .type E.scope (E.ty P T)
  let signature := (sigTys sig).map (ty E)
  let some body := P.bodyOf i.fn | return { needs := signature }
  let E := E.leave P (body.openedScope (logic P)) (hidden i.fn)
  let asked := Instances.needs body
  let hidden := (asked.flatMap (hides P E)).foldl (init := (([], []) : List Node × List String)) fun (out, seen) e =>
    let (more, seen) := hiddenTypes P E.scope seen e
    (out ++ more, seen)
  let calls := (i.needs P).instances.map Node.fn
  return { needs := signature, names := (stmtTys body).map (ty E) ++ calls ++ hidden.1 }

/-- What a constant needs: all that the function that computes it names. The
type of a constant is the function's result. -/
def ofConst (scope : List TyParam) : ConstAt KTm KTy → Out
  | .mk g types evidence => match P.constants.find? (·.name == g) with
    | none => {}
    | some d => { needs := [.run { fn := d.fn, types, evidence, scope }] }

def Node.out : Node → Out
  | .type scope T => ofType P scope T
  | .const scope k => ofConst P scope k
  | .fn i => ofFn P i
  | .run i =>
    let o := ofFn P i
    { needs := o.needs ++ o.names.map fun | .fn i => .run i | n => n }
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
    ++ (Instances.roots P).map .fn
    ++ P.statics.map .static

/-- Whether some constant may be a const argument: only then can a size
depend on one that only an implementation knows. -/
def applies : Bool := !P.constants.isEmpty

/-- Nothing that a program names needs itself: the names are followed first,
then a circle is looked for among the needs. -/
def checkAt (limit : Nat := nestingLimit) (many : Nat := instanceLimit) : Chk Unit := do
  unless applies P do return
  let bad (n : Node) (detail : String) : Chk Unit := throw { decl := n.shown, rule := "core.check.const.order", detail }
  -- without the table, a constant is named also where its value is known
  let P := { P with constValues := [] }
  let mut found : Std.HashMap String (Node × List String) := {}
  let mut order : List String := []
  let mut todo := roots P
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if found.contains n.key then continue
    let deep : Bool := match n with
      | .type _ T => nesting T > limit
      | .const _ (.mk _ ts _) => ts.any (nesting · > limit)
      | .fn i | .run i => i.types.any (nesting · > limit)
      | .static _ => false
    if deep then bad n s!"{n.shown} nests more than {limit} deep"
    if found.size ≥ many then bad n s!"the program names more than {many} types, constants and functions"
    let o := n.out P
    found := found.insert n.key (n, o.needs.map (·.key))
    order := n.key :: order
    todo := o.names ++ o.needs ++ todo
  -- depth first; `open'` are those on the way here, the nearest first
  let mut done : Std.HashSet String := {}
  for root in order.reverse do
    let mut stack : List (String × List String) := [(root, [])]
    let mut onWay : Std.HashSet String := {}
    while !stack.isEmpty do
      let (k, _) :: rest := stack | break
      if done.contains k && !onWay.contains k then
        stack := rest
        continue
      let some (_, needs) := found[k]? | stack := rest; continue
      onWay := onWay.insert k
      if let some again := needs.find? onWay.contains then
        let way := k :: (rest.map (·.1)).filter onWay.contains
        let circle := (way.takeWhile (· != again) ++ [again]).reverse.filterMap (found[·]?.map (·.1))
        let some n := circle.head? | throw { decl := "", rule := "core.check.const.order", detail := "a circle" }
        bad n s!"{n.shown} needs itself: {" needs ".intercalate ((circle ++ [n]).map Node.shown)}"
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
