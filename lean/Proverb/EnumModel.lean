import Proverb.ModelTerms

/-! A finite tagged payload model using only the admitted Boolean and dependent
product primitives. No recursive payload or new kernel constant is assumed. -/
namespace Proverb.EnumModel
abbrev Term := ProofKernel.Term
private def c (name : String) : Term := .constant name []
private def apps (f : Term) (arguments : List Term) : Term := arguments.foldl .app f
private def unit : Term := .constant "PUnit" [1]
private def unitValue : Term := .constant "PUnit.unit" [1]

/-- The empty payload alternative has no inhabitants, but lives in Type. -/
def empty : Term := apps (.constant "PSigma" [0,1]) [c "False",.lam (c "False") unit]

def family (first rest : Term) : Term := .lam (c "Bool")
  (apps (.constant "Bool.rec" [2]) [
    .lam (c "Bool") (.sort 1),RuntimeModel.shift 1 first,RuntimeModel.shift 1 rest,.bound 0])

def choice (first rest : Term) : Term :=
  apps (.constant "PSigma" [1,1]) [c "Bool",family first rest]

def payloadType : List (List Term) → Term
  | [] => empty
  | fields::rest => choice (RuntimeModel.productType fields unit) (payloadType rest)

def payloadValue : List (List Term) → Nat → List Term → Except String Term
  | [],_,_ => throw "enum model: unknown variant"
  | fields::rest,0,values => do
    let first := RuntimeModel.productType fields unit
    return apps (.constant "PSigma.mk" [1,1]) [c "Bool",family first (payloadType rest),
      c "Bool.false",← RuntimeModel.productValue fields unit values unitValue]
  | fields::rest,index+1,values => do
    let first := RuntimeModel.productType fields unit
    return apps (.constant "PSigma.mk" [1,1]) [c "Bool",family first (payloadType rest),
      c "Bool.true",← payloadValue rest index values]

/-- The arm applied to the payload `p`'s components, `p` of the product of
`fields`. -/
def applyFields (fields : List Term) (arm p : Term) : Except String Term := do
  let mut out := arm
  for i in List.range fields.length do
    out := .app out (← RuntimeModel.project fields unit p i)
  return out

/-- Case analysis of the enum payload `v` into `M`, a function of the
payloads to types of `Sort u`: each arm, in variant order, is a function of
its variant's components to `M` at the payload made of them, and the whole
is of type `M v`. The tag is eliminated with `Bool.rec` at the motive
`b ↦ (p : family b) → M ⟨b, p⟩` and applied to the payload, so the kernel
reduces it on a value built by `payloadValue`; an arm's type agrees with
its case's by the eta rules of pairs and of the unit. -/
def cases : List (List Term) → Term → Nat → List Term → Term → Except String Term
  | [], M, u, [], v =>
    pure (apps (.constant "False.elim" [u]) [.app M v, apps (.constant "PSigma.fst" [0,1]) [c "False",.lam (c "False") unit,v]])
  | fields::rest, M, u, arm::arms, v => do
    let first := RuntimeModel.productType fields unit
    let fam := family first (payloadType rest)
    let fst := apps (.constant "PSigma.fst" [1,1]) [c "Bool",fam,v]
    let snd := apps (.constant "PSigma.snd" [1,1]) [c "Bool",fam,v]
    let mk (b p : Term) (k : Nat) :=
      apps (.constant "PSigma.mk" [1,1]) [c "Bool",RuntimeModel.shift k fam,b,p]
    let motive := .lam (c "Bool") (.pi (.app (RuntimeModel.shift 1 fam) (.bound 0))
      (.app (RuntimeModel.shift 2 M) (mk (.bound 1) (.bound 0) 2)))
    -- Under each arm's binder the payload types, which may name outer
    -- binders, are shifted with everything else.
    let under := List.map (RuntimeModel.shift 1)
    let onFirst := .lam first (← applyFields (under fields) (RuntimeModel.shift 1 arm) (.bound 0))
    -- the rest at `fun w => M ⟨true, w⟩`
    let restM := .lam (payloadType rest)
      (.app (RuntimeModel.shift 1 M) (mk (c "Bool.true") (.bound 0) 1))
    let onRest := .lam (payloadType rest)
      (← cases (rest.map under) (RuntimeModel.shift 1 restM) u (arms.map (RuntimeModel.shift 1)) (.bound 0))
    return apps (.constant "Bool.rec" [u]) [motive,onFirst,onRest,fst,snd]
  | _, _, _, _, _ => throw "enum cases: the arms and the variants differ in number"
termination_by vs => vs.length
decreasing_by simp [List.length_map]

/-- The head of an application and its arguments. -/
def spine (t : Term) : Term × List Term :=
  let rec go : Term → List Term → Term × List Term
    | .app f a, acc => go f (a :: acc)
    | h, acc => (h, acc)
  go t []

/-- The body of a binder with its variable replaced by `value`, a term
outside the binder. -/
def instantiate (value : Term) : Term → Term :=
  let rec go (depth : Nat) : Term → Term
    | .bound i => if i == depth then RuntimeModel.shift depth value
        else if i > depth then .bound (i - 1) else .bound i
    | .app f a => .app (go depth f) (go depth a)
    | .lam d b => .lam (go depth d) (go (depth + 1) b)
    | .pi d b => .pi (go depth d) (go (depth + 1) b)
    | .letE d v b => .letE (go depth d) (go depth v) (go (depth + 1) b)
    | t => t
  go 0

/-- The field types of a constructor type after its parameters. A field's
type mentions no earlier field, so taking off a field's binder only lowers
the indices of the outer variables. -/
partial def fieldsOf : Term → List Term
  | .pi d b => d :: fieldsOf (instantiate unitValue b)
  | _ => []

private def levelAt (us : List ProofKernel.Univ) : ProofKernel.Univ → ProofKernel.Univ
  | .param i => us[i]?.getD (.param i)
  | .num n => .num n
  | .succ u => .succ (levelAt us u)
  | .max u v => .max (levelAt us u) (levelAt us v)

private def atLevels (us : List ProofKernel.Univ) : Term → Term
  | .sort u => .sort (levelAt us u)
  | .constant n vs => .constant n (vs.map (levelAt us))
  | .app f a => .app (atLevels us f) (atLevels us a)
  | .pi t b => .pi (atLevels us t) (atLevels us b)
  | .lam t b => .lam (atLevels us t) (atLevels us b)
  | .letE t v b => .letE (atLevels us t) (atLevels us v) (atLevels us b)
  | t => t

/-- The constructors of the inductive type that `r` names, each with its
field types at `r`'s arguments, and those arguments. -/
def ctorsAt (inds : List ProofKernel.Inductive) (r : Term) :
    Except String (List (String × List Term) × List Term) := do
  let (.constant name us, args) := spine r | throw "a model whose type is not an inductive type"
  let some ind := inds.find? (·.name == name)
    | throw s!"a model at {name}, which is not an inductive type"
  unless args.length == ind.params do throw s!"a model at {name} with the wrong number of arguments"
  let ctors ← ind.ctors.mapM fun k => do
    let mut ty := atLevels us k.type
    for a in args do
      let .pi _ body := ty | throw s!"the constructor {k.name} has too few parameters"
      ty := instantiate a body
    pure (k.name, fieldsOf ty)
  return (ctors, args)

/-- `t` under one binder less, when it does not mention that binder. -/
private def dropBinder (t : Term) : Option Term :=
  let rec go (depth : Nat) : Term → Option Term
    | .bound i => if i < depth then some (.bound i) else if i == depth then none else some (.bound (i - 1))
    | .app f a => return .app (← go depth f) (← go depth a)
    | .lam d b => return .lam (← go depth d) (← go (depth + 1) b)
    | .pi d b => return .pi (← go depth d) (← go (depth + 1) b)
    | .letE d v b => return .letE (← go depth d) (← go depth v) (← go (depth + 1) b)
    | t => some t
  go 0 t

/-- A marker type (`RuntimeModel.marker`): functions ending in `PUnit`. -/
private def isMarker : Term → Bool
  | .pi _ b => isMarker b
  | .constant "PUnit" [1] => true
  | _ => false

/-- The one value of a marker type. -/
def markerValue : Term → Except String Term
  | .pi d b => return .lam d (← markerValue b)
  | .constant "PUnit" [1] => pure (.constant "PUnit.unit" [1])
  | _ => throw "a marker that is not a marker type"

/-- The components of `r` where it is the type of a tuple's models, pairs
ending in the tuple's marker (`RuntimeModel.telescopeType`), each with its
level, when no component's type depends on those before it; and the marker. -/
partial def tupleParts (r : Term) : Option (List (Term × ProofKernel.Univ) × Term) :=
  let rec go (acc : List (Term × ProofKernel.Univ)) (t : Term) : Option (List (Term × ProofKernel.Univ) × Term) :=
    match spine t with
    | (.constant "PSigma" [u, _], [a, .lam _ b]) => do
      go (acc ++ [(a, u)]) (← dropBinder b)
    | _ => if !acc.isEmpty && isMarker t then some (acc, t) else none
  go [] r

end Proverb.EnumModel
