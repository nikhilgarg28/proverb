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

/-- Case analysis of the enum payload `v` into the type `R` (of `Type`):
each arm, in variant order, is a function of its variant's components to
`R`. The tag is eliminated with `Bool.rec` at the motive `b ↦ family b → R`
and applied to the payload, so the kernel reduces it on a value built by
`payloadValue`. -/
def cases : List (List Term) → Term → List Term → Term → Except String Term
  | [], R, [], v =>
    pure (apps (.constant "False.elim" [1]) [R, apps (.constant "PSigma.fst" [0,1]) [c "False",.lam (c "False") unit,v]])
  | fields::rest, R, arm::arms, v => do
    let first := RuntimeModel.productType fields unit
    let fam := family first (payloadType rest)
    let fst := apps (.constant "PSigma.fst" [1,1]) [c "Bool",fam,v]
    let snd := apps (.constant "PSigma.snd" [1,1]) [c "Bool",fam,v]
    let motive := .lam (c "Bool") (.pi (.app (RuntimeModel.shift 1 fam) (.bound 0)) (RuntimeModel.shift 2 R))
    -- Under each arm's binder the payload types, which may name outer
    -- binders, are shifted with everything else.
    let under := List.map (RuntimeModel.shift 1)
    let onFirst := .lam first (← applyFields (under fields) (RuntimeModel.shift 1 arm) (.bound 0))
    let onRest := .lam (payloadType rest)
      (← cases (rest.map under) (RuntimeModel.shift 1 R) (arms.map (RuntimeModel.shift 1)) (.bound 0))
    return apps (.constant "Bool.rec" [1]) [motive,onFirst,onRest,fst,snd]
  | _, _, _, _ => throw "enum cases: the arms and the variants differ in number"
termination_by vs => vs.length
decreasing_by simp [List.length_map]

/-- A snapshot shape with its kernel types: each node's type, and a
record's fields and marker or an enum's variants. -/
inductive Lowered where
  /-- A scalar, with the model function of its type when that is a type
  variable (`a::model_of`). -/
  | scalar (ty : Term) (modelOf : Option Term := none)
  | sequence (ty : Term) (elem : Lowered) (range : Term)
  | record (ty : Term) (fields : List Lowered) (tail : Term)
  | enum (ty : Term) (variants : List (List Lowered))
  deriving Inhabited

def Lowered.ty : Lowered → Term
  | .scalar t _ | .sequence t .. | .record t _ _ | .enum t _ => t

/-- The same shape under `n` more binders. -/
partial def Lowered.shift (n : Nat) : Lowered → Lowered
  | .scalar t f => .scalar (RuntimeModel.shift n t) (f.map (RuntimeModel.shift n))
  | .sequence t e range => .sequence (RuntimeModel.shift n t) (e.shift n) (RuntimeModel.shift n range)
  | .record t fs tail => .record (RuntimeModel.shift n t) (fs.map (·.shift n)) (RuntimeModel.shift n tail)
  | .enum t vs => .enum (RuntimeModel.shift n t) (vs.map (·.map (·.shift n)))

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

/-- The constructors of the inductive type that `r` names, each with its
field types at `r`'s arguments, and those arguments. -/
def ctorsAt (inds : List ProofKernel.Inductive) (r : Term) :
    Except String (List (String × List Term) × List Term) := do
  let (.constant name _, args) := spine r | throw "a model whose type is not an inductive type"
  let some ind := inds.find? (·.name == name)
    | throw s!"a model at {name}, which is not an inductive type"
  unless args.length == ind.params do throw s!"a model at {name} with the wrong number of arguments"
  let ctors ← ind.ctors.mapM fun k => do
    let mut ty := k.type
    for a in args do
      let .pi _ body := ty | throw s!"the constructor {k.name} has too few parameters"
      ty := instantiate a body
    pure (k.name, fieldsOf ty)
  return (ctors, args)

/-- The model of `v`, a snapshot of shape `x`, at the type `r`
(`KTm.model`): an integer snapshot's value, any other scalar itself, and
a struct or enum value the constructor of `r` for its variant applied to
`r`'s arguments and the fields' models. -/
partial def modelTerm (inds : List ProofKernel.Inductive) : Lowered → Term → Term → Except String Term
  -- a value of a type variable `a` at `a`'s model type is `a::model_of`
  -- of it
  | .scalar ty (some f), v, r =>
    if r != ty then pure (.app f v) else pure v
  | .scalar ty none, v, r => match spine ty with
    | (.constant "PSigma" [1, 0], [a, b]) =>
      pure (if a == r then apps (.constant "PSigma.fst" [1, 0]) [a, b, v] else v)
    | _ => pure v
  -- A sequence field carries a bounded list of snapshots. Project the
  -- list and model each element, just as for an outer array. The step
  -- binds the head, tail and result of the recursive call.
  | .sequence _ elem range, v, r => do
    let (.constant "List" [], [m]) := spine r | return v
    let xsTy : Term := .app (c "List") elem.ty
    let xs := apps (.constant "PSigma.fst" [1, 0]) [xsTy, range, v]
    if elem.ty == m then return xs
    let head ← modelTerm inds (elem.shift 3) (.bound 2) (RuntimeModel.shift 3 m)
    let cons := apps (c "List.Cons") [RuntimeModel.shift 3 m, head, .bound 0]
    let step : Term := .lam elem.ty (.lam (RuntimeModel.shift 1 xsTy) (.lam (RuntimeModel.shift 2 r) cons))
    return apps (.constant "List.rec" [1])
      [elem.ty, .lam xsTy (RuntimeModel.shift 1 r), .app (c "List.Nil") m, step, xs]
  | .record _ fields tail, v, r => do
    let (ctors, args) ← ctorsAt inds r
    let [(ctor, rs)] := ctors | throw "the model of a struct at a type with other than one constructor"
    unless rs.length == fields.length do throw s!"the model {ctor} has a different number of fields"
    let types := fields.map (·.ty)
    let mut parts := args
    for ((f, r), i) in (fields.zip rs).zipIdx do
      parts := parts ++ [← modelTerm inds f (← RuntimeModel.project types tail v i) r]
    return apps (.constant ctor []) parts
  | .enum _ variants, v, r => do
    let (ctors, args) ← ctorsAt inds r
    unless ctors.length == variants.length do
      throw "the model of an enum at a type with other constructors"
    let mut arms := []
    for ((ctor, rs), fields) in ctors.zip variants do
      unless rs.length == fields.length do throw s!"the model {ctor} has a different number of fields"
      -- `fun c0 .. cn => ctor args (model c0) .. (model cn)`
      let n := fields.length
      let mut parts := args.map (RuntimeModel.shift n)
      for ((f, r), j) in (fields.zip rs).zipIdx do
        parts := parts ++ [← modelTerm inds (f.shift n) (.bound (n - 1 - j)) (RuntimeModel.shift n r)]
      let mut arm := apps (.constant ctor []) parts
      for (f, j) in fields.zipIdx.reverse do
        arm := .lam (RuntimeModel.shift j f.ty) arm
      arms := arms ++ [arm]
    cases (variants.map (·.map (·.ty))) r arms v

end Proverb.EnumModel
