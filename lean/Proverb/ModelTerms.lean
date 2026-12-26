import Proverb.Syntax

/-! Ordinary checked term constructors shared by structural runtime models. -/
namespace Proverb.RuntimeModel
abbrev Term := ProofKernel.Term
private def c (name : String) : Term := .constant name []
private def unit : Term := .constant "PUnit" [1]
private def unitValue : Term := .constant "PUnit.unit" [1]
private def apps (f : Term) (xs : List Term) : Term := xs.foldl ProofKernel.Term.app f

def shift (n : Nat) (term : Term) : Term :=
  let rec go (depth : Nat) : Term → Term
    | .bound i => .bound (if i < depth then i else i+n)
    | .app f a => .app (go depth f) (go depth a)
    | .lam d b => .lam (go depth d) (go (depth+1) b)
    | .pi d b => .pi (go depth d) (go (depth+1) b)
    | .letE d v b => .letE (go depth d) (go depth v) (go (depth+1) b)
    | t => t
  go 0 term

/-- An injective encoding of declaration names, not a hash or a claim of fresh
runtime values. The leading one distinguishes prefixes containing zero bytes. -/
private def identity (name : String) : Term :=
  .nat (toString (name.toUTF8.data.foldl (fun n byte => n*256+byte.toNat) 1))

private def markerDomains (origin : ModelOrigin) : List Term :=
  let id := identity origin.name
  let tag := apps (.constant "Eq" [1]) [c "Nat",id,id]
  ((tag :: origin.arguments).zipIdx).map fun (t,i) => shift i t

def marker (origin : ModelOrigin) : Term × Term :=
  let domains := markerDomains origin
  (domains.foldr ProofKernel.Term.pi unit,domains.foldr ProofKernel.Term.lam unitValue)

def productType : List Term → Term → Term
  | [],tail => tail
  | first::rest,tail => apps (.constant "PSigma" [1,1])
      [first,.lam first (shift 1 (productType rest tail))]

def productValue : List Term → Term → List Term → Term → Except String Term
  | [],_,[],tail => pure tail
  | first::rest,tailType,value::values,tail => do
    let family := .lam first (shift 1 (productType rest tailType))
    return apps (.constant "PSigma.mk" [1,1]) [first,family,value,← productValue rest tailType values tail]
  | _,_,_,_ => throw "runtime model: wrong constructor field arity"

def project (types : List Term) (tail : Term) (value : Term) (index : Nat) : Except String Term := do
  let first::rest := types | throw "runtime model: unknown field"
  let family := .lam first (shift 1 (productType rest tail))
  if index == 0 then return apps (.constant "PSigma.fst" [1,1]) [first,family,value]
  project rest tail (apps (.constant "PSigma.snd" [1,1]) [first,family,value]) (index-1)

/-- Skip a prefix without rebuilding any of the untouched suffix fields. -/
def suffix (types : List Term) (tail value : Term) (count : Nat) : Except String Term := do
  if count == 0 then return value
  let first::rest := types | throw "runtime model: unknown field suffix"
  let family := .lam first (shift 1 (productType rest tail))
  suffix rest tail (apps (.constant "PSigma.snd" [1,1]) [first,family,value]) (count-1)

/-- `term` with each variable free at binder depth `d`, `i ≥ d`, replaced
by `f (i - d) d`. -/
def mapBound (d : Nat) (f : Nat → Nat → Term) (term : Term) : Term :=
  let rec go (depth : Nat) : Term → Term
    | .bound i => if i ≥ depth then f (i - depth) depth else .bound i
    | .app g a => .app (go depth g) (go depth a)
    | .lam a b => .lam (go depth a) (go (depth + 1) b)
    | .pi a b => .pi (go depth a) (go (depth + 1) b)
    | .letE a v b => .letE (go depth a) (go depth v) (go (depth + 1) b)
    | t => t
  go d term

/-- `term` with the variable `j` binders out replaced by `value`, written
outside the term, and the variables beyond it moved one binder in. -/
def instantiateAt (j : Nat) (value : Term) (term : Term) : Term :=
  let rec go (depth : Nat) : Term → Term
    | .bound i =>
      if i < depth + j then .bound i
      else if i == depth + j then shift (depth + j) value
      else .bound (i - 1)
    | .app f a => .app (go depth f) (go depth a)
    | .lam d b => .lam (go depth d) (go (depth + 1) b)
    | .pi d b => .pi (go depth d) (go (depth + 1) b)
    | .letE d v b => .letE (go depth d) (go depth v) (go (depth + 1) b)
    | t => t
  go 0 term

/-! A record's snapshot type is a dependent product: each field's type is
written under the binders of the fields before it, and is in `Sort u`, `u`
being 0 for a proof field and 1 otherwise. A product whose types mention no
earlier field and are all in `Type` is the one `productType` builds. -/

/-- The fields after the first, with the first's binder replaced by
`value`: the `j`th of them is under `j + 1` binders. -/
def telescopeRest (rest : List (Term × ProofKernel.Univ)) (value : Term) : List (Term × ProofKernel.Univ) :=
  rest.mapIdx fun j (t, u) => (instantiateAt j value t, u)

def productLevel (fields : List (Term × ProofKernel.Univ)) : ProofKernel.Univ :=
  fields.foldl (fun v (_,u) =>
    match v, u with
    | .num a, .num b => .num (max a b)
    | _, _ => .max v u) 1

def telescopeType : List (Term × ProofKernel.Univ) → Term → Term
  | [], tail => tail
  | (first, u) :: rest, tail => apps (.constant "PSigma" [u, productLevel rest])
      [first, .lam first (telescopeType rest (shift 1 tail))]

def telescopeValue : List (Term × ProofKernel.Univ) → Term → List Term → Term → Except String Term
  | [], _, [], tail => pure tail
  | (first, u) :: rest, tailType, value :: values, tail => do
    let family := .lam first (telescopeType rest (shift 1 tailType))
    let more ← telescopeValue (telescopeRest rest value) tailType values tail
    return apps (.constant "PSigma.mk" [u, productLevel rest]) [first, family, value, more]
  | _, _, _, _ => throw "runtime model: wrong constructor field arity"

def telescopeProject : List (Term × ProofKernel.Univ) → Term → Term → Nat → Except String Term
  | [], _, _, _ => throw "runtime model: unknown field"
  | (first, u) :: rest, tail, value, index =>
    let family := .lam first (telescopeType rest (shift 1 tail))
    let fst := apps (.constant "PSigma.fst" [u, productLevel rest]) [first, family, value]
    match index with
    | 0 => pure fst
    | i + 1 =>
      let snd := apps (.constant "PSigma.snd" [u, productLevel rest]) [first, family, value]
      telescopeProject (telescopeRest rest fst) tail snd i

/-- Images are oldest source binder first and are all scoped over the complete
target telescope. Binder-local variables remain local; image terms shift when
entering a lambda, Pi, or let. A missing free variable is an error. -/
def substitute (images : List Term) (term : Term) : Except String Term :=
  let rec go (depth : Nat) : Term → Except String Term
    | .bound i => do
      if i < depth then return .bound i
      let free := i - depth
      unless free < images.length do throw "proof telescope: missing substitution for a free variable"
      return shift depth images[images.length - 1 - free]!
    | .app f x => return .app (← go depth f) (← go depth x)
    | .lam d b => return .lam (← go depth d) (← go (depth + 1) b)
    | .pi d b => return .pi (← go depth d) (← go (depth + 1) b)
    | .letE d v b => return .letE (← go depth d) (← go depth v) (← go (depth + 1) b)
    | t => pure t
  go 0 term


end Proverb.RuntimeModel
