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
