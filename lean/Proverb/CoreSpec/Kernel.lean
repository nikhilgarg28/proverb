import Proverb.CoreSpec.Exec
import Proverb.RuntimeModel
import Proverb.EnumModel

/-!
# Chapter 13 core over the proof kernel

`CoreSpec.Rules` takes the logic as a parameter. This file gives the logic
the compiler uses: `L |- t : A` is the check of `Proverb.ProofKernel`, which
is Lean's own kernel over a fixed vocabulary (`core.sound.kernel`).

Terms here are kernel terms with two additions. A logical variable is
written by name, and the context `L` binds it when a term is checked. A
part of a struct value is written `t.f`, a struct value by its fields, and
`t{f := v}` for a value with one field replaced (chapter 5); the snapshot
type of a struct is a product with a nominal marker, as `RuntimeModel`
builds it, and these three forms are lowered to its projections and
constructor where a term is checked.

What is represented: `bool`, the integer types, the empty tuple, structs,
logical fields in `Type`, proofs over earlier data fields, and type parameters with their
bounds (below). The snapshot of a permission record is its logical values, and of
any other permission the unit. Every other type has the
logical type `KTy.none`, which nothing has, so a program that needs a
proof about such a value is rejected, not accepted unchecked.

A type parameter `a` in scope is the logical variable `a : Type`, the
snapshot type of its values, and each bound `a: I` is the logical variable
`a::I : I a`, where the trait `I` is the family of the types of its logical
members and laws (a dictionary). A type argument replaces `a` by its
snapshot type and `a::I` by the term its implementation of `I` gives, or
by its own dictionary variable when it is a type parameter in scope
(`core.check.trait`: an abstract receiver uses its declared bound, a
concrete one its implementation). Runtime members of traits are not here.

`lower` and `shapeOf` are `partial`, as the kernel adapter's own
translation is. Nothing is proved about them.
-/
namespace Proverb.CoreSpec.Kernel
open Proverb.CoreSpec

abbrev KTerm := ProofKernel.Term

mutual
/-- A term of the logic: a kernel term, a variable of `L`, or a struct
form. -/
inductive KTm where
  | var (x : String)
  | bound (i : Nat)
  | sort (u : Nat)
  | const (name : String) (levels : List Nat)
  | app (f a : KTm)
  | lam (domain body : KTm)
  | pi (domain body : KTm)
  | letE (ty value body : KTm)
  | nat (n : Nat)
  /-- `t.f` -/
  | field (t : KTm) (f : String)
  /-- `t{f := v}` -/
  | setField (t : KTm) (f : String) (v : KTm)
  /-- A struct value, its fields in declaration order. -/
  | record (s : Shape) (values : KTms)
  /-- `@(t === V)` for a `bool`. -/
  | isBool (t : KTm) (value : Bool)
  /-- An enum value: the variant and its payload, in order. -/
  | variant (s : Shape) (v : String) (values : KTms)
  /-- A snapshot type, as a type of the kernel. -/
  | shapeTy (s : Shape)
  /-- `cases t : R`, case analysis of `t`, a value of the enum shape `s`,
  into the type `R`: each arm, in variant order, a function of its
  variant's payload to `R`. -/
  | cases (s : Shape) (t : KTm) (R : KTm) (arms : KTms)
  /-- `model t : R`, the model of `t`, a snapshot of a struct or enum
  value, as a value of `R`, an inductive type whose constructors correspond
  to the variants in order (one for a struct), each taking the models of
  the variant's fields (`EnumModel.modelTerm`). -/
  | model (t : KTm) (R : KTm)
  /-- A term of a type that is not represented. -/
  | unrepresented (what : String)
  /-- A proof left for the checker to find (`elab.hole`): elaboration
  writes the term found in its place, so a checked program has none. -/
  | hole (id : Nat)
  /-- The content of local `x` where the term stands (`logic.capture`):
  elaboration writes that content in its place, so a checked program has
  none. -/
  | now (id : Nat) (x : String)
inductive KTms where
  | nil
  | cons (t : KTm) (rest : KTms)
/-- The snapshot type of a runtime type. -/
inductive Shape where
  | scalar (type : KTm)
  /-- A proof field, closed over the preceding data fields in order. -/
  | proof (predicate : KTm)
  /-- A snapshot type varying over the preceding independent data.
  Unlike a proof, its result lives in Type. -/
  | family (predicate : KTm)
  | record (name : String) (fields : Fields)
  /-- An enum: each variant with the record shape of its payload. -/
  | enum (name : String) (variants : Fields)
inductive Fields where
  | nil
  | cons (f : String) (s : Shape) (rest : Fields)
end

deriving instance DecidableEq for KTm, KTms, Shape, Fields
deriving instance Inhabited for KTm, KTms, Shape, Fields

/-- A logical type: a kernel type, the snapshot type of a runtime type, or
a permission type. -/
inductive KTy where
  | ty (type : KTm)
  | snap (s : Shape)
  | perm (name : String) (indices : KTms)
  /-- A root permission type (`perm.root`). -/
  | root (r : RootPerm)
  /-- An opaque entry over a runtime type not yet known, whose snapshot is
  a value of the model type `model` (`core.entry.held`). -/
  | held (model : KTm)
  | none
  /-- A defined variable's type and value, `v : A := t` (`core.ctx`). -/
  | defined (type : KTy) (value : KTm)
  deriving DecidableEq, Inhabited

/-- A name in a key, its length in bytes before it, so that a key reads in
one way whatever the name holds. -/
def keyName (s : String) : String := s!"{s.utf8ByteSize}:{s}"

mutual
/-- A text that two terms share exactly when they are one term. The name of
the permission type of a logical trait value is built from such keys
(`core.any.held`), and the compiler builds the same name. -/
def KTm.key : KTm → String
  | .var x => s!"(var {keyName x})"
  | .bound i => s!"(bound {i})"
  | .sort u => s!"(sort {u})"
  | .const n ls => s!"(const {keyName n}{String.join (ls.map fun l => s!" {l}")})"
  | .app f a => s!"(app {f.key} {a.key})"
  | .lam A b => s!"(lam {A.key} {b.key})"
  | .pi A b => s!"(pi {A.key} {b.key})"
  | .letE A v b => s!"(let {A.key} {v.key} {b.key})"
  | .nat n => s!"(nat {n})"
  | .field t f => s!"(field {t.key} {keyName f})"
  | .setField t f v => s!"(set {t.key} {keyName f} {v.key})"
  | .record s vs => s!"(record {s.key}{vs.key})"
  | .isBool t b => s!"(is {t.key} {b})"
  | .variant s v vs => s!"(variant {s.key} {keyName v}{vs.key})"
  | .shapeTy s => s!"(shape {s.key})"
  | .cases s t R arms => s!"(cases {s.key} {t.key} {R.key}{arms.key})"
  | .model t R => s!"(model {t.key} {R.key})"
  | .unrepresented w => s!"(unrepresented {keyName w})"
  | .hole i => s!"(hole {i})"
  | .now i x => s!"(now {i} {keyName x})"
def KTms.key : KTms → String
  | .nil => ""
  | .cons t rest => " " ++ t.key ++ rest.key
def Shape.key : Shape → String
  | .scalar A => s!"(scalar {A.key})"
  | .proof A => s!"(proof {A.key})"
  | .family A => s!"(family {A.key})"
  | .record n fs => s!"(record {keyName n}{fs.key})"
  | .enum n fs => s!"(enum {keyName n}{fs.key})"
def Fields.key : Fields → String
  | .nil => ""
  | .cons f s rest => s!" {keyName f} {s.key}" ++ rest.key
end

def KTy.key : KTy → String
  | .ty A => s!"(ty {A.key})"
  | .snap s => s!"(snap {s.key})"
  | .perm n is => s!"(perm {keyName n}{is.key})"
  | .root .abort => "(root abort)"
  | .root .heap => "(root heap)"
  | .root .globals => "(root globals)"
  | .held m => s!"(held {m.key})"
  | .none => "(none)"
  | .defined A v => s!"(defined {A.key} {v.key})"

def KTms.toList : KTms → List KTm
  | .nil => []
  | .cons t rest => t :: rest.toList

def KTms.ofList : List KTm → KTms
  | [] => .nil
  | t :: ts => .cons t (ofList ts)

def Fields.toList : Fields → List (String × Shape)
  | .nil => []
  | .cons f s rest => (f, s) :: rest.toList

def Fields.ofList : List (String × Shape) → Fields
  | [] => .nil
  | (f, s) :: fs => .cons f s (ofList fs)

mutual
/-- Replace variables of `L` by terms. Binders are indices, so nothing is
captured. -/
def KTm.subst (σ : List (String × KTm)) : KTm → KTm
  | .var x => (σ.lookup x).getD (.var x)
  | .app f a => .app (f.subst σ) (a.subst σ)
  | .lam d b => .lam (d.subst σ) (b.subst σ)
  | .pi d b => .pi (d.subst σ) (b.subst σ)
  | .letE A v b => .letE (A.subst σ) (v.subst σ) (b.subst σ)
  | .field t f => .field (t.subst σ) f
  | .setField t f v => .setField (t.subst σ) f (v.subst σ)
  | .record s vs => .record (s.subst σ) (vs.subst σ)
  | .variant s v vs => .variant (s.subst σ) v (vs.subst σ)
  | .isBool t b => .isBool (t.subst σ) b
  | .shapeTy s => .shapeTy (s.subst σ)
  | .cases s t R arms => .cases (s.subst σ) (t.subst σ) (R.subst σ) (arms.subst σ)
  | .model t R => .model (t.subst σ) (R.subst σ)
  | t => t
def KTms.subst (σ : List (String × KTm)) : KTms → KTms
  | .nil => .nil
  | .cons t rest => .cons (t.subst σ) (rest.subst σ)
def Shape.subst (σ : List (String × KTm)) : Shape → Shape
  | .scalar A => .scalar (A.subst σ)
  | .proof A => .proof (A.subst σ)
  | .family A => .family (A.subst σ)
  | .record n fs => .record n (fs.subst σ)
  | .enum n vs => .enum n (vs.subst σ)
def Fields.subst (σ : List (String × KTm)) : Fields → Fields
  | .nil => .nil
  | .cons f s rest => .cons f (s.subst σ) (rest.subst σ)
end

mutual
/-- Some variable of the term satisfies `p`. -/
def KTm.anyVar (p : String → Bool) : KTm → Bool
  | .var x => p x
  | .app f a => f.anyVar p || a.anyVar p
  | .lam d b | .pi d b => d.anyVar p || b.anyVar p
  | .letE A v b => A.anyVar p || v.anyVar p || b.anyVar p
  | .field t _ | .isBool t _ => t.anyVar p
  | .setField t _ v => t.anyVar p || v.anyVar p
  | .record s vs | .variant s _ vs => s.anyVar p || vs.anyVar p
  | .shapeTy s => s.anyVar p
  | .cases s t R arms => s.anyVar p || t.anyVar p || R.anyVar p || arms.anyVar p
  | .model t R => t.anyVar p || R.anyVar p
  | _ => false
def KTms.anyVar (p : String → Bool) : KTms → Bool
  | .nil => false
  | .cons t rest => t.anyVar p || rest.anyVar p
def Shape.anyVar (p : String → Bool) : Shape → Bool
  | .scalar A => A.anyVar p
  | .proof A => A.anyVar p
  | .family A => A.anyVar p
  | .record _ fs | .enum _ fs => fs.anyVar p
def Fields.anyVar (p : String → Bool) : Fields → Bool
  | .nil => false
  | .cons _ s rest => s.anyVar p || rest.anyVar p
end

mutual
/-- A bound variable of the term points outside it, from `d` binders in. -/
def KTm.loose (d : Nat) : KTm → Bool
  | .bound i => i ≥ d
  | .app f a => f.loose d || a.loose d
  | .lam A b | .pi A b => A.loose d || b.loose (d + 1)
  | .letE A v b => A.loose d || v.loose d || b.loose (d + 1)
  | .field t _ | .isBool t _ => t.loose d
  | .setField t _ v => t.loose d || v.loose d
  | .record s vs | .variant s _ vs => s.loose d || vs.loose d
  | .shapeTy s => s.loose d
  | .cases s t R arms => s.loose d || t.loose d || R.loose d || arms.loose d
  | .model t R => t.loose d || R.loose d
  | _ => false
def KTms.loose (d : Nat) : KTms → Bool
  | .nil => false
  | .cons t rest => t.loose d || rest.loose d
def Shape.loose (d : Nat) : Shape → Bool
  | .scalar A => A.loose d
  | .proof A => A.loose d
  | .family A => A.loose d
  | .record _ fs | .enum _ fs => fs.loose d
def Fields.loose (d : Nat) : Fields → Bool
  | .nil => false
  | .cons _ s rest => s.loose d || rest.loose d
end

mutual
/-- The term with every bound variable that points outside it, from `c`
binders in, moved `k` binders further out: the same term read under `k`
more binders. -/
def KTm.lift (k c : Nat) : KTm → KTm
  | .bound i => .bound (if i ≥ c then i + k else i)
  | .app f a => .app (f.lift k c) (a.lift k c)
  | .lam A b => .lam (A.lift k c) (b.lift k (c + 1))
  | .pi A b => .pi (A.lift k c) (b.lift k (c + 1))
  | .letE A v b => .letE (A.lift k c) (v.lift k c) (b.lift k (c + 1))
  | .field t f => .field (t.lift k c) f
  | .setField t f v => .setField (t.lift k c) f (v.lift k c)
  | .record s vs => .record (s.lift k c) (vs.lift k c)
  | .variant s v vs => .variant (s.lift k c) v (vs.lift k c)
  | .isBool t b => .isBool (t.lift k c) b
  | .shapeTy s => .shapeTy (s.lift k c)
  | .cases s t R arms => .cases (s.lift k c) (t.lift k c) (R.lift k c) (arms.lift k c)
  | .model t R => .model (t.lift k c) (R.lift k c)
  | t => t
def KTms.lift (k c : Nat) : KTms → KTms
  | .nil => .nil
  | .cons t rest => .cons (t.lift k c) (rest.lift k c)
def Shape.lift (k c : Nat) : Shape → Shape
  | .scalar A => .scalar (A.lift k c)
  | .proof A => .proof (A.lift k c)
  | .family A => .family (A.lift k c)
  | .record n fs => .record n (fs.lift k c)
  | .enum n vs => .enum n (vs.lift k c)
def Fields.lift (k c : Nat) : Fields → Fields
  | .nil => .nil
  | .cons f s rest => .cons f (s.lift k c) (rest.lift k c)
end

mutual
/-- Bind sibling names under the local binders of a proposition, including
the index and its bound in a quantified array invariant. -/
def KTm.bindData (xs : List String) (c : Nat) : KTm → KTm
  | .var x => match xs.reverse.findIdx? (· == x) with
    | some i => .bound (c + i)
    | none => .var x
  | .bound i => .bound (if i ≥ c then i + xs.length else i)
  | .app f a => .app (f.bindData xs c) (a.bindData xs c)
  | .lam A b => .lam (A.bindData xs c) (b.bindData xs (c + 1))
  | .pi A b => .pi (A.bindData xs c) (b.bindData xs (c + 1))
  | .letE A v b => .letE (A.bindData xs c) (v.bindData xs c) (b.bindData xs (c + 1))
  | .field t f => .field (t.bindData xs c) f
  | .setField t f v => .setField (t.bindData xs c) f (v.bindData xs c)
  | .record s vs => .record (s.bindData xs c) (vs.bindData xs c)
  | .variant s v vs => .variant (s.bindData xs c) v (vs.bindData xs c)
  | .isBool t b => .isBool (t.bindData xs c) b
  | .shapeTy s => .shapeTy (s.bindData xs c)
  | .cases s t R arms => .cases (s.bindData xs c) (t.bindData xs c) (R.bindData xs c) (arms.bindData xs c)
  | .model t R => .model (t.bindData xs c) (R.bindData xs c)
  | t => t
def KTms.bindData (xs : List String) (c : Nat) : KTms → KTms
  | .nil => .nil
  | .cons t rest => .cons (t.bindData xs c) (rest.bindData xs c)
def Shape.bindData (xs : List String) (c : Nat) : Shape → Shape
  | .scalar A => .scalar (A.bindData xs c)
  | .proof A => .proof (A.bindData xs c)
  | .family A => .family (A.bindData xs c)
  | .record n fs => .record n (fs.bindData xs c)
  | .enum n vs => .enum n (vs.bindData xs c)
def Fields.bindData (xs : List String) (c : Nat) : Fields → Fields
  | .nil => .nil
  | .cons f s rest => .cons f (s.bindData xs c) (rest.bindData xs c)
end

mutual
/-- The term with every largest part that mentions no variable satisfying
`p` (and is closed under its binders) replaced by a hole `_i`, the parts
collected in order (`core.any.kernel`'s abstraction, for terms). The
result does not change when a term is substituted for a variable that does
not satisfy `p`. -/
partial def KTm.abstr (p : String → Bool) (t : KTm) : StateM (List KTm) KTm := do
  if !t.anyVar p && !t.loose 0 then
    let hs ← get
    set (hs ++ [t])
    return .var s!"_{hs.length}"
  match t with
  | .app f a => return .app (← f.abstr p) (← a.abstr p)
  | .lam A b => return .lam (← A.abstr p) (← b.abstr p)
  | .pi A b => return .pi (← A.abstr p) (← b.abstr p)
  | .letE A v b => return .letE (← A.abstr p) (← v.abstr p) (← b.abstr p)
  | .field t f => return .field (← t.abstr p) f
  | .isBool t b => return .isBool (← t.abstr p) b
  | .setField t f v => return .setField (← t.abstr p) f (← v.abstr p)
  | .record s vs => return .record (← s.abstr p) (← vs.abstr p)
  | .variant s v vs => return .variant (← s.abstr p) v (← vs.abstr p)
  | .shapeTy s => return .shapeTy (← s.abstr p)
  | .cases s t R arms => return .cases (← s.abstr p) (← t.abstr p) (← R.abstr p) (← arms.abstr p)
  | .model t R => return .model (← t.abstr p) (← R.abstr p)
  | t => pure t
partial def KTms.abstr (p : String → Bool) : KTms → StateM (List KTm) KTms
  | .nil => pure .nil
  | .cons t rest => return .cons (← t.abstr p) (← rest.abstr p)
partial def Shape.abstr (p : String → Bool) : Shape → StateM (List KTm) Shape
  | .scalar A => return .scalar (← A.abstr p)
  | .proof A => return .proof (← A.abstr p)
  | .family A => return .family (← A.abstr p)
  | .record n fs => return .record n (← fs.abstr p)
  | .enum n fs => return .enum n (← fs.abstr p)
partial def Fields.abstr (p : String → Bool) : Fields → StateM (List KTm) Fields
  | .nil => pure .nil
  | .cons f s rest => return .cons f (← s.abstr p) (← rest.abstr p)
end

mutual
/-- Replace each `hole i` and `now i x` whose `i` has an entry in `σ`
(`elab.hole`). -/
def KTm.fill (σ : List (Nat × KTm)) : KTm → KTm
  | .hole i => (σ.lookup i).getD (.hole i)
  | .now i x => (σ.lookup i).getD (.now i x)
  | .app f a => .app (f.fill σ) (a.fill σ)
  | .lam d b => .lam (d.fill σ) (b.fill σ)
  | .pi d b => .pi (d.fill σ) (b.fill σ)
  | .letE A v b => .letE (A.fill σ) (v.fill σ) (b.fill σ)
  | .field t f => .field (t.fill σ) f
  | .setField t f v => .setField (t.fill σ) f (v.fill σ)
  | .record s vs => .record (s.fill σ) (vs.fill σ)
  | .variant s v vs => .variant (s.fill σ) v (vs.fill σ)
  | .isBool t b => .isBool (t.fill σ) b
  | .shapeTy s => .shapeTy (s.fill σ)
  | .cases s t R arms => .cases (s.fill σ) (t.fill σ) (R.fill σ) (arms.fill σ)
  | .model t R => .model (t.fill σ) (R.fill σ)
  | t => t
def KTms.fill (σ : List (Nat × KTm)) : KTms → KTms
  | .nil => .nil
  | .cons t rest => .cons (t.fill σ) (rest.fill σ)
def Shape.fill (σ : List (Nat × KTm)) : Shape → Shape
  | .scalar A => .scalar (A.fill σ)
  | .proof A => .proof (A.fill σ)
  | .family A => .family (A.fill σ)
  | .record n fs => .record n (fs.fill σ)
  | .enum n vs => .enum n (vs.fill σ)
def Fields.fill (σ : List (Nat × KTm)) : Fields → Fields
  | .nil => .nil
  | .cons f s rest => .cons f (s.fill σ) (rest.fill σ)
end

mutual
/-- The holes (`none`) and current values (`some x`) of the term, by id,
in order. -/
def KTm.holes : KTm → List (Nat × Option String)
  | .hole i => [(i, none)]
  | .now i x => [(i, some x)]
  | .app f a => f.holes ++ a.holes
  | .lam d b | .pi d b => d.holes ++ b.holes
  | .letE A v b => A.holes ++ v.holes ++ b.holes
  | .field t _ | .isBool t _ => t.holes
  | .setField t _ v => t.holes ++ v.holes
  | .record s vs | .variant s _ vs => s.holes ++ vs.holes
  | .shapeTy s => s.holes
  | .cases s t R arms => s.holes ++ t.holes ++ R.holes ++ arms.holes
  | .model t R => t.holes ++ R.holes
  | _ => []
def KTms.holes : KTms → List (Nat × Option String)
  | .nil => []
  | .cons t rest => t.holes ++ rest.holes
def Shape.holes : Shape → List (Nat × Option String)
  | .scalar A => A.holes
  | .proof A => A.holes
  | .family A => A.holes
  | .record _ fs | .enum _ fs => fs.holes
def Fields.holes : Fields → List (Nat × Option String)
  | .nil => []
  | .cons _ s rest => s.holes ++ rest.holes
end

def KTy.subst (σ : List (String × KTm)) : KTy → KTy
  | .ty A => .ty (A.subst σ)
  | .snap s => .snap (s.subst σ)
  | .perm n is => .perm n (is.subst σ)
  | .root r => .root r
  | .held m => .held (m.subst σ)
  | .none => .none
  | .defined A v => .defined (A.subst σ) (v.subst σ)

def KTy.fill (σ : List (Nat × KTm)) : KTy → KTy
  | .ty A => .ty (A.fill σ)
  | .snap s => .snap (s.fill σ)
  | .perm n is => .perm n (is.fill σ)
  | .held m => .held (m.fill σ)
  | .defined A v => .defined (A.fill σ) (v.fill σ)
  | t => t

def KTy.holes : KTy → List (Nat × Option String)
  | .ty A => A.holes
  | .snap s => s.holes
  | .perm _ is => is.holes
  | .held m => m.holes
  | .defined A v => A.holes ++ v.holes
  | _ => []

def KTy.abstr (p : String → Bool) : KTy → StateM (List KTm) KTy
  | .ty A => return .ty (← A.abstr p)
  | .snap s => return .snap (← s.abstr p)
  | .perm n is => return .perm n (← is.abstr p)
  | .held m => return .held (← m.abstr p)
  | A => pure A

def KTy.anyVar (p : String → Bool) : KTy → Bool
  | .ty A => A.anyVar p
  | .snap s => s.anyVar p
  | .perm _ is => is.anyVar p
  | .root _ => false
  | .held m => m.anyVar p
  | .none => false
  | .defined A v => A.anyVar p || v.anyVar p

/-! ## Kernel vocabulary -/

def c (name : String) (levels : List Nat := []) : KTm := .const name levels
def apps (f : KTm) (xs : List KTm) : KTm := xs.foldl .app f
def unitTy : KTm := c "PUnit" [1]
def boolTy : KTm := c "Bool"
/-- `a = b` at a type in `Type`. -/
def eq (A a b : KTm) : KTm := apps (c "Eq" [1]) [A, a, b]
def refl (A a : KTm) : KTm := apps (c "Eq.refl" [1]) [A, a]

private def kc (name : String) (levels : List Nat := []) : KTerm := .constant name levels
private def kapps (f : KTerm) (xs : List KTerm) : KTerm := xs.foldl .app f

/-- The prelude's name for the range of an integer type, `u8.fits` to
`i128.fits` (`Integers.fits`): `v <= 2^W - 1`, or the magnitude of `v`
at most `2^(W-1) - 1` when signed. -/
def fitsName (width : Nat) (signed : Bool) : String :=
  s!"{if signed then "i" else "u"}{width}.fits"

/-- The snapshot type of an integer type: its value with the proof that it
is in range. The range is the prelude's named predicate, which unfolds to
`RuntimeModel.integerSnapshot`'s, so that a proof does not restate it at
every projection. -/
private def intParts (width : Nat) (signed : Bool) : KTerm × KTerm :=
  ((RuntimeModel.integerSnapshot width signed).1, kc (fitsName width signed))

/-- A kernel term as a term of the logic. -/
def embed : KTerm → KTm
  | .sort u => .sort u
  | .bound i => .bound i
  | .constant n us => .const n us
  | .app f a => .app (embed f) (embed a)
  | .lam d b => .lam (embed d) (embed b)
  | .pi d b => .pi (embed d) (embed b)
  | .letE A v b => .letE (embed A) (embed v) (embed b)
  | .nat n => .nat n.toNat!

def intTy (width : Nat) (signed : Bool) : KTm :=
  let (domain, range) := intParts width signed
  embed (kapps (kc "PSigma" [1, 0]) [domain, range])

/-- `value <= max` for two numerals, by the recursor: `value <= value + d`
for every `d`, at `d := max - value`. The kernel checks the sum by
computation, so the proof has one size for every gap. -/
def numeralLe (value max : Nat) : KTerm :=
  let v : KTerm := .nat (toString value)
  let le (hi : KTerm) := kapps (kc "Nat.le") [v, hi]
  let add (d : KTerm) := kapps (kc "Nat.add") [v, d]
  let motive : KTerm := .lam (kc "Nat") (le (add (.bound 0)))
  let step : KTerm := .lam (kc "Nat") (.lam (le (add (.bound 0)))
    (kapps (kc "Nat.le.step") [v, add (.bound 1), .bound 0]))
  kapps (kc "Nat.rec" [0]) [motive, .app (kc "Nat.le.refl") v, step, .nat (toString (max - value))]

/-- The snapshot of an integer constant. A value out of range gives a term
the kernel rejects. -/
def intConst (value : Int) (width : Nat) (signed : Bool) : KTm :=
  let (domain, range) := intParts width signed
  let max := 2 ^ (if signed then width - 1 else width) - 1
  let (v, magnitude) : KTerm × Nat :=
    if signed then
      match value with
      | .ofNat n => (.app (kc "Int.ofNat") (.nat (toString n)), n)
      | .negSucc n => (.app (kc "Int.negSucc") (.nat (toString n)), n)
    else (.nat (toString value.toNat), value.toNat)
  embed (kapps (kc "PSigma.mk" [1, 0]) [domain, range, v, numeralLe magnitude max])

/-! ## The obligation of a proved primitive -/

/-- The model of an integer operand `x` (`ops.by.prop`): the value of its
snapshot, a `Nat` when unsigned and an `Int` when signed. -/
def intModel (width : Nat) (signed : Bool) (x : String) : KTm :=
  let (domain, range) := intParts width signed
  apps (c "PSigma.fst" [1, 0]) [embed domain, embed range, .var x]

/-- `a < b` on `Nat`, which is `a + 1 <= b`. -/
def natLt (a b : KTm) : KTm := apps (c "Nat.le") [.app (c "Nat.succ") a, b]

/-- `a <= b` on `Nat`. -/
def natLe (a b : KTm) : KTm := apps (c "Nat.le") [a, b]

/-- `!p`, which is `p -> False`. -/
def notProp (p : KTm) : KTm := .pi p (c "False")

def andProp (p q : KTm) : KTm := apps (c "And") [p, q]

/-- The `Int` numeral `n`. -/
def intLit : Int → KTm
  | .ofNat n => .app (c "Int.ofNat") (.nat n)
  | .negSucc n => .app (c "Int.negSucc") (.nat n)

/-- `-2^(W-1) <= r && r < 2^(W-1)`: `r` fits the signed type of width `w`.
The bounds are numerals (`Int.negSucc (2^(W-1) - 1)` and
`Int.ofNat 2^(W-1)`), and `Int.le` and `Int.lt` are the prelude's
(`CoreSpec.Integers`). -/
def signedFits (w : Nat) (r : KTm) : KTm :=
  andProp (apps (c "Int.le") [intLit (-(2 ^ (w - 1) : Int)), r])
    (apps (c "Int.lt") [r, intLit (2 ^ (w - 1))])

/-- A comparison's decider over its operands' models (`core.check.prim`):
`Nat.beq` and `Nat.ble` on unsigned operands, `Int.beq`, `Int.ble` and
`Int.blt` on signed ones, with `<` on `Nat` as `a + 1 <= b`, `>` and `>=`
with the operands swapped, and `!=` as `Bool.not` of `==`; and `!` on a
`bool` is `Bool.not`. The deciders agree with the propositions by the
prelude's reflection lemmas (`D.sound`, `D.refute`), so a branch on the
result knows the comparison or its negation.

A proved `+`, `*` or `<<` on unsigned operands, which owes that its exact
result `e` is below `2^W`, gives the snapshot of `e` itself: its fit,
`e <= 2^W - 1`, comes from the proof parameter `pf` through the prelude's
`Nat.ble` lemmas (`Nat.ble (e + 1) 2^W` computes to `Nat.ble e (2^W - 1)`),
with `e` bound once by a `let` that the kernel unfolds.
Other operations' results stay fresh variables.

A shift is stated with the prelude's `pow2`, as `x * pow2 n` and
`x / pow2 n`. -/
def primValue (i : Intrinsic) (ins : List (String × CTy KTm KTy)) (ret : CTy KTm KTy)
    (proofs : List String) : Option KTm :=
  let two (n : KTm) : KTm := .app (c "pow2") n
  -- The value `e` of a `W`-bit unsigned result, from `pf : e + 1 <= 2^W`,
  -- `e` bound once by a `let` (its fit mentions it twice more): `pf` has
  -- no loose bound variables.
  let fitting (w : Nat) (e : KTm) (pf : KTm) : KTm :=
    let (domain, range) := intParts w false
    let lim := 2 ^ w
    let fits := apps (c "Nat.ble.sound") [.bound 0, .nat (lim - 1),
      apps (c "Nat.ble.complete") [.app (c "Nat.succ") (.bound 0), .nat lim, pf]]
    .letE (c "Nat") e (apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, .bound 0, fits])
  let exactly (w : Nat) (e : KTm) (pf : String) : KTm := fitting w e (.var pf)
  -- `s mod 2^W`, which fits by `Nat.mod_lt` at `1 <= 2^W`, decided.
  let wrapped (w : Nat) (s : KTm) : KTm :=
    let lim : KTm := .nat (2 ^ w)
    let positive := apps (c "Nat.ble.sound")
      [.nat 1, lim, apps (c "Eq.refl" [1]) [c "Bool", c "Bool.true"]]
    fitting w (apps (c "Nat.mod") [s, lim]) (apps (c "Nat.mod_lt") [s, lim, positive])
  -- `f x y` for a bit operation `f`, below `2^W` by `lemma` as `x` and `y` are.
  let bitwise (w : Nat) (f lemma a b : String) : KTm :=
    let lim := 2 ^ w
    let below (v : String) : KTm :=
      let (domain, range) := intParts w false
      apps (c "Nat.ble.sound") [.app (c "Nat.succ") (intModel w false v), .nat lim,
        apps (c "Nat.ble.complete") [intModel w false v, .nat (lim - 1),
          apps (c "PSigma.snd" [1, 0]) [embed domain, embed range, .var v]]]
    let (x, y) := (intModel w false a, intModel w false b)
    fitting w (apps (c f) [x, y]) (apps (c lemma) [.nat w, x, y, below a, below b])
  -- `f x y`, at most `x` by `lemma x y`, so below `2^W` as `x` is.
  let under (w : Nat) (a f lemma : String) (y : KTm) : KTm :=
    let (domain, range) := intParts w false
    let x := intModel w false a
    let e := apps (c f) [x, y]
    let fits := apps (c "Nat.le_trans") [e, x, .nat (2 ^ w - 1), apps (c lemma) [x, y],
      apps (c "PSigma.snd" [1, 0]) [embed domain, embed range, .var a]]
    apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, e, fits]
  -- The snapshot of a signed `e` from `pf : -2^(W-1) <= e && e < 2^(W-1)`.
  let signedExact (w : Nat) (e : KTm) (pf : String) : KTm :=
    let (domain, range) := intParts w true
    let half : Nat := 2 ^ (w - 1)
    let lo := apps (c "Int.le") [intLit (-(half : Int)), e]
    let hi := apps (c "Int.lt") [e, intLit (half : Int)]
    apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, e,
      apps (c "Int.fits_of_bounds") [.nat half, e, apps (c "And.left") [lo, hi, .var pf],
        apps (c "And.right") [lo, hi, .var pf]]]
  -- The snapshot of `e` of type `int(w, s)` from a proof `fits` of its range.
  let snap (w : Nat) (s : Bool) (e fits : KTm) : KTm :=
    let (domain, range) := intParts w s
    apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, e, fits]
  -- The range proof `v` carries, `mag x <= 2^(W-1) - 1` signed and
  -- `x <= 2^W - 1` unsigned.
  let sndOf (w : Nat) (s : Bool) (v : String) : KTm :=
    let (domain, range) := intParts w s
    apps (c "PSigma.snd" [1, 0]) [embed domain, embed range, .var v]
  -- The largest magnitude of `int(w, s)`, the bound its range states.
  let cap (w : Nat) (s : Bool) : Nat := 2 ^ (if s then w - 1 else w) - 1
  -- `a <= b` for numerals, decided.
  let decided (a b : Nat) : KTm :=
    apps (c "Nat.ble.sound") [.nat a, .nat b, apps (c "Eq.refl" [1]) [c "Bool", c "Bool.true"]]
  -- The magnitude of an `Int`, as the signed range states it.
  let mag (x : KTm) : KTm :=
    apps (c "Int.rec" [1]) [.lam (c "Int") (c "Nat"), .lam (c "Nat") (.bound 0),
      .lam (c "Nat") (.bound 0), x]
  -- The two's-complement wrap of the `Int` `e` into the signed type of
  -- width `w`, `((e + h) % 2h + 2h) % 2h - h` with `h = 2^(W-1)`, as the
  -- `ops.int` wrapping rules state it, which fits by `Int.wrap_fits`.
  let signedWrapped (w : Nat) (e : KTm) : KTm :=
    let lim : KTm := .nat (2 ^ w)
    let half : KTm := .nat (2 ^ (w - 1))
    let z := apps (c "Int.add") [e, .app (c "Int.ofNat") half]
    let modM (t : KTm) := apps (c "Int.tmod") [t, .app (c "Int.ofNat") lim]
    let value := apps (c "Int.sub")
      [modM (apps (c "Int.add") [modM z, .app (c "Int.ofNat") lim]), .app (c "Int.ofNat") half]
    let one := apps (c "Nat.ble.sound") [.nat 1, half, apps (c "Eq.refl" [1]) [c "Bool", c "Bool.true"]]
    snap w true value (apps (c "Int.wrap_fits") [half, lim, apps (c "Eq.refl" [1]) [c "Nat", lim], one, z])
  match i, ins, ret with
  -- A conversion between integers (`ops.int.convert`) that cannot fail
  -- keeps the value: it fits the wider range as it fits its own
  -- (`Nat.le_trans` at the decided bounds). A proved narrowing keeps it too,
  -- fitting by the proof it takes. A conversion from signed to unsigned and
  -- a wrapping one that can fail stay fresh variables.
  | .convert mode, [(a, .int ws sa _)], .int wt st _ =>
    if ws == 0 || wt == 0 then none else
    let x := intModel ws sa a
    -- A wrapping conversion keeps the low `W` bits of the source's two's
    -- complement, read in the target's signedness (`ops.int.convert`): to
    -- unsigned, `u % 2^W` of the source's bits `u` at the wider of the two
    -- widths (`Int.toBits`), which fits by `Nat.mod_lt`; to signed, the
    -- source's `Int` value wrapped into the target. Where every value of
    -- the source fits the target, that is the value itself, stated as such.
    let wrapping : KTm :=
      if st then signedWrapped wt (if sa then x else .app (c "Int.ofNat") x)
      else wrapped wt (if sa then apps (c "Int.toBits") [.nat (2 ^ (max ws wt)), x] else x)
    match sa, st, mode, proofs with
    | false, false, .wrapping, _ =>
      if wt < ws then some wrapping else
      some (snap wt false x (apps (c "Nat.le_trans")
        [x, .nat (cap ws false), .nat (cap wt false), sndOf ws false a,
          decided (cap ws false) (cap wt false)]))
    | false, true, .wrapping, _ =>
      if wt <= ws then some wrapping else
      some (snap wt true (.app (c "Int.ofNat") x) (apps (c "Nat.le_trans")
        [x, .nat (cap ws false), .nat (cap wt true), sndOf ws false a,
          decided (cap ws false) (cap wt true)]))
    | true, true, .wrapping, _ =>
      if wt < ws then some wrapping else
      some (snap wt true x (apps (c "Nat.le_trans")
        [mag x, .nat (cap ws true), .nat (cap wt true), sndOf ws true a,
          decided (cap ws true) (cap wt true)]))
    | true, false, .wrapping, _ => some wrapping
    | false, false, .proved, [pf] => if wt < ws then some (exactly wt x pf) else none
    | false, true, .proved, [pf] =>
      if wt > ws then none else
      some (snap wt true (.app (c "Int.ofNat") x) (apps (c "Nat.ble.sound") [x, .nat (cap wt true),
        apps (c "Nat.ble.complete") [.app (c "Nat.succ") x, .nat (2 ^ (wt - 1)), .var pf]]))
    | true, true, .proved, [pf] => if wt < ws then some (signedExact wt x pf) else none
    | _, _, _, _ => none
  | _, _, _ =>
  match i, ins, proofs with
  -- A proved signed `/` or `%` is the prelude's `Int.tdiv` or `Int.tmod`,
  -- which keep the bound the dividend meets (`Int.tmod_fits`), except
  -- `MIN / -1`, which the right half of the proof rules out
  -- (`Int.tdiv_fits`); a proved `-x` is `Int.neg x`, which keeps it except
  -- at `MIN`, which the proof rules out (`Int.neg_fits`).
  | .arith .rem .proved, [(a, .int w true _), (b, .int w' true _)], [_] =>
    if w != w' || w == 0 then none else
    let (x, y) := (intModel w true a, intModel w true b)
    some (snap w true (apps (c "Int.tmod") [x, y])
      (apps (c "Int.tmod_fits") [.nat (cap w true), x, y, sndOf w true a]))
  | .arith .div .proved, [(a, .int w true _), (b, .int w' true _)], [pf] =>
    if w != w' || w == 0 then none else
    let (x, y) := (intModel w true a, intModel w true b)
    let nonzero := notProp (eq (c "Int") y (intLit 0))
    let notMin := notProp (andProp (eq (c "Int") x (intLit (-(2 ^ (w - 1) : Int))))
      (eq (c "Int") y (intLit (-1))))
    some (snap w true (apps (c "Int.tdiv") [x, y])
      (apps (c "Int.tdiv_fits") [.nat (cap w true), x, y, sndOf w true a,
        apps (c "And.right") [nonzero, notMin, .var pf]]))
  | .neg .proved, [(a, .int w true _)], [pf] =>
    if w == 0 then none else
    let x := intModel w true a
    some (snap w true (.app (c "Int.neg") x)
      (apps (c "Int.neg_fits") [.nat (cap w true), x, sndOf w true a, .var pf]))
  | .arith .add .proved, [(a, .int w false _), (b, .int w' false _)], [pf] =>
    if w != w' then none else
    some (exactly w (apps (c "Nat.add") [intModel w false a, intModel w false b]) pf)
  | .arith .mul .proved, [(a, .int w false _), (b, .int w' false _)], [pf] =>
    if w != w' then none else
    some (exactly w (apps (c "Nat.mul") [intModel w false a, intModel w false b]) pf)
  | .arith .shl .proved, [(a, .int w false _), (n, .int wn false _)], [pf] =>
    some <| exactly w (apps (c "Nat.mul") [intModel w false a, two (intModel wn false n)]) pf
  -- `x - y`, `x / y` and `x % y` are at most `x`, so they fit as `x` does
  -- (`Nat.sub_le`, `Nat.div_le`, `Nat.mod_le`).
  | .arith .sub .proved, [(a, .int w false _), (b, .int w' false _)], [_] =>
    if w != w' then none else some (under w a "Nat.sub" "Nat.sub_le" (intModel w false b))
  | .arith .div .proved, [(a, .int w false _), (b, .int w' false _)], [_] =>
    if w != w' then none else some (under w a "Nat.div" "Nat.div_le" (intModel w false b))
  | .arith .rem .proved, [(a, .int w false _), (b, .int w' false _)], [_] =>
    if w != w' then none else some (under w a "Nat.mod" "Nat.mod_le" (intModel w false b))
  -- A proved signed `+`, `-`, `*` or `<<` gives the exact `Int` result, which
  -- fits by the bounds the proof parameter carries (`Int.fits_of_bounds`).
  | .arith .add .proved, [(a, .int w true _), (b, .int w' true _)], [pf] =>
    if w != w' || w == 0 then none else
    some (signedExact w (apps (c "Int.add") [intModel w true a, intModel w true b]) pf)
  | .arith .sub .proved, [(a, .int w true _), (b, .int w' true _)], [pf] =>
    if w != w' || w == 0 then none else
    some (signedExact w (apps (c "Int.sub") [intModel w true a, intModel w true b]) pf)
  | .arith .mul .proved, [(a, .int w true _), (b, .int w' true _)], [pf] =>
    if w != w' || w == 0 then none else
    some (signedExact w (apps (c "Int.mul") [intModel w true a, intModel w true b]) pf)
  | .arith .shl .proved, [(a, .int w true _), (n, .int wn false _)], [pf] =>
    if w == 0 then none else
    some <| signedExact w (apps (c "Int.mul")
      [intModel w true a, .app (c "Int.ofNat") (two (intModel wn false n))]) pf
  -- On `bool`, `&`, `|` and `^` are `Bool.and`, `Bool.or` and `Bool.xor`.
  | .arith .and .wrapping, [(a, .bool), (b, .bool)], _ => some (apps (c "Bool.and") [.var a, .var b])
  | .arith .or .wrapping, [(a, .bool), (b, .bool)], _ => some (apps (c "Bool.or") [.var a, .var b])
  | .arith .xor .wrapping, [(a, .bool), (b, .bool)], _ => some (apps (c "Bool.xor") [.var a, .var b])
  -- `x & y`, `x | y` and `x ^ y` are `Nat.land`, `Nat.lor` and `Nat.xor`
  -- of the operands, below `2^W` as both operands are (`Nat.land_lt` and
  -- the rest).
  | .arith .and .wrapping, [(a, .int w false _), (b, .int w' false _)], _ =>
    if w != w' then none else some (bitwise w "Nat.land" "Nat.land_lt" a b)
  | .arith .or .wrapping, [(a, .int w false _), (b, .int w' false _)], _ =>
    if w != w' then none else some (bitwise w "Nat.lor" "Nat.lor_lt" a b)
  | .arith .xor .wrapping, [(a, .int w false _), (b, .int w' false _)], _ =>
    if w != w' then none else some (bitwise w "Nat.xor" "Nat.xor_lt" a b)
  -- `x >> n` is `x / 2^n`, which fits as `x` does (`Nat.div_le`).
  | .arith .shr .wrapping, [(a, .int w false _), (n, .int wn false _)], _ =>
    some <|
    let (domain, range) := intParts w false
    let x := intModel w false a
    let e := apps (c "Nat.div") [x, two (intModel wn false n)]
    let fits := apps (c "Nat.le_trans") [e, x, .nat (2 ^ w - 1),
      apps (c "Nat.div_le") [x, two (intModel wn false n)],
      apps (c "PSigma.snd" [1, 0]) [embed domain, embed range, .var a]]
    apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, e, fits]
  -- A wrapping operation's result is the mathematical one modulo `2^W`
  -- (`x - y` is `(x + 2^W) - y`, as `y < 2^W`); an overflowing one's is
  -- that with whether it differs from the mathematical one.
  | .arith op mode, [(a, .int w false _), (b, .int w' false _)], _ =>
    if mode == .proved then none else
    let (x, y) := (intModel w false a, intModel w' false b)
    let lim : KTm := .nat (2 ^ w)
    let past (s : KTm) := apps (c "Nat.ble") [lim, s]
    let parts : Option (KTm × KTm) := match op with
      | .add => if w != w' then none else
        let s := apps (c "Nat.add") [x, y]; some (s, past s)
      | .sub => if w != w' then none else
        some (apps (c "Nat.sub") [apps (c "Nat.add") [x, lim], y],
          apps (c "Nat.ble") [.app (c "Nat.succ") x, y])
      | .mul => if w != w' then none else
        let s := apps (c "Nat.mul") [x, y]; some (s, past s)
      | .shl => some <| let s := apps (c "Nat.mul") [x, two y]; (s, past s)
      | _ => none
    parts.map fun (s, over) =>
      let value := wrapped w s
      if mode == .wrapping then value else
      .record (.record "()" (.ofList [("0", .scalar (intTy w false)), ("1", .scalar boolTy)]))
        (.ofList [value, over])
  -- Signed, the result is the mathematical one `e` wrapped into the type,
  -- `((e + h) % 2h + 2h) % 2h - h` with `h = 2^(W-1)`, as the `ops.int`
  -- wrapping rules state it, which fits by `Int.wrap_fits`; it overflows
  -- when `e` is outside the type.
  | .arith op mode, [(a, .int w true _), (b, .int w' sb _)], _ =>
    if mode == .proved || w == 0 then none else
    -- `x & y`, `x | y` and `x ^ y` are the prelude's `Int.land`, `Int.lor`
    -- and `Int.xor` of the operands, and `x >> n` is the floor
    -- `Int.fdivNat x (pow2 n)`; each keeps the magnitude within the bound
    -- the operands meet (`Int.land_fits` and the rest).
    let (domain, range) := intParts w true
    let snd (v : String) := apps (c "PSigma.snd" [1, 0]) [embed domain, embed range, .var v]
    let x := intModel w true a
    let bits (f lemma : String) : Option KTm :=
      if w != w' || !sb || mode != .wrapping then none else
      let y := intModel w true b
      some (apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, apps (c f) [x, y],
        apps (c lemma) [.nat (w - 1), x, y, snd a, snd b]])
    match op with
    | .and => bits "Int.land" "Int.land_fits"
    | .or => bits "Int.lor" "Int.lor_fits"
    | .xor => bits "Int.xor" "Int.xor_fits"
    | .shr =>
      if sb || mode != .wrapping then none else
      some <|
        let q := two (intModel w' false b)
        apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, apps (c "Int.fdivNat") [x, q],
          apps (c "Int.fdivNat_fits") [.nat (2 ^ (w - 1) - 1), q, x, snd a]]
    | _ =>
    let lim : KTm := .nat (2 ^ w)
    let half : KTm := .nat (2 ^ (w - 1))
    let (x, y) := (intModel w true a, intModel w' sb b)
    let exact : Option KTm := match op, sb with
      | .add, true => if w != w' then none else some (apps (c "Int.add") [x, y])
      | .sub, true => if w != w' then none else some (apps (c "Int.sub") [x, y])
      | .mul, true => if w != w' then none else some (apps (c "Int.mul") [x, y])
      | .shl, false => some <| apps (c "Int.mul") [x, .app (c "Int.ofNat") (two y)]
      | _, _ => none
    exact.map fun exact =>
      let (domain, range) := intParts w true
      let z := apps (c "Int.add") [exact, .app (c "Int.ofNat") half]
      let modM (t : KTm) := apps (c "Int.tmod") [t, .app (c "Int.ofNat") lim]
      let wrapped := apps (c "Int.sub")
        [modM (apps (c "Int.add") [modM z, .app (c "Int.ofNat") lim]), .app (c "Int.ofNat") half]
      let one := apps (c "Nat.ble.sound") [.nat 1, half, apps (c "Eq.refl" [1]) [c "Bool", c "Bool.true"]]
      let value := apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, wrapped,
        apps (c "Int.wrap_fits") [half, lim, apps (c "Eq.refl" [1]) [c "Nat", lim], one, z]]
      if mode == .wrapping then value else
      let over := apps (c "Bool.or")
        [apps (c "Int.blt") [exact, intLit (-(2 ^ (w - 1) : Int))], apps (c "Int.ble") [.app (c "Int.ofNat") half, exact]]
      .record (.record "()" (.ofList [("0", .scalar (intTy w true)), ("1", .scalar boolTy)]))
        (.ofList [value, over])
  | _, _, _ =>
  match i, ins with
  -- a `char`'s snapshot is its scalar value, a `Nat` (`core.syntax.types`)
  | .cmp op, [(a, .char), (b, .char)] =>
    let (x, y) : KTm × KTm := (.var a, .var b)
    some <| match op with
      | .eq => apps (c "Nat.beq") [x, y]
      | .ne => .app (c "Bool.not") (apps (c "Nat.beq") [x, y])
      | .lt => apps (c "Nat.ble") [.app (c "Nat.succ") x, y]
      | .le => apps (c "Nat.ble") [x, y]
      | .gt => apps (c "Nat.ble") [.app (c "Nat.succ") y, x]
      | .ge => apps (c "Nat.ble") [y, x]
  | .cmp op, [(a, .int w s _), (b, .int w' s' _)] =>
    if w != w' || s != s' then none else
    let (x, y) := (intModel w s a, intModel w s b)
    let beq (x y : KTm) := apps (c (if s then "Int.beq" else "Nat.beq")) [x, y]
    let ble (x y : KTm) := apps (c (if s then "Int.ble" else "Nat.ble")) [x, y]
    let blt (x y : KTm) :=
      if s then apps (c "Int.blt") [x, y] else apps (c "Nat.ble") [.app (c "Nat.succ") x, y]
    some <| match op with
      | .eq => beq x y
      | .ne => .app (c "Bool.not") (beq x y)
      | .lt => blt x y
      | .le => ble x y
      | .gt => blt y x
      | .ge => ble y x
  -- A comparison of `bool`s, `false` below `true`, by the prelude's
  -- `Bool.not`, `Bool.xor`, `Bool.and` and `Bool.or`.
  | .cmp op, [(a, .bool), (b, .bool)] =>
    let lt (x y : KTm) := apps (c "Bool.and") [.app (c "Bool.not") x, y]
    let le (x y : KTm) := apps (c "Bool.or") [.app (c "Bool.not") x, y]
    let (x, y) := ((.var a : KTm), (.var b : KTm))
    some <| match op with
      | .eq => .app (c "Bool.not") (apps (c "Bool.xor") [x, y])
      | .ne => apps (c "Bool.xor") [x, y]
      | .lt => lt x y
      | .le => le x y
      | .gt => lt y x
      | .ge => le y x
  | .not, [(a, .bool)] => some (.app (c "Bool.not") (.var a))
  -- `!x` is `Int.lnot x` signed, which keeps the magnitude
  -- (`Int.lnot_fits`), and `x ^ (2^W - 1)` unsigned, below `2^W` as both
  -- operands are (`Nat.xor_lt`).
  | .not, [(a, .int w s _)] =>
    if w == 0 then none else
    let (domain, range) := intParts w s
    let snd := apps (c "PSigma.snd" [1, 0]) [embed domain, embed range, .var a]
    let x := intModel w s a
    if s then
      some (apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, apps (c "Int.lnot") [x],
        apps (c "Int.lnot_fits") [.nat (2 ^ (w - 1) - 1), x, snd]])
    else
      let lim := 2 ^ w
      let ones : KTm := .nat (lim - 1)
      let yes := apps (c "Eq.refl" [1]) [c "Bool", c "Bool.true"]
      let below := apps (c "Nat.ble.sound") [.app (c "Nat.succ") x, .nat lim,
        apps (c "Nat.ble.complete") [x, .nat (lim - 1), snd]]
      let e := apps (c "Nat.xor") [x, ones]
      let pf := apps (c "Nat.xor_lt") [.nat w, x, ones, below,
        apps (c "Nat.ble.sound") [.app (c "Nat.succ") ones, .nat lim, yes]]
      let fits := apps (c "Nat.ble.sound") [e, .nat (lim - 1),
        apps (c "Nat.ble.complete") [.app (c "Nat.succ") e, .nat lim, pf]]
      some (apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, e, fits])
  -- A count of the bits of `x` (`ops.int.bit-methods`) is the prelude's
  -- count on the `W`-bit unsigned value `u` of its bits (`Int.toBits` of a
  -- signed `x`), a `u32` as it is at most `W` (`Nat.countOnes_le` and the
  -- rest, or `Nat.sub_le`).
  | .bits op, [(a, .int w s _)] =>
    let u := if s then apps (c "Int.toBits") [.nat (2 ^ w), intModel w true a] else intModel w false a
    let width : KTm := .nat w
    -- the count `e` and its proof of `e <= W`
    let count : Option (KTm × KTm) := match op with
      | .countOnes => some (apps (c "Nat.countOnes") [width, u], apps (c "Nat.countOnes_le") [width, u])
      | .countZeros =>
        let n := apps (c "Nat.countOnes") [width, u]
        some (apps (c "Nat.sub") [width, n], apps (c "Nat.sub_le") [width, n])
      | .leadingZeros =>
        let n := apps (c "Nat.bitLength") [width, u]
        some (apps (c "Nat.sub") [width, n], apps (c "Nat.sub_le") [width, n])
      | .trailingZeros =>
        some (apps (c "Nat.trailingZeros") [width, u], apps (c "Nat.trailingZeros_le") [width, u])
      | _ => none
    count.map fun (e, le) =>
      let (domain, range) := intParts 32 false
      let max : Nat := 2 ^ 32 - 1
      let small := apps (c "Nat.ble.sound") [width, .nat max,
        apps (c "Eq.refl" [1]) [c "Bool", c "Bool.true"]]
      apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, e,
        apps (c "Nat.le_trans") [e, width, .nat max, le, small]]
  | _, _ => none

/-- The proposition a proved primitive owes (`core.check.prim`), over its
operands' models (`ops.by.prop`, RFC 0036), or `none` when it owes none:
a conversion that cannot fail is not proved. `Int` order and arithmetic and
powers of two are the prelude's definitions (`CoreSpec.Integers`); a shift's
amount is unsigned, and its model is a `Nat`. A shift is stated with the
prelude's `pow2`. -/
def primBound (i : Intrinsic) (ins : List (String × CTy KTm KTy))
    (ret : CTy KTm KTy) : Option KTm :=
  let pow2 (n : Nat) : KTm := .nat (2 ^ n)
  let pow2Of (n : KTm) : KTm := .app (c "pow2") n
  match i, ins, ret with
  | .arith .shl .proved, [(a, .int w false _), (n, .int wn false _)], _ =>
    some <| natLt (apps (c "Nat.mul") [intModel w false a, pow2Of (intModel wn false n)]) (pow2 w)
  | .arith .shl .proved, [(a, .int w true _), (n, .int wn false _)], _ =>
    some <| signedFits w (apps (c "Int.mul")
      [intModel w true a, .app (c "Int.ofNat") (pow2Of (intModel wn false n))])
  | .arith op .proved, [(a, .int w false _), (b, .int w' false _)], _ =>
    if w != w' then none else
    let (x, y) := (intModel w false a, intModel w false b)
    match op with
    | .add => some (natLt (apps (c "Nat.add") [x, y]) (pow2 w))
    | .sub => some (apps (c "Nat.le") [y, x])
    | .mul => some (natLt (apps (c "Nat.mul") [x, y]) (pow2 w))
    | .div | .rem => some (notProp (eq (c "Nat") y (.nat 0)))
    | _ => none
  | .arith op .proved, [(a, .int w true _), (b, .int w' true _)], _ =>
    if w != w' then none else
    let (x, y) := (intModel w true a, intModel w true b)
    let min : KTm := intLit (-(2 ^ (w - 1) : Int))
    match op with
    | .add => some (signedFits w (apps (c "Int.add") [x, y]))
    | .sub => some (signedFits w (apps (c "Int.sub") [x, y]))
    | .mul => some (signedFits w (apps (c "Int.mul") [x, y]))
    | .div | .rem =>
      some (andProp (notProp (eq (c "Int") y (intLit 0)))
        (notProp (andProp (eq (c "Int") x min) (eq (c "Int") y (intLit (-1))))))
    | _ => none
  | .neg .proved, [(a, .int w true _)], _ =>
    some (notProp (eq (c "Int") (intModel w true a) (intLit (-(2 ^ (w - 1) : Int)))))
  | .convert .proved, [(a, .int ws false _)], .int wt signed _ =>
    let x := intModel ws false a
    if !signed && wt < ws then some (natLt x (pow2 wt))
    else if signed && wt <= ws then some (natLt x (pow2 (wt - 1)))
    else none
  | .convert .proved, [(a, .int ws true _)], .int wt signed _ =>
    let x := intModel ws true a
    let nonNeg := apps (c "Int.le") [intLit 0, x]
    if !signed && wt >= ws then some nonNeg
    else if !signed then some (andProp nonNeg (apps (c "Int.lt") [x, intLit (2 ^ wt)]))
    else if wt < ws then some (signedFits wt x)
    else none
  | _, _, _ => none

/-! ## Programs -/

abbrev Ty := CTy KTm KTy
abbrev TyParam := CoreSpec.TyParam KTm KTy
abbrev Bound := CoreSpec.Bound KTm KTy


/-- An enum: each variant with its payload types, which may mention the
type parameters by name. -/
structure EnumDecl where
  name : String
  typeParams : List TyParam := []
  variants : List (String × List Ty)
  /-- Declared with no cleanup: not `!Discard` and no `Drop`. The enum is
  plain when this holds and its payloads' types are plain. -/
  plain : Bool := false
  /-- Declared `Copy` (`types.class.copy`). The enum is Copy when this
  holds and its payloads' types are Copy. -/
  copy : Bool := false
  /-- The `drop` method of its `Drop` implementation (`core.check.drop-def`). -/
  drop : Option String := none
  /-- The inductive type elaboration declares as its structural model
  (`core.syntax.terms`), over the models of its type arguments: what its
  values are in a trait's logical members (`core.check.trait`). -/
  model : Option String := none
  /-- A union (`types.union`): its tag is logical, so it has no `case`
  (`core.check.select`) and holds no tag at run time. -/
  union : Bool := false

/-- A struct's own model (`types.logical.model.replace`): its model type,
a term over the logical variables of the struct's type parameters (each
`a`'s snapshot type `a`, model type `a::model` and model function
`a::model_of`), and the definition that reads a snapshot into it. The
definition takes those variables in the order of the parameters, then the
snapshot. -/
structure OwnModel where
  ty : KTm
  fn : String

/-- A struct. A field's type may mention the type parameters and the
indices by name. -/
structure StructDecl where
  name : String
  typeParams : List TyParam := []
  indices : List String := []
  fields : List (String × Ty)
  /-- Declared with no cleanup: not `!Discard` and no `Drop`. The struct is
  plain when this holds and its fields' types are plain. -/
  plain : Bool := false
  /-- Declared `!Discard`: an open place of it keeps an enclosing obligation
  until `destruct` (`core.check.destruct`). -/
  linear : Bool := false
  /-- Declared `Copy` (`types.class.copy`). The struct is Copy when this
  holds and its fields' types are Copy. -/
  copy : Bool := false
  /-- The `drop` method of its `Drop` implementation (`core.check.drop-def`). -/
  drop : Option String := none
  /-- The inductive type elaboration declares as its structural model
  (`core.syntax.terms`), over the models of its type arguments: what its
  values are in a trait's logical members (`core.check.trait`). -/
  model : Option String := none
  /-- Its own model, from its `Model` implementation, which replaces the
  structural one wherever the struct is modeled. -/
  own : Option OwnModel := none

/-- `static X: T = c` or `static mut X: T = c` (`core.syntax.programs`):
its initializer is a constant. A string literal is a static of type `str`
with no name in the source. -/
structure StaticDecl where
  name : String
  ty : Ty
  init : Const
  mutable : Bool := false

/-- A trait, as far as the logic sees it: the family `Type → Type` of the
types of its logical members and laws, a closed term. -/
structure TraitDecl where
  name : String
  interface : KTm
  /-- The trait's type parameters after the receiver. -/
  params : List String := []
  /-- The trait's logical indices, with their types, which may mention
  `Self` and `params` (`gen.trait.logical`). A member's signature, the
  interface and the supertraits may mention them by name. -/
  indices : List (String × KTy) := []
  /-- Its associated types (`core.ty.assoc`). -/
  assocs : List String := []
  /-- `trait I: I' + ..`: its supertraits, which every implementer also
  implements and every bound `a: I` brings (`core.check.trait`). -/
  supers : List Bound := []
  /-- Its runtime members, with the receiver written as the type parameter
  `Self` and the trait's parameters as type parameters
  (`core.syntax.decls`). -/
  members : List (String × FnSig KTm KTy) := []
  /-- For a member with a default body, the function that is its body: it
  takes `Self: I` and the trait's parameters first, then the member's own,
  and an implementation that names no function for the member uses it at
  its receiver and arguments (`core.check.trait`). -/
  defaults : List (String × String) := []

/-- The type parameters a trait's member signatures are written over:
`Self`, bounded by the trait at its own parameters, then those parameters.
`Self` may be linear: any type may implement a trait, so a default body
never drops a `Self` value. -/
def TraitDecl.lead (t : TraitDecl) : List TyParam :=
  { name := "Self",
    bounds := [{ trait := t.name, args := t.params.map .param, indices := t.indices.map (.var ·.1) }],
    maybeLinear := true } ::
    t.params.map ({ name := · })

/-- An implementation: the closed term it gives for the trait's family at
the type's model type. -/
structure Impl where
  /-- `impl<a..>`: the parameters its receiver and arguments are written
  in (`core.syntax.decls`). Each occurs in the receiver or an argument, and
  each of its functions takes them first, by these names. -/
  typeParams : List TyParam := []
  /-- `impl<..; i..>`: its logical indices, with their types, after its
  type parameters. Each occurs as an index of the receiver, of an argument
  or of the trait (`core.check.impl`); each of its functions takes them
  first among its logical parameters, and its witness is a function of
  them. -/
  indices : List (String × KTy) := []
  ty : Ty
  trait : String
  witness : KTm
  /-- The trait's arguments after the receiver. -/
  args : List Ty := []
  /-- The trait's logical indices. -/
  traitIndices : List KTm := []
  /-- The associated types it gives. -/
  assocTys : List (String × Ty) := []
  /-- The function it names for each runtime member. -/
  members : List (String × String) := []

/-- The type of a witness of the trait `t` (`core.check.trait`): its
interface applied to the receiver's model type `self`, then the model
types of the trait's arguments `args` and of its associated types
`assocs`, in declaration order. The trait's indices are not among them: a
logical member whose type mentions them takes them as its first arguments,
so a witness is closed over the indices of every use.

Known limit: an implementation's index fixed only by an index of its
receiver or arguments, not by a trait index, is not available to its
logical members, since a model type carries no indices; the checker
rejects a witness that mentions one (`core.check.trait`). -/
def TraitDecl.dictTy (t : TraitDecl) (self : KTm) (args assocs : List KTm) : KTm :=
  apps t.interface (self :: args ++ assocs)

/-- The logical variable for the bound `a: I`. -/
def dictName (a I : String) : String := a ++ "::" ++ I

/-- The logical variable for the snapshot type of the associated type
`a::N` of the bound `a: I` (`core.ty.assoc`): opaque, as `a`'s own is. -/
def assocName (a I N : String) : String := a ++ "::" ++ I ++ "::" ++ N

/-- The logical variable for the model type of the type variable `a`, a
type parameter or an associated type of one (`core.check.trait`): opaque,
as `a` is, and apart from it, since an instance's model need not be its
snapshot type (`u32`'s is `Nat`). -/
def modelName (a : String) : String := a ++ "::model"

/-- The logical variable for the function from `a`'s snapshots to its
models (`logic.model`). -/
def modelFnName (a : String) : String := a ++ "::model_of"

/-- A permission record `perm Name(indices) { values; fields }`
(`perm.record`): its indices with their types, its logical value fields,
and the permissions and proofs transferred by its steps. A value's
type may mention the indices. A proof can also mention the snapshot
of a preceding permission field. -/
structure PermRecord where
  name : String
  /-- Declared `!Discard` (`perm.linear`). -/
  linear : Bool := false
  indices : List (String × KTm) := []
  values : List (String × KTm) := []
  fields : List (String × KTy) := []

deriving instance BEq for CTy, NeedsParam, Proverb.CoreSpec.Bound, Proverb.CoreSpec.TyParam,
  Result, FnSig
deriving instance BEq for TraitDecl

/-- A library declaration bound to the prelude's of the same name by
language item (`core.check.bound`), as elaboration lowered it: a logical
type, a trusted rule, or a trait. -/
inductive BoundDecl where
  | inductive (d : ProofKernel.Inductive)
  | trusted (sig : FnSig KTm KTy)
  | trait (d : TraitDecl)
  deriving Inhabited

/-- The declarations of a program over the kernel logic. -/
structure Program where
  env : Lean.Environment
  /-- A missing header denotes the original 64-bit corpus. -/
  pointerWidth? : Option Nat := none
  /-- The standard library's declarations bound to the prelude's by
  language item (`core.check.bound`): each prelude inductive's name, with
  the library's declaration of it as elaboration lowered it. -/
  bound : List (String × BoundDecl) := []
  /-- The prelude's inductive types no program builds or takes apart:
  their constructors and recursor may not be named (`core.check.bound`). -/
  reserved : List String := []
  /-- The logical inductive types (RFC 0031), admitted before the
  definitions. -/
  inductives : List ProofKernel.Inductive := []
  definitions : List ProofKernel.Definition := []
  structs : List StructDecl := []
  enums : List EnumDecl := []
  traits : List TraitDecl := []
  impls : List Impl := []
  /-- The type parameters of the function being checked, with their
  bounds. -/
  scope : List TyParam := []
  /-- Permission types, with whether each is linear. -/
  perms : List (String × Bool) := []
  records : List PermRecord := []
  fns : List (String × FnSig KTm KTy) := []
  /-- Trusted erased functions, with no body: the deed rules. -/
  trusted : List (String × FnSig KTm KTy) := []
  /-- Erased functions that must have a body (RFC 0023). They call each
  other with no cycle (`fn.erase.body`). -/
  erasedFns : List (String × FnSig KTm KTy × Option (Stmt KTm KTy)) := []
  /-- The bodies of the functions that have one. -/
  bodies : List (String × Stmt KTm KTy) := []
  statics : List StaticDecl := []

def paramArgument (q : TyParam) (suffix_ : String := "") : Ty :=
  if q.lengthParam then .constLen (.param (q.name ++ suffix_)) else .param (q.name ++ suffix_)

mutual
/-- `T` is the pattern `pat` with each of `vars` replaced, extending `σ`
(first-order matching). -/
partial def matchTy (vars : List String) (σ : List (String × Ty)) : Ty → Ty → Option (List (String × Ty))
  | .constLen (.param a), T@(.constLen _) =>
    if vars.contains a then
      match σ.lookup a with
      | some U => if U == T then some σ else none
      | none => some (σ ++ [(a, T)])
    else if T == .constLen (.param a) then some σ else none
  | .param _, .constLen _ => none
  | .param a, T =>
    if vars.contains a then
      match σ.lookup a with
      | some U => if U == T then some σ else none
      | none => some (σ ++ [(a, T)])
    else if T == .param a then some σ else none
  | .ptr p, .ptr T | .slice p, .slice T => matchTy vars σ p T
  | .array p n, .array T m => do matchTy vars (← matchTy vars σ (.constLen n) (.constLen m)) p T
  | .tuple ps, .tuple Ts => matchTys vars σ ps Ts
  -- indices are disregarded: an implementation is selected by types alone
  -- (`gen.impl.coherence`), its index constraints checked after
  | .named n ps _, .named m Ts _ => if n == m then matchTys vars σ ps Ts else none
  | .fnPtr ms ps r, .fnPtr ns Ts R =>
    if ms == ns then matchTys vars σ (r :: ps) (R :: Ts) else none
  | .externFn ps r, .externFn Ts R => matchTys vars σ (r :: ps) (R :: Ts)
  | p, T => if p == T then some σ else none

partial def matchTys (vars : List String) (σ : List (String × Ty)) :
    List Ty → List Ty → Option (List (String × Ty))
  | [], [] => some σ
  | p :: ps, T :: Ts => do matchTys vars (← matchTy vars σ p T) ps Ts
  | _, _ => none
end

/-- The bounds a bound `b` on the receiver `T` brings: `b` and,
transitively, each supertrait at its arguments, with `Self` the receiver
and the trait's parameters `b`'s arguments. A cycle of supertraits stops at
the fuel. -/
def Program.closureAt (P : Program) (T : Ty) (b : Bound) : List Bound :=
  let rec go : Nat → List Bound → List Bound → List Bound
    | 0, _, seen => seen
    | _ + 1, [], seen => seen
    | fuel + 1, b :: rest, seen =>
      if seen.contains b then go fuel rest seen
      else
        let supers := match P.traits.find? (·.name == b.trait) with
          | some t =>
            -- the trait's indices are the bound's
            let ι := (t.indices.map (·.1)).zip b.indices
            t.supers.map fun S =>
              let S := S.subst (("Self", T) :: t.params.zip b.args)
              { S with indices := S.indices.map (KTm.subst ι) }
          | none => []
        go fuel (rest ++ supers) (seen ++ [b])
  go (P.traits.length + 1) [b] []

/-- The traits a bound on `I` brings, by name. -/
def Program.boundClosure (P : Program) (I : String) : List String :=
  (P.closureAt (.param "Self") { trait := I }).map (·.trait)

/-- The index positions of a pattern type against a type of the same
structure, pairwise: each index of a struct, enum or union in `p` with the
one at the same place in `T`. -/
partial def indexPairs : Ty → Ty → List (KTm × KTm)
  | .ptr p, .ptr T | .slice p, .slice T | .array p _, .array T _ => indexPairs p T
  | .tuple ps, .tuple Ts => (ps.zip Ts).flatMap fun (p, T) => indexPairs p T
  | .named _ ps is, .named _ Ts js =>
    is.zip js ++ (ps.zip Ts).flatMap fun (p, T) => indexPairs p T
  | .fnPtr _ ps r, .fnPtr _ Ts R | .externFn ps r, .externFn Ts R =>
    ((r :: ps).zip (R :: Ts)).flatMap fun (p, T) => indexPairs p T
  | _, _ => []

/-- The terms an implementation's indices take where its head stands at the
types `ts` and, when known, the trait's indices `idx` (`core.check.trait`):
an index standing alone at a position takes the term there; every index must
take one, and every other position must then be the same term
(`gen.impl.coherence`: indices take no part in selecting it). Without `idx`
only the positions in `ts` are read and none is required to agree.

Agreement is syntactic equality, as for the indices of a named type
everywhere else in Core (type equality, `matchTy` before indices were
disregarded there); if type-index equality ever becomes conversion, this
changes with it. -/
def implIndices (i : Impl) (ts : List Ty) (idx : Option (List KTm)) :
    Option (List (String × KTm)) := do
  let vars := i.indices.map (·.1)
  let pairs := ((i.ty :: i.args).zip ts).flatMap (fun (p, T) => indexPairs p T) ++
    (match idx with | some js => i.traitIndices.zip js | none => [])
  let σ := pairs.foldl (fun σ (p, t) => match p with
    | .var v => if vars.contains v && (σ.lookup v).isNone then σ ++ [(v, t)] else σ
    | _ => σ) []
  match idx with
  | none => pure σ
  | some _ =>
    guard (vars.all fun v => (σ.lookup v).isSome)
    guard (pairs.all fun (p, t) => p.subst σ == t)
    pure σ

mutual
/-- `T` implements `I<args..; idx..>` (`core.check.trait`): a type parameter
by a declared bound or one it brings, at the same indices, any other type by
an implementation whose head matches and whose bounds and index constraints
hold. Without `idx` the indices are not asked about. -/
partial def implementsTy (P : Program) (T : Ty) (I : String) (args : List Ty := [])
    (idx : Option (List KTm) := none) : Bool :=
  -- a use gives every index of the trait
  idx.all (fun js => (P.traits.find? (·.name == I)).all (·.indices.length == js.length)) &&
  match T with
  | .param a => P.scope.any fun q => q.name == a && q.bounds.any fun b =>
      (P.closureAt T b).any fun c => c.trait == I && c.args == args &&
        idx.all (c.indices == ·)
  | _ => P.impls.any fun i => i.trait == I && (implMatch P i (T :: args) idx).isSome

/-- The types an implementation's parameters take for the receiver and
arguments `ts`, and the terms its indices take, when its head matches them
and its bounds and index constraints hold there (`implIndices`). -/
partial def implMatch (P : Program) (i : Impl) (ts : List Ty) (idx : Option (List KTm) := none) :
    Option (List (String × Ty) × List (String × KTm)) := do
  let vars := i.typeParams.map (·.name)
  let σ ← matchTys vars [] (i.ty :: i.args) ts
  let ι ← implIndices i ts idx
  guard (i.typeParams.all fun q => q.bounds.all fun J =>
    match σ.lookup q.name with
    | some U => meets P U
        { J with args := J.args.map (·.subst σ (KTm.subst ι) (KTy.subst ι))
                 indices := J.indices.map (KTm.subst ι)
                 bindings := J.bindings.map fun (n, u) => (n, u.subst σ (KTm.subst ι) (KTy.subst ι)) }
        idx.isSome
    | none => false)
  pure (σ, ι)

/-- `T` meets the bound `b`: it implements the trait, at the bound's indices
when `indexed`, and each associated type the bound fixes is that type
(`core.check.trait`, `core.ty.assoc`). -/
partial def meets (P : Program) (T : Ty) (b : Bound) (indexed : Bool := true) : Bool :=
  implementsTy P T b.trait b.args (if indexed then some b.indices else none) &&
    b.bindings.all fun (n, u) => normTy P (.assoc b.trait n (T :: b.args) []) == normTy P u

/-- The implementation of `I<args; idx>` for a concrete receiver: the
unique one whose head matches by types (`core.check.trait`), with the types
its parameters take and the terms its indices take; with `idx`, its index
constraints hold. -/
partial def implAt (P : Program) (recv : Ty) (I : String) (args : List Ty)
    (idx : Option (List KTm) := none) : Option (Impl × List (String × Ty) × List (String × KTm)) :=
  match P.impls.filterMap fun i =>
      if i.trait == I then (implMatch P i (recv :: args)).map (i, ·) else none with
  | [(i, _)] => (implMatch P i (recv :: args) idx).map fun (σ, ι) => (i, σ, ι)
  | _ => none

/-- The type a bound in scope on the type parameter `recv` fixes its
associated type `I<args>::N` to, through the supertraits the bound brings;
`seen` as in `normTyIn`. -/
partial def fixedBy (P : Program) (seen : List Ty) (recv : Ty) (I N : String) (args : List Ty) :
    Option Ty :=
  match recv with
  | .param a =>
    ((P.scope.filter (·.name == a)).flatMap fun q => q.bounds.flatMap (P.closureAt recv)).findSome? fun c =>
      if c.trait == I && c.args.length == args.length && c.args.map (normTyIn P seen) == args
      then c.bindings.lookup N else none
  | _ => none

/-- `normTy`, with the projections of type parameters being replaced now in
`seen`: a binding that leads back to one of them leaves it as written, so
normalizing ends. -/
partial def normTyIn (P : Program) (seen : List Ty) : Ty → Ty
  | .ptr T => .ptr (normTyIn P seen T)
  | .array T n => .array (normTyIn P seen T) n
  | .slice T => .slice (normTyIn P seen T)
  | .tuple Ts => .tuple (Ts.map (normTyIn P seen))
  | .named n ts is => .named n (ts.map (normTyIn P seen)) is
  | .fnPtr ms ps r => .fnPtr ms (ps.map (normTyIn P seen)) (normTyIn P seen r)
  | .externFn ps r => .externFn (ps.map (normTyIn P seen)) (normTyIn P seen r)
  | .any bs ls body => .any bs ls (normTyIn P seen body)
  | .assoc I N ts is =>
    let ts := ts.map (normTyIn P seen)
    match ts with
    | recv :: args =>
      match recv with
      | .param _ =>
        let me : Ty := .assoc I N ts is
        if seen.contains me then me
        else
          let seen := seen ++ [me]
          match fixedBy P seen recv I N args with
          | some T => normTyIn P seen T
          | none => me
      | _ =>
        match (implAt P recv I args).bind (fun (i, σ, ι) =>
            (i.assocTys.lookup N).map (·.subst σ (KTm.subst ι) (KTy.subst ι))) with
        | some T => normTyIn P seen T
        | none => .assoc I N ts is
    | [] => .assoc I N ts is
  | T => T

/-- A type with each associated type of a concrete receiver replaced by
the type its implementation gives, and of a type parameter by the type a
bound in scope fixes it to (`core.ty.assoc`, `core.check.trait`). Any other
associated type of a type parameter stays as written.

The implementation functions here are `partial`: finding an
implementation and normalizing call on each other, and they end by the
form rules (`core.check.impl.founded`, RFC 0044) and the `seen` list,
which is not a measure Lean sees. -/
partial def normTy (P : Program) (t : Ty) : Ty := normTyIn P [] t
end

def implOf (P : Program) (recv : Ty) (I : String) (args : List Ty) : Option Impl :=
  (implAt P recv I args).map (·.1)

/-- The bounds a type parameter brings at the type arguments `types`: its
declared bounds and their supertraits, with the arguments instantiated,
once per trait. -/
def broughtAt (P : Program) (q : TyParam) (types : List (String × Ty)) (T : Ty) : List Bound :=
  (q.bounds.flatMap fun b => P.closureAt T (b.subst types)).foldl
    (fun acc b => if acc.any (·.trait == b.trait) then acc else acc ++ [b]) []

mutual
/-- The dictionary of `T` for `I<args..>`: a bound's variable, or the
witness of the implementation that applies, with its parameters' logical
variables replaced as `vars` and the bounds give them
(`core.check.trait`). -/
partial def witnessOf (P : Program) (vars : String → Ty → List (String × KTm)) (T : Ty)
    (I : String) (args : List Ty) : Option KTm :=
  match T with
  | .param a => if implementsTy P T I args then some (.var (dictName a I)) else none
  | _ => (implAt P T I args).map fun (i, σ, _) =>
    if i.typeParams.isEmpty then i.witness
    else i.witness.subst (typeTermsWith P vars σ i.typeParams)

/-- Type arguments as terms for the logical variables of the type
parameters `params`: what `vars` gives for each parameter and for the
associated types of each bound it brings, and the bound's dictionary. -/
partial def typeTermsWith (P : Program) (vars : String → Ty → List (String × KTm))
    (types : List (String × Ty)) (params : List TyParam) : List (String × KTm) :=
  types.flatMap fun (a, T) =>
    let brought := match params.find? (·.name == a) with
      | some q => broughtAt P q types T
      | none => []
    let values := match T with
      | .constLen (.lit n) => [(a, KTm.nat n), (a ++ "::fits", embed (numeralLe n (2 ^ (P.pointerWidth?.getD 64) - 1)))]
      | .constLen (.param x) => [(a, KTm.var x), (a ++ "::fits", KTm.var (x ++ "::fits"))]
      | _ => vars a T
    values ++ brought.flatMap fun b =>
      match P.traits.find? (·.name == b.trait), witnessOf P vars T b.trait b.args with
      | some t, some w => (dictName a b.trait, w) ::
          t.assocs.flatMap fun N => vars (assocName a b.trait N) (.assoc b.trait N (T :: b.args) [])
      | _, _ => []
end

/-- The record shape of a tuple or a payload: its components named by
position. -/
def positional (name : String) (shapes : List Shape) : Shape :=
  .record name (.ofList (shapes.mapIdx fun i s => (toString i, s)))

/-- An array's length as a term. -/
def lenTm : Len → KTm
  | .lit n => .nat n
  | .param x => .var x

/-- Permission indices name a source type, which is finer than its
snapshot. For example u64 and usize can have the same bounded model.
Use the existing nominal product markers for the head and each argument.
A parameter is replaced at the same time as its snapshot type, including
under constructors. Unsupported types have no identifier. -/
def identityName (a : String) := a ++ "::identity"

def identityNode (head : String) (args : List KTm := []) : KTm :=
  .shapeTy (positional ("permission/" ++ head) (args.map .scalar))

partial def permissionIdentity : Ty → Option KTm
  | .param x => some (.var (identityName x))
  | .int w s size => some (identityNode s!"int/{w}/{s}/{size}")
  | .char => some (identityNode "char")
  | .bool => some (identityNode "bool")
  | .float w => some (identityNode s!"float/{w}")
  | .str => some (identityNode "str")
  | .never => some (identityNode "never")
  | .ptr t => do return identityNode "ptr" [← permissionIdentity t]
  | .slice t => do return identityNode "slice" [← permissionIdentity t]
  | .tuple ts => do return identityNode "tuple" (← ts.mapM permissionIdentity)
  | .named n ts [] => do return identityNode ("named/" ++ n) (← ts.mapM permissionIdentity)
  | .array t n => do
    let length := KTm.pi (apps (c "Eq" [1]) [c "Nat", lenTm n, lenTm n]) unitTy
    return identityNode "array" [← permissionIdentity t, length]
  | _ => none

/-- Only a parameterized permission record needs these additional indices. -/
def usesPermissionIdentity (P : Program) : Bool :=
  P.records.any fun r => r.indices.any fun i => i.1.endsWith "::identity"

/-- A field may mention both the snapshot type and the finer nominal
identity of a permission argument. Instantiate them together. -/
def typeTerms (P : Program) (image : Ty → KTm) (types : List (String × Ty))
    (params : List TyParam) : List (String × KTm) :=
  typeTermsWith P (fun v T =>
    (v, image T) :: (if usesPermissionIdentity P then
      [(identityName v, (permissionIdentity T).getD (.unrepresented "a permission type argument"))]
    else [])) types params

def Shape.asType : Option Shape → KTm
  | some (.scalar A) => A
  | some s => .shapeTy s
  | none => .unrepresented "the snapshot type of this type"

/-- The fields of a struct at type arguments and indices; none where the
number of type arguments differs or one does not meet its bounds. -/
def StructDecl.fieldsAt (P : Program) (image model : Ty → KTm) (d : StructDecl)
    (types : List Ty) (indices : List KTm) : Option (List (String × Ty)) :=
  if types.length == d.typeParams.length &&
      (d.typeParams.zip types).all (fun e => e.1.bounds.all fun b =>
        meets P e.2 (b.subst ((d.typeParams.map TyParam.name).zip types))) then
    let types := (d.typeParams.map TyParam.name).zip types
    -- a logical field of type `ModelOf<a>` names `a::model`, the type
    -- argument's model type (`types.logical.model`)
    let models := types.map fun (a, T) => (modelName a, model T)
    let σ := typeTerms P image types d.typeParams ++ models ++ d.indices.zip indices
    some (d.fields.map fun f => (f.1, f.2.subst types (KTm.subst σ) (KTy.subst σ)))
  else none

/-- The variants of an enum at type arguments; none where the number of
type arguments differs or one does not meet its bounds. -/
def EnumDecl.variantsAt (P : Program) (image : Ty → KTm) (d : EnumDecl)
    (types : List Ty) : Option (List (String × List Ty)) :=
  if types.length == d.typeParams.length &&
      (d.typeParams.zip types).all (fun e => e.1.bounds.all fun b =>
        meets P e.2 (b.subst ((d.typeParams.map TyParam.name).zip types))) then
    let types := (d.typeParams.map TyParam.name).zip types
    let σ := typeTerms P image types d.typeParams
    some (d.variants.map fun v => (v.1, v.2.map (·.subst types (KTm.subst σ) (KTy.subst σ))))
  else none

/-! ### The kernel type of a trait value type (`core.any.kernel`) -/

/-- The type mentions a type binder of one of the `k` trait value types it
stands in (`lvl` more were entered inside it). -/
partial def mentionsAnyBinder (k : Nat) (lvl : Nat) : Ty → Bool
  | .param n => (anyBinderDepth? n).any fun d => d ≥ lvl && d < lvl + k
  | .ptr t | .slice t | .array t _ => mentionsAnyBinder k lvl t
  | .tuple ts | .named _ ts _ | .assoc _ _ ts _ => ts.any (mentionsAnyBinder k lvl)
  | .fnPtr _ ps r | .externFn ps r => ps.any (mentionsAnyBinder k lvl) || mentionsAnyBinder k lvl r
  | .any bs _ body =>
    (bs.any fun b => b.1.any fun e => e.2.any (mentionsAnyBinder k (lvl + 1)))
      || mentionsAnyBinder k (lvl + 1) body
  | _ => false

/-- The skeleton of a part of a trait value type, `k` trait value types
in: every largest part that mentions no binder is a hole, collected in
order; the rest is written out. None where a part that mentions a binder
has a form not given a kernel type yet: a logical binder, an index term, a
logical type, or an array length that is a parameter. -/
partial def anySkeletonAt (k : Nat) (T : Ty) : StateT (List Ty) Option String := do
  if !mentionsAnyBinder k 0 T then
    let holes ← get
    set (holes ++ [T])
    return s!"_{holes.length}"
  let list (ts : List Ty) : StateT (List Ty) Option String :=
    return ", ".intercalate (← ts.mapM (anySkeletonAt k))
  match T with
  | .param n => pure n
  | .ptr t => return s!"Ptr<{← anySkeletonAt k t}>"
  | .slice t => return s!"[{← anySkeletonAt k t}]"
  | .array t (.lit n) => return s!"[{← anySkeletonAt k t}; {n}]"
  | .tuple ts => return s!"({← list ts})"
  | .named n ts [] => return s!"{n}<{← list ts}>"
  | .assoc I N ts [] => return s!"{I}::{N}<{← list ts}>"
  | .fnPtr ms ps r =>
    let m (x : Mode) : String := match x with
      | .val => ""
      | .shr => "&"
      | .mut => "&mut "
    return s!"fn({", ".intercalate ((ms.zip (← ps.mapM (anySkeletonAt k))).map fun e => m e.1 ++ e.2)}) -> {← anySkeletonAt k r}"
  | .externFn ps r => return s!"extern fn({← list ps}) -> {← anySkeletonAt k r}"
  | .any bs [] body => anySkeletonAny k bs body
  | _ => failure
where
  anySkeletonAny (k : Nat) (bs : List (List (String × List Ty) × Bool)) (body : Ty) :
      StateT (List Ty) Option String := do
    let binders ← bs.mapM fun (bounds, maybeLinear) => do
      let bounds ← bounds.mapM fun (I, args) =>
        return s!"{I}<{", ".intercalate (← args.mapM (anySkeletonAt (k + 1)))}>"
      return (if maybeLinear then "?Discard + " else "") ++ " + ".intercalate bounds
    return s!"Any<|{", ".intercalate binders}| {← anySkeletonAt (k + 1) body}>"

/-- The skeleton of a trait value type and the parts it abstracts, in
order (`core.any.kernel`). -/
def anySkeleton : Ty → Option (String × List Ty)
  | .any bs [] body => (anySkeletonAt.anySkeletonAny 0 bs body).run []
  | _ => none

/-- The name of the kernel's constant for a skeleton. -/
def anyConst (skeleton : String) : String := "Any#" ++ skeleton

/-- The kernel's opaque type for a skeleton that abstracts `n` types
(`core.any.kernel`): a definition whose body the kernel does not unfold,
so nothing is known of its values but equality. It is a definition, not an
axiom: its body is `PUnit`. -/
def anyDefinition (skeleton : String) (n : Nat) : ProofKernel.Definition :=
  let rec tele (mk : KTerm → KTerm → KTerm) (body : KTerm) : Nat → KTerm
    | 0 => body
    | n + 1 => mk (.sort 1) (tele mk body n)
  { name := anyConst skeleton
    type := tele .pi (.sort 1) n
    value := tele .lam (.constant "PUnit" [1]) n
    opaqueBody := true }

/-- The type a logical trait value has as a variable of `L`
(`core.any.held`): a permission type named by the skeleton of its trait
value type, indexed by what the skeleton abstracts: the snapshot types of
the abstracted types, then the abstracted terms. The skeleton does not
change under substitution, so the type of an instance is the instance of
the type. -/
def anyLT (image : Ty → KTm) : Ty → Option KTy
  | .any bs ls (.logical B) => do
    let bound (b : String × List Ty) : StateT (List Ty) Option String :=
      return s!"{b.1}<{", ".intercalate (← b.2.mapM (anySkeletonAt 1))}>"
    let binderKey (b : List (String × List Ty) × Bool) : StateT (List Ty) Option String :=
      return (if b.2 then "?Discard + " else "") ++ " + ".intercalate (← b.1.mapM bound)
    let (binders, tys) ← (bs.mapM binderKey).run []
    let binder (x : String) : Bool := x.startsWith "%any"
    let ((ls, B), tms) := (do
      let ls ← ls.mapM (KTy.abstr binder)
      return (ls, ← B.abstr binder) : StateM (List KTm) (List KTy × KTy)).run []
    some (.perm s!"Any#|{", ".intercalate binders}; {", ".intercalate (ls.map KTy.key)}| {B.key}"
      (.ofList (tys.map image ++ tms)))
  | _ => none

/-! ## Array and slice contents (RFC 0031) -/

/-- `List E`, the prelude's list (`Lists.listInductive`), the logical
twin of array and slice contents. -/
def listTy (E : KTm) : KTm := .app (c "List") E

/-- `List.length E l`. -/
def listLen (E l : KTm) : KTm := apps (c "List.length") [E, l]

/-- What an array's snapshot proves of its list: `fun l => len E l = n`. -/
def arrayRange (E n : KTm) : KTm :=
  .lam (listTy E) (apps (c "Eq" [1]) [c "Nat", listLen E (.bound 0), n])

/-- A sequence's snapshot type: its list of elements of snapshot type `E`
with the proof that `R` holds of it, as an integer's snapshot is its value
with the proof of its range. -/
def seqTy (E R : KTm) : KTm := apps (c "PSigma" [1, 0]) [listTy E, R]

/-- The list of a sequence's snapshot `x`. -/
def seqList (E R x : KTm) : KTm := apps (c "PSigma.fst" [1, 0]) [listTy E, R, x]

/-- The proof a sequence's snapshot `x` carries, of `R` at its list. -/
def seqProof (E R x : KTm) : KTm := apps (c "PSigma.snd" [1, 0]) [listTy E, R, x]

/-- A sequence's snapshot from its list `l` and a proof `h` of `R l`. -/
def seqMk (E R l h : KTm) : KTm := apps (c "PSigma.mk" [1, 0]) [listTy E, R, l, h]

/-- The snapshot type of an array of `n` elements of snapshot type `E`: its
list with the proof of its length. -/
def arrayTy (E n : KTm) : KTm := seqTy E (arrayRange E n)

/-- The list of an array's snapshot `x`. -/
def arrayList (E n x : KTm) : KTm := seqList E (arrayRange E n) x

/-- The width of `usize` that snapshots are stated at (`Decls.usize`). -/
def Program.usize (P : Program) : Nat := P.pointerWidth?.getD 64

/-- What a slice's snapshot proves of its list: its length fits `usize`
(`core.check.len`), so that `len(&p)` has a `usize` content. -/
def sliceRange (width : Nat) (E : KTm) : KTm :=
  .lam (listTy E) (.app (c (fitsName width false)) (listLen E (.bound 0)))

/-- The snapshot type of a slice of elements of snapshot type `E`. -/
def sliceTy (width : Nat) (E : KTm) : KTm := seqTy E (sliceRange width E)

/-- `f` applied to each element of `l : List E`, a `List M`, by the list's
recursor. `E`, `M` and `f` are closed under the binders it adds. -/
def listMap (E M f l : KTm) : KTm :=
  apps (c "List.rec" [1])
    [E, .lam (listTy E) (listTy M), .app (c "List.Nil") M,
     .lam E (.lam (listTy E) (.lam (listTy M) (apps (c "List.Cons") [M, .app f (.bound 2), .bound 0]))),
     l]

/-- Close a proof about the stored values over those values, just as
for runtime records. A proof mentioning an owned permission or an
earlier proof is available only on open. Bind data before substituting
indices so a caller variable cannot become a sibling projection. -/
def PermRecord.snapshotProofs (r : PermRecord) : List (String × Shape) :=
  r.fields.filterMap fun (f, t) => do
    let .ty prop := t | none
    guard (prop.anyVar (fun x => r.values.any (·.1 == x)))
    guard (!prop.anyVar (fun x => r.fields.any (·.1 == x)))
    let body := prop.bindData (r.values.map Prod.fst) 0
    let family := r.values.foldr (fun (_, ty) b => KTm.lam (.shapeTy (.scalar ty)) b) body
    return (f, .proof family)

/-- State and its dependent evidence describe the permission.
Projecting that evidence never returns an owned field. -/
def PermRecord.shape (r : PermRecord) (indices : List KTm) : Shape :=
  let σ := (r.indices.map Prod.fst).zip indices
  let data := r.values.map fun e => (e.1, Shape.scalar e.2)
  (Shape.record r.name (.ofList (data ++ r.snapshotProofs))).subst σ

/-- Taking a permission out of a runtime field must give the same
snapshot as borrowing the permission directly. Unstructured deeds
carry no data beyond their indices. -/
def Program.permissionShape (P : Program) (n : String) (is : KTms) : Shape :=
  match P.records.find? (·.name == n) with
  | some r => r.shape is.toList
  | none => .scalar unitTy

mutual
/-- The snapshot type of a runtime type, where it is represented. The fuel
bounds the nesting of structs; a recursive struct has no snapshot type
here. -/
def shapeOfTy (P : Program) : Nat → Ty → Option Shape
  | _, .bool => some (.scalar boolTy)
  | _, .char => some (.scalar (c "Nat"))
  | _, .tuple [] => some (.scalar unitTy)
  | _, .int w s _ => some (.scalar (intTy w s))
  -- An opaque snapshot distinguishes floats from integers, and each
  -- width from the other. No arithmetic or numeric comparison laws.
  | _, .float w => do
    guard (w == 32 || w == 64)
    -- A structural model can mention this type in an inductive
    -- declaration, before the named integer range predicates exist.
    let (domain, range) := RuntimeModel.integerSnapshot w false
    let word := embed (kapps (kc "PSigma" [1, 0]) [domain, range])
    -- Pairing with unit keeps every bit pattern and distinguishes this
    -- scalar from the integer. A record would request a structural model.
    return .scalar (apps (c "PSigma" [1, 1]) [unitTy, .lam unitTy word])
  | _, .logical (.ty A) => some (.scalar A)
  | _, .logical (.perm n is) => some (P.permissionShape n is)
  | _, .param a => some (.scalar (.var a))
  | fuel + 1, .ptr T =>
    some (.scalar (.app (.const "Ptr" []) (Shape.asType (shapeOfTy P fuel T))))
  | fuel + 1, .tuple Us => do
    let shapes ← Us.mapM (shapeOfTy P fuel)
    some (positional "()" shapes)
  | fuel + 1, .named n ts is => do
    if let some e := P.enums.find? (·.name == n) then
      let vs ← e.variantsAt P (fun T => Shape.asType (shapeOfTy P fuel T)) ts
      let shapes ← vs.mapM fun v => do
        let ps ← v.2.mapM (shapeOfTy P fuel)
        some (v.1, positional (n ++ "::" ++ v.1) ps)
      return .enum n (.ofList shapes)
    let d ← P.structs.find? (·.name == n)
    let fields ← d.fieldsAt P (fun T => Shape.asType (shapeOfTy P fuel T))
      (fun T => (modelOfTy P fuel T).getD (Shape.asType (shapeOfTy P fuel T))) ts is
    let mut shapes : List (String × Shape) := []
    let mut data : List (String × Shape) := []
    for (f, t) in fields do
      let s ← shapeOfTy P fuel t
      -- Close any evidence about the stored permission over the
      -- actual earlier data, before a caller can supply the same names.
      if let .logical (.perm ..) := t then
        if s.anyVar (fun x => fields.any (·.1 == x)) then
          guard (!s.anyVar (fun x => fields.any (·.1 == x) && !data.any (·.1 == x)))
          let body := (KTm.shapeTy s).bindData (data.map Prod.fst) 0
          let ty := data.foldr (fun (_, a) b => KTm.lam (.shapeTy a) b) body
          shapes := shapes ++ [(f, .family ty)]
          continue
      if let .logical (.ty prop) := t then
        if prop.anyVar (fun x => data.any (·.1 == x)) then
          let body := prop.bindData (data.map Prod.fst) 0
          let family := data.foldr (fun (_, a) b => KTm.lam (.shapeTy a) b) body
          shapes := shapes ++ [(f, .proof family)]
          continue
      shapes := shapes ++ [(f, s)]
      data := data ++ [(f, s)]
    some (.record n (.ofList shapes))
  | fuel + 1, .assoc I N ts is =>
    match normTy P (.assoc I N ts is) with
    | .assoc I N (.param a :: args) _ =>
      if implementsTy P (.param a) I args then some (.scalar (.var (assocName a I N))) else none
    | .assoc .. => none
    | T => shapeOfTy P fuel T
  -- RFC 0031: a slice's contents are a list of its elements' snapshots with
  -- the proof that its length fits `usize`, an array's that list with the
  -- proof of its length
  | fuel + 1, .slice T => do
    let s ← shapeOfTy P fuel T
    some (.scalar (sliceTy P.usize (Shape.asType (some s))))
  | fuel + 1, .array T n => do
    let s ← shapeOfTy P fuel T
    some (.scalar (arrayTy (Shape.asType (some s)) (lenTm n)))
  -- `core.any.held`: a logical trait value is seen as a permission is.
  | _, .any _ _ (.logical _) => some (.scalar unitTy)
  -- `core.any.kernel`: the opaque constant of the skeleton, applied to the
  -- snapshot types of the parts it abstracts.
  | fuel + 1, T@(.any ..) => do
    let (skeleton, holes) ← anySkeleton (normTy P T)
    some (.scalar (apps (c (anyConst skeleton)) (holes.map fun H => Shape.asType (shapeOfTy P fuel H))))
  | _, _ => none

/-- The model type of a runtime type (`types.logical.model.structural`),
where it is represented: an integer's is `Nat` or `Int`, any other scalar
and a logical type are their own, a permission's is `()`, a struct or enum's is the inductive type
its declaration names as its model at its type arguments' models. A type
parameter's, and an associated type's of one, is its model variable. -/
def modelOfTy (P : Program) : Nat → Ty → Option KTm
  | _, .bool => some boolTy
  | _, .tuple [] => some unitTy
  | _, .int _ s _ => some (c (if s then "Int" else "Nat"))
  | _, .logical (.ty A) => some A
  -- a permission carries no value: its model is `()` (owner 2026-12-12)
  | _, .logical (.perm ..) | _, .logical (.root _) => some unitTy
  | _, .param a => some (.var (modelName a))
  | fuel + 1, .named n ts _ => do
    -- a struct's own model, at its type arguments' snapshot and model
    -- types (`types.logical.model.replace`)
    if let some o := (P.structs.find? (·.name == n)).bind (·.own) then
      let d ← P.structs.find? (·.name == n)
      let σ ← (d.typeParams.zip ts).flatMapM fun (a, T) => do
        let I := Shape.asType (shapeOfTy P fuel T)
        pure [(a.name, I), (modelName a.name, (modelOfTy P fuel T).getD I)]
      return o.ty.subst σ
    let m ← ((P.structs.find? (·.name == n)).bind (·.model)) <|>
      ((P.enums.find? (·.name == n)).bind (·.model))
    let args ← ts.mapM (modelOfTy P fuel)
    some (apps (c m) args)
  | fuel + 1, .assoc I N ts is =>
    match normTy P (.assoc I N ts is) with
    | .assoc I N (.param a :: args) _ =>
      if implementsTy P (.param a) I args then some (.var (modelName (assocName a I N))) else none
    | .assoc .. => none
    | T => modelOfTy P fuel T
  -- a tuple's is the tuple of its components' models, each a component's
  -- snapshot type where it has no model of its own; none where no
  -- component has one, the tuple then being seen by its snapshot type
  | fuel + 1, .tuple Us => do
    let ms := Us.map (modelOfTy P fuel)
    if ms.all Option.isNone then none
    else some (.shapeTy (positional "()"
      ((Us.zip ms).map fun (U, m) => .scalar (m.getD (Shape.asType (shapeOfTy P fuel U))))))
  -- an array's or a slice's is the list of its elements' models
  -- (`types.logical.model.structural`)
  | fuel + 1, .array T _ | fuel + 1, .slice T => do
    let M ← (modelOfTy P fuel T) <|> ((shapeOfTy P fuel T).map fun s => Shape.asType (some s))
    some (listTy M)
  | _, _ => none
end

def fuel : Nat := 64

/-- The snapshot type of a type argument, as a term. -/
def image (P : Program) (T : Ty) : KTm := Shape.asType (shapeOfTy P fuel T)

/-- The model type of a type argument, as a term; a type whose
declaration names no model, or that holds one, is seen by its snapshot
type. -/
def modelImage (P : Program) (T : Ty) : KTm :=
  (modelOfTy P fuel T).getD (image P T)

/-- The function from a type argument's snapshots to its models, as a
term: a type variable's is its model function variable, a type with a
model `fun x => model x : M`, and any other the identity. -/
def modelFnF (P : Program) : Nat → Ty → KTm
  | k, T =>
  -- an array's or a slice's: its list, each element mapped to its model,
  -- or the list itself where an element is its own model (RFC 0031)
  let seq (U : Ty) (xs : KTm) : KTm :=
    match k, modelOfTy P fuel U with
    | k + 1, some M => .lam (image P T) (listMap (image P U) M (modelFnF P k U) xs)
    | _, _ => .lam (image P T) xs
  match normTy P T with
  | .param a => .var (modelFnName a)
  | .assoc I N (.param a :: _) _ => .var (modelFnName (assocName a I N))
  | .array U n => seq U (arrayList (image P U) (lenTm n) (.bound 0))
  | .slice U => seq U (seqList (image P U) (sliceRange P.usize (image P U)) (.bound 0))
  | T'@(.named n ts _) =>
    match k, P.structs.find? (·.name == n) with
    -- a struct's own model: its definition at the type arguments' logical
    -- variables, applied to the snapshot (`types.logical.model.replace`)
    | k + 1, some d@{ own := some o, .. } =>
      let args := (d.typeParams.zip ts).flatMap fun (_, U) =>
        [image P U, modelImage P U, modelFnF P k U]
      let dom := match shapeOfTy P fuel T' with
        | some s => .shapeTy s
        | none => image P T'
      .lam dom (apps (c o.fn) (args ++ [.bound 0]))
    | _, _ => structural T'
  | T' => structural T'
  where
  structural (T : Ty) : KTm :=
    -- the binder's domain is the snapshot type as a shape, so that the
    -- model reads it (`KTm.shape?`)
    let dom := match shapeOfTy P fuel T with
      | some s => .shapeTy s
      | none => image P T
    match modelOfTy P fuel T with
    | some R => .lam dom (.model (.bound 0) R)
    | none => .lam dom (.bound 0)

def modelFn (P : Program) (T : Ty) : KTm := modelFnF P fuel T

/-- A type variable's snapshot type, model type and model function, each a
type in `Type` but the function. -/
def typeVarContext (v : String) : List (String × KTy) :=
  [(v, .ty (.sort 1)), (modelName v, .ty (.sort 1)),
   (modelFnName v, .ty (.pi (.var v) (.var (modelName v))))]

/-- The fields of a struct type. -/
def fieldsOf (P : Program) : Ty → Option (List (String × Ty))
  | .tuple Us => some (Us.mapIdx fun i U => (toString i, U))
  | .named n ts is => do
    let d ← P.structs.find? (·.name == n)
    d.fieldsAt P (image P) (modelImage P) ts is
  | _ => none

def partibleTrait := "std::partial::Partible"

def partibleContext (a I : String) : List (String × KTy) :=
  if I != partibleTrait then [] else
  let p := assocName a I "Partial"
  [(p ++ "::empty", .ty (.var p)),
   (p ++ "::full", .ty (.pi (.var p) (.sort 0))),
   (p ++ "::fin", .ty (.pi (.var p) (.var a)))]

/-- The logical variables of the type parameters in scope. -/
def scopeContext (P : Program) : List (String × KTy) :=
  P.scope.flatMap fun a =>
    if a.lengthParam then
      [(a.name, .ty (c "Nat")), (a.name ++ "::fits", .ty (natLe (.var a.name) (.nat (2^P.usize - 1))))]
    else
    typeVarContext a.name ++
    (if usesPermissionIdentity P then [(identityName a.name, .ty (.sort 1))] else []) ++
    (broughtAt P a [] (.param a.name)).flatMap fun b =>
      match P.traits.find? (·.name == b.trait) with
      | some t =>
        let assocs := t.assocs.map (assocName a.name b.trait)
        assocs.flatMap typeVarContext ++ partibleContext a.name b.trait ++
          [(dictName a.name b.trait,
            .ty (t.dictTy (.var (modelName a.name)) (b.args.map (modelImage P))
              (assocs.map (.var ∘ modelName))))]
      | none => []

/-- The type of a permission record at the given indices. -/
def PermRecord.type (r : PermRecord) (indices : List KTm) : KTy :=
  .perm r.name (.ofList indices)

/-- The two erased functions a permission record's declaration gives
(`fn.erase.generated`). `Name::new<; indices>(values; fields) -> (r, is)`
consumes the permission fields and gives the record with a proof that its
snapshot holds the values. `Name::open<; indices>(r) -> (fields)` consumes
the record and gives its fields at the values of its snapshot. -/
def PermRecord.fns (r : PermRecord) : List (String × FnSig KTm KTy) :=
  let indices := r.indices.map fun e => KTm.var e.1
  let shape := r.shape indices
  let fromSnapshot := r.values.map fun e => (e.1, KTm.field (.var "r") e.1)
  [(r.name ++ "::new",
    { generic := r.indices.map fun e => (e.1, .ty e.2)
      erased := true
      needs := (r.values.map fun e => { name := e.1, ty := .ty e.2 }) ++
        r.fields.map fun e => { name := e.1, ty := e.2, perm := !(e.2 matches .ty _) }
      gives := [("r", r.type indices),
        ("is", .ty (apps (.const "Eq" [1]) [.shapeTy shape, .var "r",
          .record shape (.ofList ((r.values.map Prod.fst ++ r.snapshotProofs.map Prod.fst).map KTm.var))]))] }),
   (r.name ++ "::open",
    { generic := r.indices.map fun e => (e.1, .ty e.2)
      erased := true
      needs := [{ name := "r", ty := r.type indices, perm := true }]
      gives := r.fields.map fun e => (e.1, e.2.subst fromSnapshot) })]

/-! ## Lowering to the kernel -/

/-- The snapshot shape a binder's domain names, if it is one. -/
def KTm.shape? : KTm → Option Shape
  | .shapeTy s => some s
  | _ => none

/-- The shape of a term that names a struct or enum value, read from the
context, or for a variable the term binds, from the binder's domain
(`bound`, innermost last). A binder's domain was written under the binders
outside it, so its shape is read under the `i + 1` binders since. -/
partial def shapeOf (L : List (String × KTy)) (bound : List (Option Shape) := []) : KTm → Except String Shape
  -- the binder's shape, which may name binders outside it, moved to
  -- where the variable stands
  | .bound i =>
    match bound.reverse[i]? with
    -- A proof family binds each scalar data component at its
    -- declared type. A saved snapshot is itself such a component.
    | some (some (.scalar (.shapeTy s))) => pure (s.lift (i + 1) 0)
    | some (some s) => pure (s.lift (i + 1) 0)
    | _ => throw "a bound variable that is not a described runtime value"
  | .var x =>
    match L.lookup x with
    | some (.snap s) | some (.defined (.snap s) _) | some (.ty (.shapeTy s)) => pure s
    | _ => throw s!"{x} is not a described runtime value"
  | .field t f => do
    let .record _ fs ← shapeOf L bound t | throw s!"a field {f} of a value that is not a struct"
    let some s := fs.toList.lookup f | throw s!"no field {f}"
    -- Substituting a borrowed child's saved snapshot for a parameter
    -- leaves another projection. The logical field's declared type
    -- supplies its inner shape, just as on a named logical variable.
    let .scalar (.shapeTy inner) := s | return s
    pure inner
  | .setField t _ _ => shapeOf L bound t
  -- An array projection carries its element type at this binder depth.
  -- The kernel still checks the application, including its bounds proof.
  | .app (.app (.app (.app (.const "List.get" []) (.shapeTy s)) _) _) _ => pure s
  | .record s _ | .variant s _ _ => pure s
  | _ => throw "the type of this term is not a struct's snapshot type"

/-- The index of the variable among the binders: the names of `L` outermost
first, then `depth` binders of the term itself. -/
private def varIndex (names : List String) (depth : Nat) (x : String) : Except String Nat :=
  match names.reverse.findIdx? (· == x) with
  | some i => pure (i + depth)
  | none => throw s!"no logical variable {x} in scope"

/-- A data field has a type in Type. A proof field has a predicate over
the preceding data. Pairing the latter at universe zero retains its exact
evidence without turning a proposition into a data type. -/
private structure Component where
  proof : Bool
  dependent : Bool
  term : KTerm

private def Component.domain (f : Component) (depth : Nat) (xs : List KTerm) : KTerm :=
  kapps (RuntimeModel.shift depth f.term) (if f.dependent then xs else [])

private def Component.levels (f : Component) : List Nat := [if f.proof then 0 else 1, 1]

private def Component.more (f : Component) (xs : List KTerm) (x : KTerm) :=
  if f.dependent then xs else xs ++ [x]

private def recordType (tail : KTerm) (depth : Nat) (xs : List KTerm) : List Component → KTerm
  | [] => RuntimeModel.shift depth tail
  | f :: fs =>
    let A := f.domain depth xs
    let ys := f.more (xs.map (RuntimeModel.shift 1)) (.bound 0)
    kapps (kc "PSigma" f.levels) [A, .lam A (recordType tail (depth+1) ys fs)]

private def Component.family (f : Component) (tail : KTerm) (xs : List KTerm) (fs : List Component) :=
  let ys := f.more (xs.map (RuntimeModel.shift 1)) (.bound 0)
  ProofKernel.Term.lam (f.domain 0 xs) (recordType tail 1 ys fs)

private def recordValue (tail unit : KTerm) (xs : List KTerm) :
    List Component → List KTerm → Except String KTerm
  | [], [] => pure unit
  | f :: fs, v :: vs => do
    let rest ← recordValue tail unit (f.more xs v) fs vs
    return kapps (kc "PSigma.mk" f.levels) [f.domain 0 xs, f.family tail xs fs, v, rest]
  | _, _ => throw "runtime model: wrong constructor field arity"

private def recordField (tail : KTerm) (xs : List KTerm) (t : KTerm) (i : Nat) :
    List Component → Except String KTerm
  | [] => throw "runtime model: unknown field"
  | f :: fs =>
    let args := [f.domain 0 xs, f.family tail xs fs, t]
    let x := kapps (kc "PSigma.fst" f.levels) args
    if i == 0 then pure x
    else recordField tail (f.more xs x) (kapps (kc "PSigma.snd" f.levels) args) (i-1) fs

/-- Project inside a dependent snapshot by applying a checked
projection to the exact same preceding fields as the record type.
The lambdas also keep projections under outer binders scoped. -/
private def familyProjection (L : List (String × KTy)) (bound : List (Option Shape))
    (t : KTm) (f : String) (ty : KTm) : Except String KTm := do
  let .field owner name := t | throw "a dependent snapshot outside its owner"
  let .record _ fs ← shapeOf L bound owner | throw "a dependent snapshot outside its record"
  let args := (fs.toList.takeWhile (·.1 != name)).filterMap fun (g, s) =>
    match s with
    | .proof _ | .family _ => none
    | _ => some (KTm.field owner g)
  let mut ds := []
  let mut body := ty
  for _ in args do
    let .lam d b := body | throw "a dependent snapshot with the wrong arity"
    ds := d :: ds
    body := b
  let .shapeTy (.record ..) := body | throw "a dependent snapshot without a record type"
  let project := KTm.lam body (.field (.bound 0) f)
  return .app (apps (ds.foldl (fun b d => .lam d b) project) args) t

mutual
partial def lower (inds : List ProofKernel.Inductive) (L : List (String × KTy)) (names : List String) (bound : List (Option Shape)) :
    KTm → Except String KTerm
  | .var x => return .bound (← varIndex names bound.length x)
  | .bound i => pure (.bound i)
  | .sort u => pure (.sort u)
  | .const n us => pure (.constant n us)
  | .app f a => return .app (← lower inds L names bound f) (← lower inds L names bound a)
  | .lam d b => return .lam (← lower inds L names bound d) (← lower inds L names (bound ++ [d.shape?]) b)
  | .pi d b => return .pi (← lower inds L names bound d) (← lower inds L names (bound ++ [d.shape?]) b)
  | .letE A v b =>
    return .letE (← lower inds L names bound A) (← lower inds L names bound v) (← lower inds L names (bound ++ [A.shape?]) b)
  | .nat n => pure (.nat (toString n))
  | .field t f => do
    let shape ← shapeOf L bound t
    if let .family ty := shape then
      return ← lower inds L names bound (← familyProjection L bound t f ty)
    let .record n fs := shape | throw s!"a field {f} of a value that is not a struct"
    let some i := fs.toList.findIdx? (·.1 == f) | throw s!"no field {f}"
    let types ← components inds L names bound fs
    recordField (RuntimeModel.marker { name := n }).1 [] (← lower inds L names bound t) i types
  | .setField t f v => do
    let s ← shapeOf L bound t
    let .record _ fs := s | throw s!"a field {f} of a value that is not a struct"
    unless fs.toList.any (·.1 == f) do throw s!"no field {f}"
    let values := fs.toList.map fun e => if e.1 == f then v else .field t e.1
    lower inds L names bound (.record s (.ofList values))
  | .record s vs => do
    let .record n fs := s | throw "a struct value of a type that is not a struct"
    let types ← components inds L names bound fs
    let values ← vs.toList.mapM (lower inds L names bound)
    let (tail, unit) := RuntimeModel.marker { name := n }
    recordValue tail unit [] types values
  | .variant s v vs => do
    let .enum _ variants := s | throw "an enum value of a type that is not an enum"
    let some i := variants.toList.findIdx? (·.1 == v) | throw s!"no variant {v}"
    let payloads ← variants.toList.mapM fun e => payloadTypes inds L names bound e.2
    EnumModel.payloadValue payloads i (← vs.toList.mapM (lower inds L names bound))
  | .isBool t b =>
    return kapps (kc "Eq" [1])
      [kc "Bool", ← lower inds L names bound t, kc (if b then "Bool.true" else "Bool.false")]
  | .shapeTy s => lowerShape inds L names bound s
  | .cases s t R arms => do
    let .enum _ variants := s | throw "a case analysis of a value that is not an enum"
    let payloads ← variants.toList.mapM fun e => payloadTypes inds L names bound e.2
    let arms ← arms.toList.mapM (lower inds L names bound)
    EnumModel.cases payloads (← lower inds L names bound R) arms (← lower inds L names bound t)
  -- a tuple's model (`modelOfTy`): the tuple of its components' models,
  -- a component whose model type is its snapshot type kept as it is
  | .model t (.shapeTy s@(.record "()" fs)) => do
    let .record _ sfs ← shapeOf L bound t | throw "the model of a tuple of a value that is not a tuple"
    unless sfs.toList.length == fs.toList.length do throw "the model of a tuple with another number of components"
    let mut values := []
    for (f, r) in fs.toList.zip sfs.toList do
      let .scalar R := f.2 | throw "a tuple model component that is not a type"
      let field := KTm.field t f.1
      values := values ++ [if (← lowerShape inds L names bound r.2) == (← lower inds L names bound R)
        then field else .model field R]
    lower inds L names bound (.record s (.ofList values))
  | .model t R => do
    let x ← lowered inds L names bound (← shapeOf L bound t)
    EnumModel.modelTerm inds x (← lower inds L names bound t) (← lower inds L names bound R)
  | .unrepresented what => throw s!"{what} is not represented in the kernel logic"
  | .hole _ => throw "a proof is left to find"
  | .now _ x => throw s!"the value of {x} here is left to fill in"
private partial def components (inds : List ProofKernel.Inductive) (L : List (String × KTy))
    (names : List String) (bound : List (Option Shape)) (fs : Fields) : Except String (List Component) :=
  fs.toList.mapM fun (_, s) => do
    match s with
    | .proof p => return ⟨true, true, ← lower inds L names bound p⟩
    | .family p => return ⟨false, true, ← lower inds L names bound p⟩
    | _ => return ⟨false, false, ← lowerShape inds L names bound s⟩
partial def lowerShape (inds : List ProofKernel.Inductive) (L : List (String × KTy)) (names : List String) (bound : List (Option Shape)) :
    Shape → Except String KTerm
  | .proof _ => throw "a proof field outside its record"
  | .family _ => throw "a dependent snapshot outside its record"
  | .scalar A => lower inds L names bound A
  | .record n fs => do
    let types ← components inds L names bound fs
    pure (recordType (RuntimeModel.marker { name := n }).1 0 [] types)
  | .enum _ variants => do
    let payloads ← variants.toList.mapM fun e => payloadTypes inds L names bound e.2
    pure (EnumModel.payloadType payloads)
/-- A shape with its kernel types, for `EnumModel.modelTerm`. -/
partial def lowered (inds : List ProofKernel.Inductive) (L : List (String × KTy)) (names : List String) (bound : List (Option Shape)) :
    Shape → Except String EnumModel.Lowered
  | .proof _ => throw "a proof field has no independent data model"
  | .family _ => throw "a dependent snapshot has no independent data model"
  -- Substituting a structural type for a generic parameter leaves its
  -- snapshot type in the parameter's scalar slot. Recover the structure
  -- before mapping the fields to their models.
  | .scalar (.shapeTy s) => lowered inds L names bound s
  | s@(.scalar (.app (.app (.const "PSigma" [1, 0]) (.app (.const "List" []) e)) range)) => do
    return .sequence (← lowerShape inds L names bound s) (← lowered inds L names bound (.scalar e))
      (← lower inds L names bound range)
  | s@(.scalar A) => do
    let modelOf ← match A with
      | .var x => if names.contains (modelFnName x) then some <$> lower inds L names bound (.var (modelFnName x)) else pure none
      | _ => pure none
    return .scalar (← lowerShape inds L names bound s) modelOf
  | s@(.record n fs) => do
    let fields ← fs.toList.mapM fun e => lowered inds L names bound e.2
    return .record (← lowerShape inds L names bound s) fields (RuntimeModel.marker { name := n }).1
  | s@(.enum _ vs) => do
    let variants ← vs.toList.mapM fun e => match e.2 with
      | .record _ fs => fs.toList.mapM fun f => lowered inds L names bound f.2
      | _ => throw "a payload that is not a record"
    return .enum (← lowerShape inds L names bound s) variants
/-- The types of a payload's components. -/
partial def payloadTypes (inds : List ProofKernel.Inductive) (L : List (String × KTy)) (names : List String) (bound : List (Option Shape)) :
    Shape → Except String (List KTerm)
  | .record _ fs => fs.toList.mapM fun e => lowerShape inds L names bound e.2
  | _ => throw "a payload that is not a record"
end

def lowerTy (inds : List ProofKernel.Inductive) (L : List (String × KTy)) (names : List String) (bound : List (Option Shape)) :
    KTy → Except String KTerm
  | .ty A => lower inds L names bound A
  | .snap s => lowerShape inds L names bound s
  | .perm n _ => throw s!"the permission type {n} is not a type of the kernel"
  | .root _ => throw "a root permission type is not a type of the kernel"
  | .held _ => throw "an opaque entry's type is not a type of the kernel"
  | .none => throw "a type that is not represented in the kernel logic"
  | .defined A _ => lowerTy inds L names bound A

/-- A telescope entry: a domain, and the value of a defined variable. -/
abbrev Entry := KTerm × Option KTerm

/-- The closed term binding the telescope around `t`: a `fun` for each
variable, a `let` for each defined one. -/
def closeLam (es : List Entry) (t : KTerm) : KTerm :=
  es.foldr (fun (A, v) b => match v with
    | some v => .letE A v b
    | none => .lam A b) t

/-- The closed type binding the telescope around `T`: a `Pi` for each
variable, a `let` for each defined one. -/
def closePi (es : List Entry) (T : KTerm) : KTerm :=
  es.foldr (fun (A, v) b => match v with
    | some v => .letE A v b
    | none => .pi A b) T

/-- The context as a telescope: the names bound, outermost first, and the
type of each under those before it, with a defined variable's value where
it lowers. A variable of a permission type or of
an unrepresented type is not bound, so a term that mentions it is
rejected. -/
def telescope (inds : List ProofKernel.Inductive) (L : List (String × KTy)) : List String × List Entry :=
  L.foldl (fun (names, types) (x, A) =>
    let value : Option KTerm := match A with
      | .defined _ v => (lower inds L names [] v).toOption
      | _ => none
    match lowerTy inds L names [] A, A, value with
    | .ok T, .defined _ _, some v => (names ++ [x], types ++ [(T, some v)])
    | .ok T, _, _ => (names ++ [x], types ++ [(T, none)])
    | .error _, _, _ => (names, types)) ([], [])

/-- `L |- t : A`, by the kernel. -/
def check (P : Program) (L : List (String × KTy)) (t : KTm) (A : KTy) : Except String Unit := do
  let L := scopeContext P ++ L
  let (names, types) := telescope P.inductives L
  let term ← lower P.inductives L names [] t
  let type ← lowerTy P.inductives L names [] A
  ProofKernel.check P.env
    { inductives := P.inductives, definitions := P.definitions, reserved := P.reserved
      term := closeLam types term
      type := closePi types type }

/-- `t` with its free variables at or above `cutoff` raised by `n`. -/
def shiftFrom (n cutoff : Nat) (t : KTerm) : KTerm :=
  let rec go (depth : Nat) : KTerm → KTerm
    | .bound i => .bound (if i < depth then i else i + n)
    | .app f a => .app (go depth f) (go depth a)
    | .lam d b => .lam (go depth d) (go (depth + 1) b)
    | .pi d b => .pi (go depth d) (go (depth + 1) b)
    | .letE d v b => .letE (go depth d) (go depth v) (go (depth + 1) b)
    | t => t
  go cutoff t

/-- The type the kernel infers for `t` under the telescope, as a term under
it. The type inferred for the closed term binds each variable by a `Pi`,
and a defined one by a `let` or not at all (its value put in its place):
a type that does not bind a defined variable is weakened past it. -/
def inferUnder (P : Program) (types : List Entry) (t : KTerm) : Except String KTerm := do
  let mut type ← ProofKernel.infer P.env P.definitions (closeLam types t) P.inductives P.reserved
  let mut missing : List Bool := []
  for (_, v) in types do
    match v, type with
    | none, .pi _ body => type := body; missing := missing ++ [false]
    | some _, .letE _ _ body => type := body; missing := missing ++ [false]
    | some _, _ => missing := missing ++ [true]
    | none, _ => throw "the inferred telescope differs"
  let mut inner := 0
  for m in missing.reverse do
    if m then type := shiftFrom 1 inner type
    inner := inner + 1
  pure type

/-- Two terms under the telescope are equal for the kernel: `a` is given
its inferred type, and `Eq.refl a` is checked at `a = b`. -/
def sameTerm (P : Program) (types : List Entry) (a b : KTerm) : Except String Unit := do
  if a == b then return
  let A ← inferUnder P types a
  let .sort u ← inferUnder P types A | throw "the type of an index is not in a universe"
  ProofKernel.check P.env
    { inductives := P.inductives, definitions := P.definitions, reserved := P.reserved
      term := closeLam types (kapps (kc "Eq.refl" [u]) [A, a])
      type := closePi types (kapps (kc "Eq" [u]) [A, a, b]) }

/-- Two logical types are equal (`core.check.call`, `core.check.step`):
permission types of one name whose indices the kernel converts pairwise,
and other types where the kernel converts one to the other. An equality
that needs a proof is a `cast` step, not this. -/
def convertible (P : Program) (L : List (String × KTy)) (A B : KTy) : Except String Unit := do
  let L := scopeContext P ++ L
  let (names, types) := telescope P.inductives L
  match A, B with
  | .perm n is, .perm m js =>
    unless n == m do throw "permission types of different names"
    let is ← is.toList.mapM (lower P.inductives L names [])
    let js ← js.toList.mapM (lower P.inductives L names [])
    unless is.length == js.length do throw "permission types with different numbers of indices"
    for (i, j) in is.zip js do sameTerm P types i j
  | .root r, .root r' => unless r == r' do throw "different root permission types"
  | .held m, .held m' => sameTerm P types (← lower P.inductives L names [] m) (← lower P.inductives L names [] m')
  | _, _ =>
    let a ← lowerTy P.inductives L names [] A
    let b ← lowerTy P.inductives L names [] B
    ProofKernel.check P.env
      { inductives := P.inductives, definitions := P.definitions, reserved := P.reserved
        term := closeLam types (.lam a (.bound 0))
        type := closePi types (.pi a (RuntimeModel.shift 1 b)) }

def accepted : Except String Unit → Bool
  | .ok _ => true
  | .error _ => false

/-! ## The logic, the declarations and their deciders -/

def isFinal (x : String) : Bool := x.startsWith (finalName "")

/-- An array's or a slice's snapshot parts: the elements' snapshot type
`E`, what its proof states of its list `R`, the same as a predicate of the
list's length, and an array's length. -/
def seqParts (P : Program) : Ty → Option (KTm × KTm × KTm × Option KTm)
  | .array U n =>
    let E := image P U
    some (E, arrayRange E (lenTm n), .lam (c "Nat") (eq (c "Nat") (.bound 0) (lenTm n)), some (lenTm n))
  | .slice U =>
    let E := image P U
    some (E, sliceRange P.usize E, c (fitsName P.usize false), none)
  | _ => none

/-- The part of a value at a field or a payload (`Logic.part`): a field of
a struct value is that value's. -/
def partOf : KTm → RProj KTm → KTm
  | .record (.record _ fs) vs, .field f =>
    match (fs.toList.zip vs.toList).find? (·.1.1 == f) with
    | some e => e.2
    | none => .unrepresented s!"no field {f}"
  | t, .field f => .field t f
  | _, .elem _ | _, .range _ _ => .unrepresented "an element of a sequence, read by elem"
  | .variant (.enum _ variants) v ys, .payload w =>
    match variants.toList.lookup v with
    | some ps => if v == w then .record ps ys else .unrepresented "the payload of another variant"
    | none => .unrepresented "the payload of a variant"
  | _, .payload _ => .unrepresented "the payload of a value whose variant no case has bound"
  | _, .any => .unrepresented "the payload of a trait value"

/-- `usize`'s largest value. -/
def Program.usizeMax (P : Program) : Nat := 2 ^ P.usize - 1

/-- Restore the borrowed range at its original offset. The proof
that the parent keeps its extent holds for any replacement list. -/
def splice (E R L t lo hi xs : KTm) : KTm :=
  let l := seqList E R t
  seqMk E R (apps (c "List.splice") [E,l,lo,hi,xs])
    (apps (c "List.splice_keeps") [E,L,l,lo,hi,xs,seqProof E R t])

def elementOf (P : Program) (T : Ty) (t i h : KTm) : KTm :=
    match seqParts P T with
    | some (E, R, _, n) =>
      let l := seqList E R t
      -- an array's bound is its type's length, which its proof equates
      -- with its list's
      let h := match n with
        | some n => apps (c "List.index_lt") [E, l, i, n, h, seqProof E R t]
        | none => h
      apps (c "List.get") [E, l, i, h]
    | none => .unrepresented "an element of a value that is not an array or a slice"

-- an enum's or union's variant: `cases` of `t` into `Bool`, `true` at
-- `V` and `false` elsewhere, is `true`
def variantTag (P : Program) (T : Ty) (t : KTm) (v : String) : KTy :=
    match T, shapeOfTy P fuel T with
    | .bool, _ => .ty (.isBool t (v == "true"))
    | _, some (.enum n vs) =>
      let arms := vs.toList.map fun (w, p) =>
        let comps := match p with
          | .record _ fs => fs.toList.map (fun (e : String × Shape) => e.2)
          | _ => []
        comps.foldr (fun s body => .lam (.shapeTy s) body)
          (c (if w == v then "Bool.true" else "Bool.false"))
      .ty (apps (.const "Eq" [1])
        [c "Bool", .cases (.enum n vs) t (c "Bool") (.ofList arms), c "Bool.true"])
    | _, _ => .none

def variantEvidence (P : Program) (T : Ty) (t : KTm) (v : String) (ys : List KTm) : KTy :=
    match T, shapeOfTy P fuel T with
    | .bool, _ => .ty (.isBool t (v == "true"))
    | _, some (.enum n vs) =>
      .ty (apps (.const "Eq" [1]) [.shapeTy (.enum n vs), t, .variant (.enum n vs) v (.ofList ys)])
    | _, _ => .none

/-- Compute each leaf obligation for a designated pair. Input tags are
independent of the borrowed snapshot. The result equations mention the
corresponding fields of that snapshot at precisely the same positions. -/
def viewFields (P : Program) : Nat → Ty → Ty → KTm → KTm → Option (KTm × KTm)
  | 0, _, _, _, _ => none
  | fuel+1, a, b, s, v => do
    match a, b with
    | .named "std::partial::Slot" _ _, _ =>
      let .ty tag := variantTag P a s "Full" | none
      let .ty eqn := variantEvidence P a s "Full" [v] | none
      return (tag,eqn)
    | .array x n, .array y _ =>
      let i := KTm.bound 1
      let h := KTm.bound 0
      let (tag,eqn) ← viewFields P fuel x y (elementOf P a (s.lift 2 0) i h) (elementOf P b (v.lift 2 0) i h)
      let all := fun p => KTm.pi (c "Nat") (.pi (natLt (.bound 0) (lenTm n)) p)
      return (all tag, all eqn)
    | _, _ =>
      if let .named .. := b then
        guard (normTy P (.assoc partibleTrait "Partial" [b] []) == a)
      let xs ← fieldsOf P a
      let ys ← fieldsOf P b
      let facts ← (xs.zip ys).mapM fun ((f,x),(_,y)) =>
        viewFields P fuel x y (.field s f) (.field v f)
      let every := fun (ts : List KTm) => match ts with
        | [] => c "True"
        | t::rest => rest.foldl andProp t
      return (every (facts.map Prod.fst), every (facts.map Prod.snd))

/-- A generic contract sees an opaque fullness predicate. Forwarding
the bound carries the caller's predicate. At a concrete call, specialize
it to the same tags required by a structural loan. The second component
of viewFields is immaterial here and is never put in the contract. -/
def fullPredicate (P : Program) (T : Ty) : Option KTm := do
  let .assoc I "Partial" [b] [] := T | none
  guard (I == partibleTrait)
  let a := normTy P T
  if let .param t := b then
    if a == T then return .var (assocName t I "Partial" ++ "::full")
  let (tags, _) ← viewFields P 64 a b (.bound 0) (c "Unit.unit")
  return .lam (image P a) tags

/-- What a type variable `v` instantiated at `T` replaces: its snapshot
type, model type and model function. -/
def typeVarTerms (P : Program) (image : Ty → KTm) (v : String) (T : Ty) : List (String × KTm) :=
  [(v, image T), (modelName v, modelImage P T), (modelFnName v, modelFn P T)] ++
  ((fullPredicate P T).map fun f => (v ++ "::full", f)).toList ++
  (if usesPermissionIdentity P then
    [(identityName v, (permissionIdentity T).getD (.unrepresented "a permission type argument"))]
   else [])

/-- Type arguments as terms for every logical variable of the type
parameters `params`: snapshot types, model types and model functions,
dictionaries. -/
def typeModelTerms (P : Program) (image : Ty → KTm) (types : List (String × Ty))
    (params : List TyParam) : List (String × KTm) :=
  typeTermsWith P (typeVarTerms P image) types params

def logic (P : Program) : Logic KTm KTy where
  var := .var
  hasType L t A := accepted (check P L t A) = true
  snap T :=
    match shapeOfTy P fuel T with
    | some s => .snap s
    | none => .none
  isPerm
    | .perm _ _ | .root _ | .held _ => true
    | _ => false
  isAbort
    | .root .abort => true
    | _ => false
  isLinear
    | .perm n _ =>
      match P.records.find? (·.name == n) with
      | some r => r.linear
      | none => (P.perms.lookup n).getD true
    -- an opaque entry may be a linear permission (`core.entry.held`)
    | .held _ => true
    | _ => false
  anyLT T := anyLT (image P) (normTy P T)
  permSnap
    | .perm n is => .snap (P.permissionShape n is)
    | .root _ => .snap (.scalar unitTy)
    | .held m => .ty m
    | _ => .none
  borrowedField A t field := do
    let .perm n is := A | none
    let r ← P.records.find? (·.name == n)
    let d ← r.fields.lookup field
    let .perm child js := d | none
    guard (is.toList.length == r.indices.length)
    -- An earlier proof or owned field is not in scope on a shared
    -- read. Never resolve a free field name against the caller.
    guard (!d.anyVar (fun x => r.fields.any (·.1 == x)))
    let σ := (r.indices.map Prod.fst).zip is.toList ++
      r.values.map fun e => (e.1, KTm.field t e.1)
    if child == "Deed" then
      guard (!P.records.any (·.name == "Deed"))
      return (d.subst σ, c "PUnit.unit" [1])
    -- The child's saved state can stand for its current state exactly
    -- when the parent also owns the equation. A similar-looking scalar
    -- field or a proof about another child cannot witness this loan.
    let inner ← P.records.find? (·.name == child)
    guard (js.toList.length == inner.indices.length)
    let shape := KTm.shapeTy (inner.shape js.toList)
    let (saved, _) ← r.values.find? fun (x, ty) =>
      ty == shape && r.fields.any (·.2 == .ty (eq shape (.var field) (.var x)))
    pure (d.subst σ, KTm.field t saved)
  subst σ A := A.subst (typeModelTerms P (image P) σ.types σ.params ++ σ.terms)
  substTm σ t := t.subst (typeModelTerms P (image P) σ.types σ.params ++ σ.terms)
  mentionsFinal A := A.anyVar isFinal
  occurs x A := A.anyVar (· == x)
  occursTm x t := t.anyVar (· == x)
  typeVarContext v bounds := scopeContext { P with scope := [{ name := v, bounds }] }
  conv L _ A B := accepted (convertible P L A B) = true
  convTy _ _ T U := normTy P T == normTy P U
  const
    | .int v w s _ => intConst v w s
    | .bool b => c (if b then "Bool.true" else "Bool.false")
    | .char n => .nat n
    | .unit => c "PUnit.unit" [1]
    | .str _ => .unrepresented "a string"
  fnAddr _ := .unrepresented "a function pointer"
  part := partOf
  withPart
    | _, t, .field f, g => .setField t f (g (partOf t (.field f)))
    | T, t, .elem i, g =>
      match seqParts P T with
      | some (E, R, L, _) =>
        let l := seqList E R t
        let f := .lam E (g (.bound 0))
        seqMk E R (apps (c "List.modify") [E, l, i, f])
          (apps (c "List.modify_keeps") [E, L, l, i, f, seqProof E R t])
      | none => .unrepresented "an element of a value that is not an array or a slice"
    | T, t, .range lo hi, g =>
      match seqParts P T with
      | some (E, R, L, _) =>
        let xs := seqList E (sliceRange P.usize E) (g (partOf t (.range lo hi)))
        splice E R L t lo hi xs
      | none => .unrepresented "a range of a value that is not an array or a slice"
    | _, t@(.variant (.enum name variants) v _), .payload w, g =>
      match variants.toList.lookup v with
      | some (.record _ fields) =>
        if v == w then
          let updated := g (partOf t (.payload w))
          .variant (.enum name variants) v
            (.ofList (fields.toList.map fun f => .field updated f.1))
        else .unrepresented "the payload of another variant"
      | _ => .unrepresented "the payload of a variant"
    | _, _, _, _ => .unrepresented "a range or a variant with a part replaced"
  len
    | T@(.slice _), t =>
      match seqParts P T with
      | some (E, R, _, _) =>
        let (domain, range) := intParts P.usize false
        apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, listLen E (seqList E R t), seqProof E R t]
      | none => .unrepresented "the length of text"
    | _, _ => .unrepresented "the length of text"
  count T t :=
    match seqParts P T with
    | some (E, R, _, _) => listLen E (seqList E R t)
    | none => .unrepresented "the length of text"
  lengthValue
    | .lit n => intConst n P.usize false
    | .param x =>
      let (domain, range) := intParts P.usize false
      apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, .var x, .var (x ++ "::fits")]
  lenOf
    | .lit n => .nat n
    | .param n => .var n
  literalBound i n := apps (c "Nat.ble.sound")
    [.nat (i+1), .nat n, apps (c "Eq.refl" [1]) [c "Bool", c "Bool.true"]]
  elem := elementOf P
  range T t lo hi f :=
    match seqParts P T with
    | some (E, R, _, _) =>
      let l := seqList E R t
      let sub := apps (c "List.drop") [E, lo, apps (c "List.take") [E, hi, l]]
      -- the range is at most `hi` long, and `hi` fits `usize`
      seqMk E (sliceRange P.usize E) sub
        (apps (c "Nat.le_trans") [listLen E sub, hi, .nat P.usizeMax, apps (c "List.range_le") [E, lo, hi, l], f])
    | none => .unrepresented "a range of a value that is not an array or a slice"
  indexFits w t :=
    let (domain, range) := intParts w false
    let fits := apps (c "PSigma.snd" [1, 0]) [embed domain, embed range, t]
    if w == P.usize then fits
    else
      let max := 2 ^ w - 1
      apps (c "Nat.le_trans") [apps (c "PSigma.fst" [1, 0]) [embed domain, embed range, t], .nat max, .nat P.usizeMax,
        fits, embed (numeralLe max P.usizeMax)]
  struct T fs :=
    match shapeOfTy P fuel T with
    | some (.record n shape) =>
      .record (.record n shape) (.ofList (shape.toList.map fun e =>
        (fs.lookup e.1).getD (.unrepresented s!"the missing field {e.1}")))
    | _ => .unrepresented "a struct value"
  variant T v ys :=
    match T, shapeOfTy P fuel T with
    | .bool, _ => c (if v == "true" then "Bool.true" else "Bool.false")
    | _, some (.enum n vs) => .variant (.enum n vs) v (.ofList ys)
    | _, _ => .unrepresented "an enum value"
  tuple T ts :=
    match shapeOfTy P fuel T with
    | some (.record n shape) =>
      if shape.toList.length == ts.length then
        .record (.record n shape) (.ofList ts)
      else .unrepresented "a tuple value of another length"
    | _ => .unrepresented "a tuple value"
  array U ts :=
    let E := image P U
    let n := .nat ts.length
    -- the kernel computes the length of the list it is given
    seqMk E (arrayRange E n) (ts.foldr (fun x r => apps (c "List.Cons") [E, x, r]) (.app (c "List.Nil") E))
      (refl (c "Nat") n)
  repeated U t n :=
    let E := image P U
    seqMk E (arrayRange E n) (apps (c "List.replicate") [E, n, t])
      (apps (c "List.length_replicate") [E, n, t])
  isVariant := variantTag P
  variantEq := variantEvidence P
  falseProp := .ty (c "False")
  primValue := primValue
  defined := .defined
  indexModel w t := apps (c "PSigma.fst" [1, 0]) [embed (intParts w false).1, embed (intParts w false).2, t]
  inBounds i n := .ty (natLt i n)
  rangeIn lo hi n := .ty (andProp (natLe lo hi) (natLe hi n))
  ne i j := .ty (notProp (eq (c "Nat") i j))
  outside i lo hi := .ty (apps (c "Or") [natLt i lo, natLe hi i])
  rangesApart lo1 hi1 lo2 hi2 := .ty (apps (c "Or") [natLe hi1 lo2, natLe hi2 lo1])

/-- The program inside the body of a trait value type with these binders:
each binder a type parameter so bounded (`gen.any.class`), the names of
enclosing binders one level further out. -/
def Program.inAny (P : Program) (bs : List (List (String × List Ty) × Bool)) : Program :=
  { P with scope := P.scope.map (fun p => { p with name := anyBinderIn p.name }) ++
      bs.mapIdx fun i (bounds, maybeLinear) =>
        { name := anyBinder 0 i, bounds := bounds.map fun (I, args) => { trait := I, args }, maybeLinear } }

/-- A value of the type may be copied (`core.check.copy`): a primitive, a
pointer or a function pointer; a tuple or array of Copy types; a type
parameter bounded `Copy` (`core.check.generic`); or a struct or enum
declared `Copy` whose fields or payloads, at its arguments, are Copy
(`types.class.copy`); a proof or logical value, which holds nothing. A
permission is not. `fuel` only bounds a malformed program, as in
`isPlainF`. -/
def isCopyF (P : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t =>
    match normTy P t with
    | .bool | .int _ _ _ | .char | .float _ | .ptr _ | .fnPtr .. | .externFn .. => true
    | .tuple ts => ts.all (isCopyF P n)
    | .array e _ => isCopyF P n e
    | .any bs _ body => isCopyF (P.inAny bs) n body
    | .logical (.perm ..) => false
    | .logical _ => true
    | .param x => (P.scope.find? (·.name == x)).any (·.copy)
    | .named nm args _ =>
      match P.structs.find? (·.name == nm), P.enums.find? (·.name == nm) with
      | some d, _ =>
        let σ := (d.typeParams.map (·.name)).zip args
        d.copy && d.fields.all fun f => isCopyF P n (f.2.subst σ id id)
      | none, some d =>
        let σ := (d.typeParams.map (·.name)).zip args
        d.copy && d.variants.all fun v => v.2.all fun u => isCopyF P n (u.subst σ id id)
      | none, none => false
    | _ => false

def isCopy (P : Program) (t : Ty) : Bool := isCopyF P 64 t

/-- A value of the type may be discarded with no action (`core.ctx`'s
*plain*): a primitive, a pointer, a function pointer, a proof or a logical
value, or a struct, enum, tuple or array of plain types, a struct or enum
being plain only where its declaration says it has no cleanup and holds no
permission. A type parameter is plain only when bounded `Copy`, since a Copy
type has no cleanup and holds no permission (`types.class.copy`). A runtime
type does not contain itself, so `fuel` only bounds a malformed program. -/
def isPlainF (P : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t =>
    match normTy P t with
    | .bool | .int _ _ _ | .char | .float _ | .ptr _ | .fnPtr .. | .externFn .. | .never => true
    | .tuple ts => ts.all (isPlainF P n)
    | .array e _ => isPlainF P n e
    | .any bs _ body => isPlainF (P.inAny bs) n body
    | .logical (.perm ..) => false
    | .logical _ => true
    | .param x => (P.scope.find? (·.name == x)).any (·.copy)
    | .named nm args _ =>
      match P.structs.find? (·.name == nm), P.enums.find? (·.name == nm) with
      | some d, _ =>
        let σ := (d.typeParams.map (·.name)).zip args
        d.plain && d.fields.all fun f => isPlainF P n (f.2.subst σ id id)
      | none, some d =>
        let σ := (d.typeParams.map (·.name)).zip args
        d.plain && d.variants.all fun v => v.2.all fun u => isPlainF P n (u.subst σ id id)
      | none, none => false
    | _ => false

def isPlain (P : Program) (t : Ty) : Bool := isPlainF P 64 t

/-- A value of the type may be discarded (`types.class.discard`): nothing
in it is declared `!Discard`, is a linear permission, or is a type
parameter marked `?Discard`. A type with a `Drop` implementation is
`Discard` whatever its fields are (`values.drop.discharges`): its `drop`
consumes them. -/
def isDiscardF (P : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t =>
    match normTy P t with
    | .tuple ts => ts.all (isDiscardF P n)
    | .array e _ => isDiscardF P n e
    | .any bs _ body => isDiscardF (P.inAny bs) n body
    | .logical (.perm k _) =>
      !(match P.records.find? (·.name == k) with
        | some r => r.linear
        | none => (P.perms.lookup k).getD true)
    | .param x => (P.scope.find? (·.name == x)).any (!·.maybeLinear)
    | .named nm args _ =>
      match P.structs.find? (·.name == nm), P.enums.find? (·.name == nm) with
      | some d, _ =>
        let σ := (d.typeParams.map (·.name)).zip args
        !d.linear && (d.drop.isSome || d.fields.all fun f => isDiscardF P n (f.2.subst σ id id))
      -- a union is dropped only where its variant is known
      -- (`values.drop.union`): implicitly, only when it is plain
      | none, some d =>
        let σ := (d.typeParams.map (·.name)).zip args
        if d.union then d.plain && d.variants.all fun v => v.2.all fun u => isPlainF P n (u.subst σ id id)
        else d.drop.isSome || d.variants.all fun v => v.2.all fun u => isDiscardF P n (u.subst σ id id)
      | none, none => false
    | _ => true

/-- `core.ctx.drop`: a `drop` exists for the type: a type parameter of the
function being checked that is not marked `?Discard`, or a type that may
be discarded and is not plain (one that implements `Drop` or holds one). -/
def isDroppable (P : Program) : Ty → Bool
  | .param n => (P.scope.find? (·.name == n)).any (!·.maybeLinear)
  | t => isDiscardF P 64 t && !isPlain P t

def emptyCase (P : Program) : Ty → Option String
  | .named name args [] => do
    let d ← P.enums.find? (·.name == name)
    guard (d.union && d.plain && d.drop.isNone && args.length == d.typeParams.length)
    let [(empty, []), (full, [_])] := d.variants | none
    guard (empty != full)
    pure empty
  | _ => none

/-- Check a quantified fact at the exact current snapshot. Each
dimension contributes an index and a proof of its own bound. Build the
projections from the outside in and the binders in the opposite order.
Work depends on nesting depth, independently of the capacities. -/
def emptyArray (P : Program) (L : List (String × KTy)) (T : Ty) (t : KTm) : Bool := Id.run do
  let mut dims : List (Ty × Len) := []
  let mut leaf := T
  for _ in [:63] do
    let .array elem n := leaf | break
    dims := (leaf, n) :: dims
    leaf := elem
  if dims.isEmpty then return false
  let some empty := emptyCase P leaf | return false
  let K := logic P
  let mut entry := t
  for ((ty, _), i) in dims.zipIdx.reverse do
    entry := K.elem ty entry (.bound (2*i + 1)) (.bound (2*i))
  let .ty tag := K.isVariant leaf entry empty | return false
  let goal := KTy.ty (dims.foldl (fun body (_, n) =>
    .pi (c "Nat") (.pi (natLt (.bound 0) (lenTm n)) body)) tag)
  return L.any fun (_, a) => a == goal || accepted (convertible P L a goal)

/-- A Partible implementation is checked by companionPair, so this
snapshot has only empty slots, recursively. A type merely resembling
a companion cannot enter this rule. -/
def partialEmpty (P : Program) (a : Ty) : Option KTm := do
  let .assoc I N [.param t] [] := a | none
  guard (I == partibleTrait && N == "Partial" && implementsTy P (.param t) I)
  let some tr := P.traits.find? (·.name == I) | none
  guard (tr.assocs == [N] && tr.params.isEmpty && tr.indices.isEmpty)
  return .var (assocName t I N ++ "::empty")

/-- Only a checked abstract empty companion, the nullary case of a union without independent cleanup, and
arrays of those exact constructions. Rebuilding the term is bounded by
the type's depth and independent of the array's length. -/
def emptySnapshot (P : Program) : Nat → Ty → Option KTm
  | 0, _ => none
  | _ + 1, t@(.assoc ..) => partialEmpty P t
  | depth + 1, .array elem n => do
    let t ← emptySnapshot P depth elem
    pure ((logic P).repeated elem t (lenTm n))
  | _ + 1, t@(.named _ _ []) => do
    let empty ← emptyCase P t
    let some (.enum nm vs) := shapeOfTy P fuel t | none
    pure (.variant (.enum nm vs) empty .nil)
  | _, _ => none

/-- A struct type declared `!Discard`. -/
def isLinearStruct (P : Program) : Ty → Bool
  | .named nm _ _ => (P.structs.find? (·.name == nm)).any (·.linear)
  | _ => false

/-- Every signature of the program: its functions, the trusted erased
functions, the functions permission records declare, and the erased
functions with bodies. -/
def Program.sigs (P : Program) : List (String × FnSig KTm KTy) :=
  P.fns ++ P.trusted ++ P.records.flatMap PermRecord.fns ++ P.erasedFns.map fun e => (e.1, e.2.1)

/-- A value of the type exists only in checking (`fn.erase.body`). -/
partial def isErasable (P : Program) : Ty → Bool
  | .logical _ | .tuple [] => true
  | .named n _ _ =>
    match P.structs.find? (·.name == n) with
    | some d => d.fields.all fun f => isErasable P f.2
    | none => false
  | _ => false

def isRoot (_ : Program) : KTy → Bool
  | .root _ => true
  | _ => false

/-- A type with no type parameter and no associated type left: what an
entry over it is is known (`core.entry.held`). -/
partial def tyKnown : Ty → Bool
  | .param _ | .assoc .. => false
  | .ptr T | .slice T | .array T _ => tyKnown T
  | .tuple Ts | .named _ Ts _ => Ts.all tyKnown
  | .fnPtr _ Ts R | .externFn Ts R => (R :: Ts).all tyKnown
  | _ => true

/-- `core.entry.held`: a `needs` entry over the runtime type `T`, of type
`held m` with `m` the model type of `T`, once `T` is replaced: a
permission where `T` is a permission type, a logical value of the model
type where `T` is known, and still opaque otherwise. -/
def heldEntry (T : Ty) (n : NeedsParam KTy) : NeedsParam KTy × Option Ty :=
  match T, n.ty with
  | .logical A, _ => if A matches .perm .. | .root _ then ({ n with ty := A, perm := true }, none)
    else ({ n with ty := A, perm := false }, none)
  | T, .held m => if tyKnown T then ({ n with ty := .ty m, perm := false }, none)
    else ({ n with perm := true }, some T)
  | T, _ => (n, some T)

/-- `sig` at a call's type arguments `types`, with each entry over a type
not yet known settled where that type now is (`core.entry.held`); the call's
substitution replaces the rest. -/
def settleSig (P : Program) (sig : FnSig KTm KTy) (types : List Ty) : FnSig KTm KTy :=
  let types := (sig.typeParams.map (·.name)).zip types
  let σ := typeModelTerms P (image P) types sig.typeParams
  let ty (T : Ty) : Ty := normTy P (T.subst types (KTm.subst σ) (KTy.subst σ))
  let needs := sig.needs.map fun n =>
    match sig.held.lookup n.name with
    | some T =>
      let (n, T) := heldEntry (ty T) n
      (n, T.map (n.name, ·))
    | none => (n, none)
  { sig with needs := needs.map (·.1), held := needs.filterMap (·.2) }

/-- A signature with type parameters replaced by types, and the logical
variables of those parameters (their snapshot types and dictionaries) by
terms, as in `StructDecl.fieldsAt`. An entry over a type not yet known is
settled where the type now is (`core.entry.held`). -/
def substSig (P : Program) (types : List (String × Ty)) (params : List TyParam)
    (sig : FnSig KTm KTy) (indices : List (String × KTm) := []) : FnSig KTm KTy :=
  let σ := typeModelTerms P (image P) types params ++ indices
  let ty (T : Ty) : Ty := normTy P (T.subst types (KTm.subst σ) (KTy.subst σ))
  let lt (A : KTy) : KTy := A.subst σ
  let needs := sig.needs.map fun n =>
    let n := { n with ty := lt n.ty, after := n.after.map lt }
    match sig.held.lookup n.name with
    | some T =>
      let (n, T) := heldEntry (ty T) n
      (n, T.map (n.name, ·))
    | none => (n, none)
  { sig with
    generic := sig.generic.map fun e => (e.1, lt e.2)
    params := sig.params.map fun q => (q.1, q.2.1, ty q.2.2)
    needs := needs.map (·.1)
    held := needs.filterMap (·.2)
    ret := match sig.ret with
      | .owned T => .owned (ty T)
      | .places cs => .places (cs.map fun c => (c.1, ty c.2))
    gives := sig.gives.map fun e => (e.1, lt e.2) }

/-- The signature of `I::m` for a full trait application, receiver first,
at the trait's indices `idx`: the member's declaration with `Self`, the
trait's parameters and its indices replaced. The receiver implements `I` at
those indices: a type parameter by its bound, a concrete type by its unique
implementation, whose index constraints hold and which names a function for
`m` (`core.check.trait`). -/
def memberSig (P : Program) (I : String) (ts : List Ty) (m : String) (idx : List KTm := []) :
    Option (FnSig KTm KTy) := do
  let t ← P.traits.find? (·.name == I)
  let recv :: args := ts.map (normTy P) | none
  guard (args.length == t.params.length && idx.length == t.indices.length)
  let sig ← t.members.lookup m
  match recv with
  | .param _ => guard (implementsTy P recv I args (some idx))
  | _ =>
    let (i, _) ← implAt P recv I args (some idx)
    guard ((i.members.lookup m).isSome || (t.defaults.lookup m).isSome)
  some (substSig P (("Self", recv) :: t.params.zip args) (t.lead) sig
    ((t.indices.map (·.1)).zip idx))

/-- What a type holds inline (`types.decl.finite`): declarations by name,
associated types as `I|N`, and type parameters; a declaration holds the
arguments for the parameters it holds inline (`held`), an associated type
every part of its receiver and arguments. -/
partial def holdsInline (held : List (String × List Bool)) : Ty → List String × List String
  | .param a => ([], [a])
  | .tuple Ts => all held Ts
  | .array T _ | .slice T => holdsInline held T
  | .named n Ts _ =>
    match held.lookup n with
    | none => ([], [])
    | some hs =>
      let (ns, ps) := all held ((Ts.zip hs).filterMap fun (T, h) => if h then some T else none)
      (n :: ns, ps)
  | .assoc I N Ts _ =>
    let (ns, ps) := all held Ts
    ((I ++ "|" ++ N) :: ns, ps)
  -- A trait value holds its body inline after the witness cell; the
  -- body's own binders are not names here.
  | .any _ _ body =>
    let (ns, ps) := holdsInline held body
    (ns, ps.filterMap anyBinderOut)
  | _ => ([], [])
where
  all (held : List (String × List Bool)) (Ts : List Ty) : List String × List String :=
    Ts.foldl (fun (ns, ps) T => let (n, p) := holdsInline held T; (ns ++ n, ps ++ p)) ([], [])

def Program.inlineDecls (P : Program) : List (String × List String × List Ty) :=
  P.structs.map (fun d => (d.name, d.typeParams.map (·.name), d.fields.map (·.2)))
    ++ P.enums.map (fun d => (d.name, d.typeParams.map (·.name), d.variants.flatMap (·.2)))

/-- For each struct and enum, which of its parameters it holds inline
(`types.decl.finite`), to a fixed point. -/
def Program.heldParams (P : Program) : List (String × List Bool) := Id.run do
  let decls := P.inlineDecls
  let mut held : List (String × List Bool) := decls.map fun (n, ps, _) => (n, ps.map fun _ => false)
  -- each round adds a parameter or ends
  for _ in [:(decls.map (·.2.1.length)).sum + 1] do
    let next := decls.map fun (n, ps, Ts) =>
      let inline := Ts.flatMap fun T => (holdsInline held T).2
      (n, ps.map inline.contains)
    if next == held then break
    held := next
  held

/-- `core.any.type`: each binder of the trait value type names a declared
trait at most once, its bounds in the order of the traits' declarations,
and a run-time body holds none of the type binders inline, so its layout
does not depend on the witnesses (`gen.any.layout`, by the relation of
`types.decl.finite`). -/
def anyTypeOk (P : Program) : Ty → Bool
  | .any binders _ body =>
    let index (I : String) : Option Nat := P.traits.findIdx? (·.name == I)
    let ordered := binders.all fun (bounds, _) =>
      let is := bounds.map fun b => index b.1
      is.all Option.isSome && sorted (is.filterMap id)
    let layout := match body with
      | .logical _ => true
      | _ => (holdsInline P.heldParams body).2.all fun x =>
          (List.range binders.length).all fun i => x != anyBinder 0 i
    ordered && layout
  | _ => false
where
  /-- Strictly increasing: in order, and no trait twice. -/
  sorted : List Nat → Bool
    | a :: b :: rest => a < b && sorted (b :: rest)
    | _ => true

/-- A write cannot leave a struct whole when another field depends on
the changed field (core.check.call.part). It must first be unpacked. -/
def dependedOn (P : Program) (T : Ty) (f : String) : Bool :=
  match fieldsOf P T with
  | none => false
  | some fs => fs.any fun (g, U) =>
    g != f && U.mentions f (fun t => t.anyVar (· == f)) (fun A => A.anyVar (· == f))

def validLength (P : Program) : Len → Bool
  | .lit n => n <= P.usizeMax
  | .param x => P.scope.any fun q => q.name == x && q.lengthParam

/-- Const arguments are permitted only in their declared positions.
In particular a length binder cannot double as an ordinary type. -/
partial def validLayout (P : Program) : Ty → Bool
  | .constLen _ => false
  | .param x => !P.scope.any fun q => q.lengthParam && q.name == x
  | .array t n => validLength P n && validLayout P t
  | .ptr t | .slice t => validLayout P t
  | .tuple ts | .assoc _ _ ts _ => ts.all (validLayout P)
  | .fnPtr _ ts r | .externFn ts r => validLayout P r && ts.all (validLayout P)
  | .any bs _ body => validLayout P body && bs.all fun b =>
    b.1.all fun e => e.2.all (validLayout P)
  | .named n args _ =>
    let ps := ((P.structs.find? (·.name == n)).map (·.typeParams) <|>
      (P.enums.find? (·.name == n)).map (·.typeParams)).getD []
    if ps.any (·.lengthParam) then
      args.length == ps.length && (ps.zip args).all fun (p, a) =>
        match a with
        | .constLen l => p.lengthParam && validLength P l
        | t => !p.lengthParam && validLayout P t
    else args.all (validLayout P)
  | _ => true

/-- Pointwise instances of the same variant introduction and projection
rules as the scalar case. The source checks the standard language item.
The kernel rechecks the actual declaration and the exact payload, including
zero-length arrays and zero-sized elements. -/
def slotArray (P : Program) (slots values : Ty) (s v : KTm) : Option (KTy × KTy) := do
  let .array t n := slots | none
  let .array u m := values | none
  guard (n == m && validLayout P slots && validLayout P values && !u.isLogical)
  let .named name [a] [] := t | none
  guard (a == u && emptyCase P t == some "Empty")
  let d ← P.enums.find? (·.name == name)
  let [q] := d.typeParams | none
  guard (!q.lengthParam && d.variants == [("Empty", []), ("Full", [.param q.name])])
  let K := logic P
  let x := K.elem slots s (.bound 1) (.bound 0)
  let y := K.elem values v (.bound 1) (.bound 0)
  let .ty tag := K.isVariant t x "Full" | none
  let .ty eqn := K.variantEq t x "Full" [y] | none
  let all := fun p => KTy.ty (.pi (c "Nat") (.pi (natLt (.bound 0) (lenTm n)) p))
  return (all tag, all eqn)

/-- Check the concrete associated type of each Partible implementation.
The front end checks designation and visibility at the declaration.
Here the ordered components must independently establish the same storage
and the same obligations, without accepting a representation witness. -/
def companionPair (P : Program) : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | fuel+1, a, b => Id.run do
    if b.isLogical || a.isLogical then return false
    match a, b with
    | .named "std::partial::Slot" [payload] [], _ =>
      if payload != b || emptyCase P a != some "Empty" then return false
      let some d := P.enums.find? (·.name == "std::partial::Slot") | return false
      let [q] := d.typeParams | return false
      return !q.lengthParam && d.variants == [("Empty", []), ("Full", [.param q.name])]
    | .array x n, .array y m => return n == m && companionPair P fuel x y
    | .tuple xs, .tuple ys =>
      return xs.length == ys.length && (xs.zip ys).all fun (x,y) => companionPair P fuel x y
    | .named x xs [], .named y ys [] =>
      let some left := P.structs.find? (·.name == x) | return false
      let some right := P.structs.find? (·.name == y) | return false
      if xs != ys || ![left,right].all (fun d =>
          d.plain && !d.linear && d.drop.isNone && d.indices.isEmpty) then return false
      let some ls := fieldsOf P a | return false
      let some rs := fieldsOf P b | return false
      return ls.length == rs.length && (ls.zip rs).all fun ((f,u),(g,v)) =>
        f == g && companionPair P fuel u v
    | _, _ => return false

def slotView (P : Program) (a b : Ty) (s v : KTm) : Option (KTy × KTy) := do
  if let some facts := slotArray P a b s v then return facts
  guard (validLayout P a && validLayout P b)
  if let (.slice x, .slice y) := (a,b) then
    guard (companionPair P 64 x y)
    let K := logic P
    let n := K.count a s
    let m := K.count b v
    -- Only the input bound exists at entry. The payload equation
    -- relates two lists, so each read has its own bounds evidence.
    let (tag,_) ← viewFields P 64 x y (K.elem a s (.bound 1) (.bound 0)) (c "Unit.unit")
    let (hx,hy) := (K.elem a s (.bound 2) (.bound 1), K.elem b v (.bound 2) (.bound 0))
    let (_,eqn) ← viewFields P 64 x y hx hy
    let all := fun p => KTm.pi (c "Nat") (.pi (natLt (.bound 0) n) p)
    return (.ty (all tag), .ty (andProp (eq (c "Nat") n m)
      (all (.pi (natLt (.bound 1) m) eqn))))
  guard (companionPair P 64 a b)
  let (tags,eqns) ← viewFields P 64 a b s v
  return (.ty tags, .ty eqns)

/-- Opening provides both the full tag and the payload equation.
Finishing requires the same tag before relating fin to its payload.
Both operations use evidence from the bound, never user definitions. -/
def partible (P : Program) (a b : Ty) (s v : KTm) : Option (KTy × KTy) := do
  let .param t := b | none
  guard (a == .assoc partibleTrait "Partial" [b] [] && implementsTy P b partibleTrait)
  let some tr := P.traits.find? (·.name == partibleTrait) | none
  guard (tr.assocs == ["Partial"] && tr.params.isEmpty && tr.indices.isEmpty)
  let p := assocName t partibleTrait "Partial"
  let value := KTm.app (.var (p ++ "::fin")) s
  let full := KTm.app (.var (p ++ "::full")) s
  return (.ty full, .ty (eq (.var t) value v))

def decls (P : Program) : Decls KTm KTy where
  sig
    | .fn f => P.sigs.lookup f
    | .member I ts m idx => memberSig P I ts m idx
  settle := settleSig P
  implements T b := meets P T b = true
  validLength n := validLength P n = true
  validLayout T := validLayout P T = true
  copy T := isCopy P T = true
  plain T := isPlain P T = true
  anyType T := anyTypeOk P T = true
  partialEmpty := partialEmpty P
  partible := partible P
  slotArray := slotArray P
  slotView a b s v := partible P a b s v <|> slotView P a b s v
  emptyArray L T t := emptyArray P L T t = true
  emptyConstruction T t := emptySnapshot P 64 T = some t
  droppable T := isDroppable P T = true
  fields := fieldsOf P
  dependedOn T f := dependedOn P T f = true
  destructible _ := True
  linear T := isLinearStruct P T
  variants
    | .bool => some [("true", []), ("false", [])]
    | .named n ts _ => do
      let e ← P.enums.find? (fun e => e.name == n && !e.union)
      e.variantsAt P (image P) ts
    | _ => none
  union
    | .named n ts _ => do
      let e ← P.enums.find? (fun e => e.name == n && e.union)
      e.variantsAt P (image P) ts
    | _ => none
  statics x := (P.statics.find? fun d => d.name == x && !d.mutable).map fun d =>
    (d.ty, (logic P).const d.init)
  exitOf _ := none
  usize := P.usize
  complete _ := True
  erasable T := isErasable P T = true
  root A := isRoot P A = true

def oracle (P : Program) : Oracle KTm KTy where
  hasType L t A := accepted (check P L t A)
  conv L _ A B := accepted (convertible P L A B)
  convTy _ _ T U := normTy P T == normTy P U
  implements T b := meets P T b
  validLength := validLength P
  validLayout := validLayout P
  copy := isCopy P
  plain := isPlain P
  anyType := anyTypeOk P
  emptyArray := emptyArray P
  emptyConstruction T t := emptySnapshot P 64 T == some t
  droppable := isDroppable P
  dependedOn := dependedOn P
  destructible _ := true
  linear := isLinearStruct P
  complete _ := true
  erasable := isErasable P
  root := isRoot P
  holes := KTm.holes
  holesTy := KTy.holes
  fill σ t := t.fill σ
  fillTy σ A := A.fill σ
  hole? | .hole i => some i | _ => none
  var x := some (.var x)
  solve L A := (L.reverse.find? fun e => match e.2 with
    | .ty _ => accepted (convertible P L e.2 A)
    | _ => false).map fun e => .var e.1

/-- `FnChecks` for a function of the program, decided. -/
def checkFn (P : Program) (sig : FnSig KTm KTy) (body : Stmt KTm KTy) : Chk Unit :=
  let P := { P with scope := sig.typeParams ++ body.openedScope (logic P) }
  CoreSpec.checkFn (logic P) (decls P) (oracle P) sig body

/-- The erased functions with bodies call each other with no cycle
(`ErasedAcyclic`): repeatedly remove one that calls no erased function
still left. -/
def erasedAcyclic (P : Program) (fns : List (String × Stmt KTm KTy)) : Chk Unit :=
  let calls : List (String × List String) := fns.map fun e =>
    (e.1, e.2.callees.flatMap fun
      | .fn g => if fns.any (·.1 == g) then [g] else []
      /- a member call stands for every implementation's function -/
      | .member I _ m _ =>
        let dflt := ((P.traits.find? (·.name == I)).bind (·.defaults.lookup m)).toList
        (P.impls.filterMap fun i => if i.trait == I then i.members.lookup m else none) ++ dflt
          |>.filter (fun g => fns.any (·.1 == g)))
  let rec go (fuel : Nat) (left : List (String × List String)) : Chk Unit :=
    match fuel with
    | 0 => .ok ()
    | fuel + 1 =>
      match left.find? (fun e => e.2.all fun g => !left.any (·.1 == g)) with
      | some e => go fuel (left.filter (·.1 != e.1))
      | none =>
        if left.isEmpty then .ok ()
        else .error (err "fn.erase.body" s!"the erased functions {left.map (·.1)} call each other in a cycle")
  go (calls.length + 1) calls

/-- The type parameters a type mentions. -/
partial def tyParamsOf : Ty → List String
  | .param a | .constLen (.param a) => [a]
  | .array T (.param a) => a :: tyParamsOf T
  | .ptr T | .slice T | .array T _ => tyParamsOf T
  | .tuple Ts | .named _ Ts _ | .assoc _ _ Ts _ => Ts.flatMap tyParamsOf
  | .fnPtr _ Ts R | .externFn Ts R => (R :: Ts).flatMap tyParamsOf
  | _ => []

mutual
/-- A most general substitution of `vars` that makes two types equal, or
`none` (first-order unification, with the occurs check). -/
partial def unifyTy (vars : List String) (σ : List (String × Ty)) (a b : Ty) :
    Option (List (String × Ty)) :=
  let walk (T : Ty) : Ty := match T with
    | .param x | .constLen (.param x) => if vars.contains x then (σ.lookup x).getD T else T
    | _ => T
  let bindLen (x : String) (n : Len) :=
    let t : Ty := .constLen n
    if vars.contains x && (σ.lookup x).isNone then
      some ((σ.map fun (y, U) => (y, U.subst [(x, t)] id id)) ++ [(x, t)])
    else none
  match walk a, walk b with
  | .constLen n, .constLen m =>
    if n == m then some σ else
    (match n with | .param x => bindLen x m | _ => none) <|>
    (match m with | .param x => bindLen x n | _ => none)
  | .constLen _, _ | _, .constLen _ => none
  | .param x, T | T, .param x =>
    if !vars.contains x || (σ.lookup x).isSome then
      if T == .param x then some σ else
      match T with
      | .param y => if vars.contains y && (σ.lookup y).isNone then some (σ ++ [(y, .param x)]) else none
      | _ => none
    else if T == .param x then some σ
    else if (tyParamsOf (T.subst σ id id)).contains x then none
    else some ((σ.map fun (y, U) => (y, U.subst [(x, T)] id id)) ++ [(x, T)])
  | .ptr p, .ptr T | .slice p, .slice T => unifyTy vars σ p T
  | .array p n, .array T m => do unifyTy vars (← unifyTy vars σ (.constLen n) (.constLen m)) p T
  | .tuple ps, .tuple Ts => unifyTys vars σ ps Ts
  | .named n ps _, .named m Ts _ => if n == m then unifyTys vars σ ps Ts else none
  | .fnPtr ms ps r, .fnPtr ns Ts R => if ms == ns then unifyTys vars σ (r :: ps) (R :: Ts) else none
  | .externFn ps r, .externFn Ts R => unifyTys vars σ (r :: ps) (R :: Ts)
  | p, T => if p == T then some σ else none

partial def unifyTys (vars : List String) (σ : List (String × Ty)) :
    List Ty → List Ty → Option (List (String × Ty))
  | [], [] => some σ
  | p :: ps, T :: Ts => do unifyTys vars (← unifyTy vars σ p T) ps Ts
  | _, _ => none
end

/-- Two implementations of one trait could apply to one type: their heads,
with the parameters of each renamed apart, unify. -/
def Impl.overlaps (i j : Impl) : Bool :=
  let ren := j.typeParams.map fun q => (q.name, paramArgument q "'")
  let vars := i.typeParams.map (·.name) ++ j.typeParams.map (·.name ++ "'")
  let jHead := (j.ty :: j.args).map (·.subst ren id id)
  i.trait == j.trait && (unifyTys vars [] (i.ty :: i.args) jHead).isSome

/-- A signature's logical entries match another's (`core.check.trait`): the
generic parameters, the `needs` entries and the `gives` entries pairwise,
each kernel-convertible to the other's under what comes before it in `sig`.
A `needs` entry sees the generic parameters, the parameters' snapshots and
the earlier entries; a `gives` entry also sees the result's snapshot, the
final contents of the `&mut` parameters and the earlier `gives` entries.
So an implementation may write its contract with logic fns unfolded
(`gen.trait.contract.restate`). -/
def entriesConvert (P : Program) (sig other : FnSig KTm KTy)
    (lead : List (String × KTy) := []) : Bool := Id.run do
  let K := logic P
  let entry (x : String) (A : KTy) := (x, if K.isPerm A then K.permSnap A else A)
  let conv (L : List (String × KTy)) (A B : KTy) := accepted (convertible P L A B)
  unless sig.generic.length == other.generic.length && sig.needs.length == other.needs.length
      && sig.gives.length == other.gives.length do
    return false
  -- `lead`: an implementation's indices, in scope
  let mut L : List (String × KTy) := lead
  for (g, h) in sig.generic.zip other.generic do
    unless conv L g.2 h.2 do return false
    L := L ++ [g]
  L := L ++ sig.params.map fun q => (q.1, K.snap q.2.2)
  for (n, m) in sig.needs.zip other.needs do
    unless n.mode == m.mode && n.perm == m.perm && conv L n.ty m.ty do return false
    L := L ++ [entry n.name n.ty]
  if let .owned T := sig.ret then
    L := L ++ [(sig.result, K.snap T)]
  L := L ++ (sig.params.filter (·.2.1 == .mut)).map fun q => (finalName q.1, K.snap q.2.2)
  for (g, h) in sig.gives.zip other.gives do
    unless conv L g.2 h.2 do return false
    L := L ++ [entry g.1 g.2]
  return true

/-! ## Termination by form (RFC 0044) and finite types (RFC 0045) -/

/-- The size of a type (`core.check.impl.founded`): each name and type
parameter written in it, each occurrence counted; pointers, arrays,
slices, tuples and function types count as names; logical types and
indices count nothing. -/
partial def tySize : Ty → Nat
  | .ptr T | .slice T | .array T _ => 1 + tySize T
  | .tuple Ts | .named _ Ts _ | .assoc _ _ Ts _ => 1 + (Ts.map tySize).sum
  | .fnPtr _ Ts R | .externFn Ts R => 1 + ((R :: Ts).map tySize).sum
  | .logical _ => 0
  | _ => 1

/-- `goal` is smaller (`strict`) or not larger than `head`: its size is
less (not more), and no type parameter occurs in it more often. -/
def sizedBelow (strict : Bool) (goal head : List Ty) : Bool :=
  let size (Ts : List Ty) := (Ts.map tySize).sum
  let occ (Ts : List Ty) (a : String) := ((Ts.flatMap tyParamsOf).filter (· == a)).length
  (if strict then size goal < size head else size goal ≤ size head) &&
    (goal.flatMap tyParamsOf).all fun a => occ goal a ≤ occ head a

/-- A goal `X, B..` is below the head `H, A..`: `X` is smaller than `H`, or
not larger and the whole goal smaller (`core.check.impl.founded`). -/
def goalBelow (goal head : List Ty) : Bool :=
  match goal, head with
  | X :: _, H :: _ => sizedBelow true [X] [H] || (sizedBelow false [X] [H] && sizedBelow true goal head)
  | _, _ => false

partial def namesAssoc : Ty → Bool
  | .assoc .. => true
  | .ptr T | .slice T | .array T _ => namesAssoc T
  | .tuple Ts | .named _ Ts _ => Ts.any namesAssoc
  | .fnPtr _ Ts R | .externFn Ts R => (R :: Ts).any namesAssoc
  | _ => false

/-- The goals (receiver first) of the projections a type names, outermost. -/
partial def assocGoals : Ty → List (List Ty)
  | .assoc _ _ Ts _ => [Ts]
  | .ptr T | .slice T | .array T _ => assocGoals T
  | .tuple Ts | .named _ Ts _ => Ts.flatMap assocGoals
  | .fnPtr _ Ts R | .externFn Ts R => (R :: Ts).flatMap assocGoals
  | _ => []

/-- Each implementation's head names no associated type, each bound is
below the head and names no associated type, its parameters in the head
(`core.check.impl.founded`), and each associated type it gives names
associated types only of goals below the head, not nested
(`core.check.impl.founded.assoc`). Checked once per implementation; no
other termination analysis runs. -/
def Program.foundedOk (P : Program) : Chk Unit := do
  for i in P.impls do
    let head := i.ty :: i.args
    -- the error is the implementation's first member's, as the trait
    -- checks name it (`CoreError.orDecl`)
    let owner := (i.members.head?.map (·.2)).getD i.trait
    let bad (rule detail : String) : Chk Unit :=
      throw ((err rule s!"the implementation of {i.trait}: {detail}").orDecl owner)
    if head.any namesAssoc then
      bad "core.check.impl.founded" "its type or arguments name an associated type"
    let inHead := head.flatMap tyParamsOf
    for q in i.typeParams do
      for b in q.bounds do
        let goal := (CTy.param q.name : Ty) :: b.args
        if b.args.any namesAssoc then
          bad "core.check.impl.founded" s!"the bound {q.name}: {b.trait} names an associated type"
        unless (goal.flatMap tyParamsOf).all inHead.contains do
          bad "core.check.impl.founded" s!"the bound {q.name}: {b.trait} names a parameter not in its type or arguments"
        unless goalBelow goal head do
          bad "core.check.impl.founded" s!"the bound {q.name}: {b.trait} is not below the implemented type"
        -- a binding `N = U` names no associated type, and only parameters
        -- of the head
        for (n, u) in b.bindings do
          if namesAssoc u then
            bad "core.check.impl.founded" s!"the binding {n} of {q.name}: {b.trait} names an associated type"
          unless (tyParamsOf u).all inHead.contains do
            bad "core.check.impl.founded" s!"the binding {n} of {q.name}: {b.trait} names a parameter not in its type or arguments"
    for (N, T) in i.assocTys do
      for g in assocGoals T do
        if g.any namesAssoc then
          bad "core.check.impl.founded.assoc" s!"{N} names an associated type of an associated type"
        unless goalBelow g head do
          bad "core.check.impl.founded.assoc" s!"{N} names an associated type of a type not below the implemented type"

/-- No struct or enum holds a value of its own type inline
(`types.decl.finite`): followed from a declaration, what it holds inline
never leads back to it. An associated type holds what each
implementation gives for it. -/
def Program.finiteOk (P : Program) : Chk Unit := do
  let decls := P.inlineDecls
  let held := P.heldParams
  let assocEdges (node : String) : List String :=
    match node.splitOn "|" with
    | [I, N] => P.impls.filter (·.trait == I) |>.flatMap fun i =>
        ((i.assocTys.lookup N).map fun T => (holdsInline held T).1).getD []
    | _ => []
  let edges (node : String) : List String :=
    match decls.find? (·.1 == node) with
    | some (_, _, Ts) => Ts.flatMap fun T => (holdsInline held T).1
    | none => assocEdges node
  for (n, _, _) in decls do
    let mut seen : List String := []
    let mut next := edges n
    let mut fuel := decls.length + P.impls.length + 2
    while !next.isEmpty && !seen.contains n && fuel > 0 do
      fuel := fuel - 1
      let fresh := next.eraseDups.filter (!seen.contains ·)
      seen := seen ++ fresh
      next := fresh.flatMap edges
    if seen.contains n then
      throw { decl := n, rule := "types.decl.finite", detail := s!"{n} holds a value of its own type inline" }

/-- Each implementation is the only one that applies to its type and trait
arguments, gives every associated type, and names for each runtime member
a function whose signature is the member's, with `Self` and the trait's
parameters replaced, erased exactly when the member is
(`core.check.trait`, `fn.erase`). Each error names the declaration it is
about: a default body's function, a trait, an implementation's member
function, or for an implementation as a whole its first member function
(the trait's name when it has none). -/
def Program.implsOk (P : Program) : Chk Unit := do
  -- A default body is a function over `Self: I` and the trait's
  -- parameters, then the member's own, with the member's signature.
  for t in P.traits do
    for (m, f) in t.defaults do
      (do
        let some msig := t.members.lookup m
          | throw (err "core.check.trait" s!"{t.name} has a default for {m}, which is not a member")
        let some fs := P.sigs.lookup f
          | throw (err "core.check.trait" s!"no function {f}")
        let lead := t.lead
        let key (q : TyParam) := (q.name, q.bounds, q.maybeLinear, q.copy, q.lengthParam)
        unless (fs.typeParams.take lead.length).map key == lead.map key
            && fs.typeParams.length == lead.length + msig.typeParams.length
            && fs.generic.take t.indices.length == t.indices
            && fs.generic.length == t.indices.length + msig.generic.length
            && fs.params.map (fun q => (q.2.1, normTy P q.2.2)) == msig.params.map (fun q => (q.2.1, normTy P q.2.2))
            && (match fs.ret, msig.ret with
                | .owned a, .owned b => normTy P a == normTy P b
                | _, _ => false)
            && fs.erased == msig.erased do
          throw (err "core.check.trait" s!"{f} does not have the signature of {t.name}::{m} over Self")
        : Chk Unit).mapError (·.orDecl f)
  for t in P.traits do
    (do
      for S in t.supers do
        unless P.traits.any (·.name == S.trait) do
          throw (err "core.check.trait" s!"no trait {S.trait}, a supertrait of {t.name}")
        if (P.boundClosure S.trait).contains t.name then
          throw (err "core.check.trait" s!"{t.name} is its own supertrait")
      : Chk Unit).mapError (·.orDecl t.name)
  for i in P.impls do
    let owner := (i.members.head?.map (·.2)).getD i.trait
    (do
      let some t := P.traits.find? (·.name == i.trait)
        | throw (err "core.check.trait" s!"no trait {i.trait}")
      let vars := i.typeParams.map (·.name)
      let head := (i.ty :: i.args).flatMap tyParamsOf
      unless vars.all head.contains do
        throw (err "core.check.trait" s!"a parameter of an implementation of {i.trait} is not in its type or arguments")
      if i.traitIndices.length != t.indices.length then
        throw (err "core.check.trait" s!"the implementation of {i.trait} gives the wrong number of indices")
      -- each index is fixed where the head stands (`implIndices`)
      let positions : List KTm := i.traitIndices ++
        (i.ty :: i.args).flatMap fun (p : Ty) => (indexPairs p p).map Prod.fst
      unless i.indices.all fun (e : String × KTy) => positions.contains (.var e.1) do
        throw (err "core.check.trait" s!"an index of an implementation of {i.trait} is not an index of its type, arguments or trait")
      if i.witness.anyVar (fun v => i.indices.any (·.1 == v)) then
        throw (err "core.check.trait" s!"the witness of the implementation of {i.trait} mentions one of its indices; a logical member takes the trait's indices as its own first arguments")
      if (P.impls.filter fun j => j.overlaps i).length != 1 then
        throw (err "core.check.trait" s!"two implementations of {i.trait} for one type")
      -- Every supertrait is implemented for the type, under the
      -- implementation's own parameters and bounds.
      for S in t.supers do
        let S := S.subst (("Self", i.ty) :: t.params.zip i.args)
        let ι : List (String × KTm) := (t.indices.map Prod.fst).zip i.traitIndices
        let S : Bound := { S with indices := S.indices.map (KTm.subst ι) }
        unless meets { P with scope := i.typeParams } i.ty S do
          throw (err "core.check.trait" s!"the implementation of {i.trait} has no implementation of its supertrait {S.trait}")
      if i.args.length != t.params.length then
        throw (err "core.check.trait" s!"the implementation of {i.trait} gives the wrong number of arguments")
      for N in t.assocs do
        if (i.assocTys.lookup N).isNone then
          throw (err "core.check.trait" s!"the implementation of {i.trait} gives no type {N}")
      if i.trait == partibleTrait then
        unless i.assocTys.length == 1 &&
            companionPair { P with scope := i.typeParams } 64
              ((i.assocTys.lookup "Partial").getD .never) i.ty do
          throw (err "core.check.trait" "invalid Partible representation")
      -- The witness has the trait's interface type at the implementation's
      -- receiver, arguments and associated types, under its parameters.
      let A := t.dictTy (modelImage P i.ty) (i.args.map (modelImage P))
        (t.assocs.map fun N => modelImage P ((i.assocTys.lookup N).getD .never))
      unless accepted (check P (scopeContext { P with scope := i.typeParams }) i.witness (.ty A)) do
        throw (err "core.check.trait" s!"the witness of the implementation of {i.trait} does not have the trait's interface type")
      for (m, msig) in t.members do
        let some f := i.members.lookup m
          | if (t.defaults.lookup m).isSome then continue
            else throw (err "core.check.trait" s!"the implementation of {i.trait} names no function for {m}")
        (do
          let some fs := P.sigs.lookup f
            | throw (err "core.check.trait" s!"no function {f}")
          -- The function takes the implementation's parameters first, as it
          -- declares them.
          let key (q : TyParam) := (q.name, q.bounds, q.maybeLinear, q.copy, q.lengthParam)
          unless (fs.typeParams.take vars.length).map key == i.typeParams.map key
              && fs.generic.take i.indices.length == i.indices do
            throw (err "core.check.trait" s!"{f} does not take the parameters of its implementation first")
          let fs := { fs with typeParams := fs.typeParams.drop vars.length
                              generic := fs.generic.drop i.indices.length }
          let exp := substSig P (("Self", i.ty) :: t.params.zip i.args) t.lead msig
            ((t.indices.map (·.1)).zip i.traitIndices)
          -- types are compared under the implementation's parameters and
          -- bounds: an associated type at the receiver is the conditional
          -- implementation's own (`core.ty.assoc`)
          let Pi := { P with scope := i.typeParams ++ fs.typeParams }
          let tys (sig : FnSig KTm KTy) := sig.params.map fun q => (q.2.1, normTy Pi q.2.2)
          let ret (sig : FnSig KTm KTy) : List (Bool × Ty) := match sig.ret with
            | .owned T => [(false, normTy Pi T)]
            | .places cs => (true, .never) :: cs.map fun c => (c.1, normTy Pi c.2)
          unless tys fs == tys exp && ret fs == ret exp &&
              fs.typeParams.length == exp.typeParams.length &&
              entriesConvert { P with scope := i.typeParams ++ fs.typeParams } fs exp i.indices do
            throw (err "core.check.trait" s!"{f} does not have the signature of {i.trait}::{m}")
          if fs.erased != msig.erased then
            throw (err "fn.erase" s!"{f} is erased exactly when {i.trait}::{m} is")
          : Chk Unit).mapError (·.orDecl f)
      : Chk Unit).mapError (·.orDecl owner)

/-- Fill in the holes and current values of a body (`elab.hole`). -/
def fillFn (P : Program) (sig : FnSig KTm KTy) (body : Stmt KTm KTy) : Chk (List (Nat × KTm)) :=
  let P := { P with scope := sig.typeParams ++ body.openedScope (logic P) }
  CoreSpec.fillFn (logic P) (decls P) (oracle P) sig body

/-- What each hole and current value of each body resolves to, by function
and id: elaboration writes these in before the program is checked. -/
def Program.fill (P : Program) : Chk (List (String × List (Nat × KTm))) :=
  P.bodies.filterMapM fun (name, body) => do
    let some sig := P.fns.lookup name | pure none
    let fs ← (fillFn P sig body).mapError (·.inDecl name)
    pure (if fs.isEmpty then none else some (name, fs))

/-! ### The kernel's constants for the trait value types of a program -/

/-- Every trait value type inside a type, itself included. -/
partial def anyNodes : Ty → List Ty
  | .ptr t | .slice t | .array t _ => anyNodes t
  | .tuple ts | .named _ ts _ | .assoc _ _ ts _ => ts.flatMap anyNodes
  | .fnPtr _ ps r | .externFn ps r => ps.flatMap anyNodes ++ anyNodes r
  | T@(.any bs _ body) =>
    T :: (bs.flatMap fun b => b.1.flatMap fun e => e.2.flatMap anyNodes) ++ anyNodes body
  | _ => []

def targetTys (f : Target KTm KTy) : List Ty :=
  f.types ++ match f.callee with
    | .member _ args _ _ => args
    | .fn _ => []

def rvalTys : RVal KTm KTy → List Ty
  | .use (.fnAddr _ ts _) => ts
  | .call f .. => targetTys f
  | .struct T .. | .variant T .. | .array T _ => [T]
  | .anyMk T Cs .. => T :: Cs
  | _ => []

/-- The types a body writes. -/
partial def stmtTys : Stmt KTm KTy → List Ty
  | .var _ T s => T :: stmtTys s
  | .assign _ r s => rvalTys r ++ stmtTys s
  | .letE _ _ _ s | .take _ _ s | .put _ _ s | .unpack _ s | .destruct _ s | .repack _ _ s | .pack _ _ s
  | .select _ _ _ s | .selectVal _ _ _ _ _ s | .endE _ s | .clear _ s | .hold _ _ _ _ s
  | .release _ _ s => stmtTys s
  | .view _ _ _ T _ _ s => T :: stmtTys s
  | .holdCall _ f _ _ _ _ s | .enter _ f _ _ _ s => targetTys f ++ stmtTys s
  | .case _ _ arms => arms.flatMap fun a => stmtTys a.2.2
  | .casePlace _ _ _ arms => arms.flatMap fun a => stmtTys a.2
  | .join _ _ _ b s | .loop _ _ _ _ _ _ b s => stmtTys b ++ stmtTys s
  | .openAny _ T _ _ b => T :: stmtTys b
  | .anyHold _ T Cs _ _ s => T :: Cs ++ stmtTys s
  | _ => []

def sigTys (sig : FnSig KTm KTy) : List Ty :=
  sig.params.map (·.2.2) ++ match sig.ret with
    | .owned R => [R]
    | .places cs => cs.map (·.2)

/-- The program with the kernel's constant for each trait value type it
writes (`core.any.kernel`), one per skeleton. A skeleton does not change
under substitution, so the types a program writes give every constant its
checking needs. -/
def Program.withAnyTypes (P : Program) : Program :=
  let tys := P.sigs.flatMap (fun f => sigTys f.2)
    ++ P.structs.flatMap (fun d => d.fields.map (·.2))
    ++ P.enums.flatMap (fun d => d.variants.flatMap (·.2))
    ++ P.traits.flatMap (fun t => t.members.flatMap fun m => sigTys m.2)
    ++ P.impls.map (·.ty) ++ P.statics.map (·.ty)
    ++ P.bodies.flatMap (fun b => stmtTys b.2)
    ++ P.erasedFns.flatMap (fun e => (e.2.2.map stmtTys).getD [])
  let defs := (tys.flatMap anyNodes).foldl (init := ([] : List ProofKernel.Definition)) fun acc T =>
    match anySkeleton (normTy P T) with
    | some (skeleton, holes) =>
      if acc.any (·.name == anyConst skeleton) || P.definitions.any (·.name == anyConst skeleton) then acc
      else acc ++ [anyDefinition skeleton holes.length]
    | none => acc
  -- a logical trait value type is a permission type of `L` (`core.any.held`),
  -- linear exactly when its body is
  let held := (tys.flatMap anyNodes).foldl (init := ([] : List (String × Bool))) fun acc T =>
    match normTy P T, anyLT (image P) (normTy P T) with
    | .any _ _ (.logical B), some (.perm n _) =>
      if acc.any (·.1 == n) || P.perms.any (·.1 == n) then acc
      else acc ++ [(n, match B with
        | .perm k _ => match P.records.find? (·.name == k) with
          | some r => r.linear
          | none => (P.perms.lookup k).getD true
        | _ => false)]
    | _, _ => acc
  { P with definitions := P.definitions ++ defs, perms := P.perms ++ held }

/-- A signature's binders in order: its logical arguments, its `needs`,
its `gives`. -/
def sigBinders (s : FnSig KTm KTy) : List String :=
  s.generic.map (·.1) ++ s.needs.map (·.name) ++ s.gives.map (·.1)

/-- `s` with its binders renamed, in order, to `names`, and every mention
of one renamed with it. -/
def sigRenamed (s : FnSig KTm KTy) (names : List String) : FnSig KTm KTy :=
  let σ := ((sigBinders s).zip names).map fun (x, y) => (x, KTm.var y)
  let g := s.generic.length
  let n := s.needs.length
  { s with
    generic := (s.generic.zip names).map fun ((_, t), y) => (y, t.subst σ)
    needs := (s.needs.zip (names.drop g)).map fun (p, y) =>
      { p with name := y, ty := p.ty.subst σ, after := p.after.map (·.subst σ) }
    gives := (s.gives.zip (names.drop (g + n))).map fun ((_, t), y) => (y, t.subst σ) }

/-- Each library declaration bound to a prelude declaration is that
declaration exactly (`core.check.bound`): an inductive type with the same
parameters, type, and constructors with their names and types; a trusted
rule with the same signature up to the names of its binders; a trait with
the same interface, parameters, indices, associated types, supertraits and
members. The prelude's is the one the program uses; the library's is its
readable source, and nothing of it is trusted. -/
def Program.boundOk (P : Program) : Chk Unit := do
  for (name, b) in P.bound do
    let same : Bool := match b with
      | .inductive d => match P.inductives.find? (fun (i : ProofKernel.Inductive) => i.name == name) with
        | some i => (Lean.toJson i).compress == (Lean.toJson d).compress
        | none => false
      | .trusted s => match P.trusted.lookup name with
        | some t => (sigBinders s).length == (sigBinders t).length && sigRenamed s (sigBinders t) == t
        | none => false
      | .trait d => match P.traits.find? (fun (t : TraitDecl) => t.name == name) with
        | some t => d == t
        | none => false
    unless same do
      throw { decl := name, rule := "core.check.bound",
              detail := "the library's declaration is not the prelude's" }

/-- The serialized held rows describe exactly the opaque premises.
A row cannot change an ordinary term or permission at a call site. -/
def heldRowsOk (sig : FnSig KTm KTy) : Bool :=
  let opaqueEntries := sig.needs.filter fun n => n.ty matches .held _
  sig.held.length == opaqueEntries.length &&
    opaqueEntries.all fun n =>
      n.perm && n.after.isNone && (sig.needs.filter (·.name == n.name)).length == 1 &&
      match n.ty, sig.held.lookup n.name with
      | .held (.var m), some T =>
        let describes (a : String) := m == a || m == modelName a
        match T with
        | .param a => describes a
        | .assoc I N (.param a :: _) _ => describes (assocName a I N)
        | _ => false
      | _, _ => false

/-- Every erased function has a body unless it is trusted, the erased
functions call each other with no cycle, and every body checks. -/
def Program.check (P : Program) : Chk Unit := do
  unless P.usize == 32 || P.usize == 64 do
    throw { rule := "core.syntax.decls", detail := "unsupported pointer width" }
  -- A lookup must have one answer, independent of serialization order.
  let mut seen : Std.HashSet String := {}
  for (name, _) in P.sigs do
    if seen.contains name then
      throw { decl := name, rule := "core.syntax.functions", detail := "duplicate function signature" }
    seen := seen.insert name
  for (name, sig) in P.sigs ++ P.traits.flatMap (·.members) do
    unless heldRowsOk sig do
      throw { decl := name, rule := "core.syntax.functions", detail := "the held types do not match the opaque premises" }
  let mut bodies : Std.HashSet String := {}
  for (name, _) in P.bodies do
    if bodies.contains name then
      throw { decl := name, rule := "core.syntax.functions", detail := "duplicate function body" }
    bodies := bodies.insert name
  let P := P.withAnyTypes
  -- Every logical declaration is admitted before anything uses it.
  if let .error (decl, detail) := ProofKernel.admitsAt P.env P.inductives P.definitions P.reserved then
    throw { decl, rule := "core.syntax.decls", detail }
  -- termination by form (RFC 0044) and finite types (RFC 0045)
  P.foundedOk
  P.finiteOk
  P.boundOk
  -- A permission wrapper is erased and has no runtime destructor.
  -- A linear field requires an explicit linear declaration
  -- (`types.class.discard.fields`, `perm.linear`).
  for r in P.records do
    if !r.linear && r.fields.any (fun field => (logic P).isLinear field.2) then
      throw { decl := r.name, rule := "core.syntax.decls"
              detail := "a discardable permission record has a linear field" }
    -- Only proofs may accompany the owned fields. Ordinary data
    -- belongs in the record's public snapshot, never in a hidden result.
    let K := logic P
    if r.fields.any (fun f => !K.isPerm f.2) then
      let mut scope := (r.indices ++ r.values).map fun f => (f.1, KTy.ty f.2)
      for (name, ty) in r.fields do
        unless K.isPerm ty do
          unless (match ty with
            | .ty prop => accepted (Proverb.CoreSpec.Kernel.check P scope prop (.ty (.sort 0)))
            | _ => false) do
            throw { decl := r.name, rule := "core.syntax.decls"
                    detail := "a permission record's proof field must state a proposition" }
        scope := scope ++ [(name, if K.isPerm ty then K.permSnap ty else ty)]
  -- A Copy type has no cleanup: no `Drop`, not `!Discard` (`types.class.copy`).
  for d in P.structs do
    if d.copy && (!d.plain || d.linear) then
      throw { decl := d.name, rule := "core.check.copy", detail := "a type declared Copy has cleanup" }
  for d in P.enums do
    if d.copy && !d.plain then
      throw { decl := d.name, rule := "core.check.copy", detail := "a type declared Copy has cleanup" }
  -- A `Drop` implementation's `drop` (`core.check.drop-def`): a function
  -- written `fn drop(self: &mut T)` for the type at its own parameters,
  -- with the same bounds, of a type declared with cleanup.
  let drops := P.structs.map (fun d => (d.name, d.typeParams, d.drop, d.plain))
    ++ P.enums.map (fun d => (d.name, d.typeParams, d.drop, d.plain))
  for (name, ps, drop, plain) in drops do
    let some f := drop | continue
    let bad := fun (detail : String) =>
      (throw { decl := name, rule := "core.check.drop-def", detail } : Chk Unit)
    if plain then bad "a type with a Drop implementation is declared with no cleanup"
    let some sig := P.fns.lookup f | bad "its drop is not a function of the program"
    let self : Ty := .named name (ps.map (paramArgument ·)) []
    let binder := fun (q : TyParam) => (q.name, q.bounds, q.maybeLinear, q.copy, q.lengthParam)
    unless sig.typeParams.map binder == ps.map binder do
      bad "its drop does not take the type's own type parameters, with the bounds the type declares"
    unless sig.dropDef && sig.intrinsic.isNone && !sig.erased
        && sig.params.length == 1 && sig.params.all (·.2 == (.mut, self))
        && sig.needs.isEmpty && sig.gives.isEmpty
        && (match sig.ret with | .owned (.tuple []) => true | _ => false) do
      bad "its drop is not written `fn drop(self: &mut Self)`"
  let checkLengths : String → List TyParam → List Ty → Chk Unit := fun name ps ts => do
    unless ts.all (validLayout {P with scope := ps}) do
      throw ({ decl := name, rule := "core.syntax.types", detail := "ill-kinded array length or const argument" } : CoreError)
  for d in P.structs do checkLengths d.name d.typeParams (d.fields.map (·.2))
  for d in P.enums do checkLengths d.name d.typeParams (d.variants.flatMap (·.2))
  for (name, sig) in P.sigs do checkLengths name sig.typeParams (sigTys sig)
  let paramLists := P.structs.map (fun d => (d.name, d.typeParams)) ++ P.enums.map (fun d => (d.name, d.typeParams))
    ++ P.sigs.map (fun (n, s) => (n, s.typeParams))
  for (name, ps) in paramLists do
    if ps.any fun q => q.lengthParam && (q.copy || q.maybeLinear || !q.bounds.isEmpty) then
      throw { decl := name, rule := "core.check.trait", detail := "a length parameter has type bounds" }
    if ps.any fun q => q.copy && q.maybeLinear then
      throw { decl := name, rule := "core.check.copy", detail := "a type parameter is both Copy and ?Discard" }
  for (name, sig) in P.fns do
    if let some i := sig.intrinsic then
      unless intrinsicOk i sig do
        throw { decl := name, rule := "core.check.prim", detail := "the signature is not the primitive operation's" }
      if (P.bodies.lookup name).isSome then
        throw { decl := name, rule := "core.check.prim", detail := "a primitive operation has a body" }
      -- A proved primitive's proof parameter has exactly the obligation the
      -- core states for it, so the kernel checks what `ops.by.prop` owes.
      if i.proved then
        let ins := sig.params.map fun (x, _, T) => (x, T)
        let some B := (match sig.ret with
            | .owned r => primBound i ins r
            | _ => none)
          | throw { decl := name, rule := "core.check.prim",
                    detail := "the operation owes nothing to prove, so it is not written proved" }
        let L := sig.params.map fun (x, _, T) => (x, (logic P).snap T)
        for q in sig.needs do
          unless accepted (convertible P L q.ty (.ty B)) do
            throw { decl := name, rule := "core.check.prim",
                    detail := "the proof parameter does not have the operation's obligation" }
  -- `types.logical.model.replace`: a struct's own model is its definition
  -- read at its type parameters' logical variables and a snapshot, of the
  -- model type, which names no model function
  for d in P.structs do
    if let some o := d.own then
      let fail := fun (detail : String) =>
        throw { decl := d.name, rule := "core.check.trait", detail }
      let fns := d.typeParams.map (modelFnName ·.name)
      if o.ty.anyVar (fns.contains ·) then
        fail "the model type names a model function"
      let P' := { P with scope := d.typeParams }
      let some s := shapeOfTy P' fuel (.named d.name (d.typeParams.map (paramArgument ·))
          (d.indices.map .var))
        | fail "the struct has no snapshot type"
      let args := d.typeParams.flatMap fun a =>
        [KTm.var a.name, .var (modelName a.name), .var (modelFnName a.name)]
      unless accepted (Kernel.check P' [("s", .snap s)] (apps (c o.fn) (args ++ [.var "s"])) (.ty o.ty)) do
        fail "the model definition does not read the struct's snapshot into its model type"
  -- `core.check.call`: only a trusted function, which has no
  -- body, gives logical results ahead of its result
  for (name, sig) in P.fns do
    if sig.results != 0 then
      if (P.bodies.lookup name).isSome || sig.results > sig.gives.length then
        throw { decl := name, rule := "core.check.call",
                detail := "a function with a body gives logical results ahead of its result" }
  for d in P.statics do
    let T ← (constTy d.init : Chk Ty)
    unless normTy P T == normTy P d.ty do
      throw { decl := d.name, rule := "core.check.static", detail := "the initializer has another type" }
  let mut erasedBodies := []
  for (name, sig, body) in P.erasedFns do
    unless sig.erased do
      throw { decl := name, rule := "core.syntax.functions", detail := "an erased declaration has a runtime signature" }
    let some body := body
      | throw { decl := name, rule := "core.syntax.functions", detail := "no body, and not a trusted declaration" }
    erasedBodies := erasedBodies ++ [(name, body)]
  -- Permission steps can also occur among ordinary function bodies.
  for (name, body) in P.bodies do
    let some sig := P.fns.lookup name | throw { decl := name, rule := "core.syntax.functions", detail := "a body with no signature" }
    if sig.erased then erasedBodies := erasedBodies ++ [(name, body)]
  erasedAcyclic P erasedBodies
  P.implsOk
  for (name, sig, body) in P.erasedFns do
    if let some body := body then
      (checkFn P sig body).mapError (·.inDecl name)
  for (name, body) in P.bodies do
    let some sig := P.fns.lookup name | throw { decl := name, rule := "core.syntax.functions", detail := "a body with no signature" }
    (checkFn P sig body).mapError (·.inDecl name)

end Proverb.CoreSpec.Kernel
