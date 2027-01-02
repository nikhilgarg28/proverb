import Proverb.Blanket
import Proverb.CoreSpec.Exec
import Proverb.CoreSpec.PartsContract
import Proverb.CoreSpec.TypeKey
import Proverb.SpareValues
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
their logical fields of a type in `Type`, and type parameters with their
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
(`core.check.trait`: an abstract receiver can also use a checked
blanket implementation). Runtime members of traits are not here.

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
  | sort (u : ProofKernel.Univ)
  | const (name : String) (levels : List ProofKernel.Univ)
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
  into `R`, a function of the shape's snapshots to types of `Sort u`: each
  arm, in variant order, a function of its variant's payload to `R` at the
  value made of it; the whole is of type `R t`. -/
  | cases (s : Shape) (t : KTm) (R : KTm) (u : ProofKernel.Univ) (arms : KTms)
  /-- `model t : R`, the model of `t`, a snapshot of a struct or enum
  value, as a value of `R`, an inductive type whose constructors correspond
  to the variants in order (one for a struct), each taking the models of
  the variant's fields (`modelOfShape`). -/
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
/-- The snapshot type of a runtime type. A record's field may mention the
fields before it, its value's own fields (`types.logical.snapshot`): as
bound variables, the field `j` under one binder for each field before it,
the nearest innermost. A variable of the context is never one of them. -/
inductive Shape where
  | scalar (type : KTm)
  /-- A proof field's snapshot: the proof of the proposition, in `Prop`. -/
  | proof (prop : KTm)
  | record (name : String) (fields : Fields)
  /-- The snapshot type of the struct, enum or union `name`, which has a
  declaration of its own (`SnapDecl`), at the arguments for its parameters
  (`core.check.snapshot.inductive`). A tuple's or a payload's is a
  `record`. -/
  | named (name : String) (args : KTms)
inductive Fields where
  | nil
  | cons (f : String) (s : Shape) (rest : Fields)
end

deriving instance DecidableEq for KTm, KTms, Shape, Fields
deriving instance Inhabited for KTm, KTms, Shape, Fields

/-- A logical type: a kernel type or the snapshot type of a runtime type. -/
inductive KTy where
  | ty (type : KTm)
  | snap (s : Shape)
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
  | .cases s t R u arms => s!"(cases {s.key} {t.key} {R.key} {u}{arms.key})"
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
  | .record n fs => s!"(record {keyName n}{fs.key})"
  | .named n as => s!"(named {keyName n}{as.key})"
def Fields.key : Fields → String
  | .nil => ""
  | .cons f s rest => s!" {keyName f} {s.key}" ++ rest.key
end

def KTy.key : KTy → String
  | .ty A => s!"(ty {A.key})"
  | .snap s => s!"(snap {s.key})"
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
  | .cases s t R u arms => .cases (s.subst σ) (t.subst σ) (R.subst σ) u (arms.subst σ)
  | .model t R => .model (t.subst σ) (R.subst σ)
  | t => t
def KTms.subst (σ : List (String × KTm)) : KTms → KTms
  | .nil => .nil
  | .cons t rest => .cons (t.subst σ) (rest.subst σ)
def Shape.subst (σ : List (String × KTm)) : Shape → Shape
  | .scalar A => .scalar (A.subst σ)
  | .proof A => .proof (A.subst σ)
  | .record n fs => .record n (fs.subst σ)
  | .named n as => .named n (as.subst σ)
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
  | .cases s t R _ arms => s.anyVar p || t.anyVar p || R.anyVar p || arms.anyVar p
  | .model t R => t.anyVar p || R.anyVar p
  | _ => false
def KTms.anyVar (p : String → Bool) : KTms → Bool
  | .nil => false
  | .cons t rest => t.anyVar p || rest.anyVar p
def Shape.anyVar (p : String → Bool) : Shape → Bool
  | .scalar A | .proof A => A.anyVar p
  | .record _ fs => fs.anyVar p
  | .named _ as => as.anyVar p
def Fields.anyVar (p : String → Bool) : Fields → Bool
  | .nil => false
  | .cons _ s rest => s.anyVar p || rest.anyVar p
end

mutual
/-- Part of the term stands for something that has no term. -/
def KTm.anyUnrepresented : KTm → Bool
  | .unrepresented _ => true
  | .app f a => f.anyUnrepresented || a.anyUnrepresented
  | .lam d b | .pi d b => d.anyUnrepresented || b.anyUnrepresented
  | .letE A v b => A.anyUnrepresented || v.anyUnrepresented || b.anyUnrepresented
  | .field t _ | .isBool t _ => t.anyUnrepresented
  | .setField t _ v => t.anyUnrepresented || v.anyUnrepresented
  | .record s vs | .variant s _ vs => s.anyUnrepresented || vs.anyUnrepresented
  | .shapeTy s => s.anyUnrepresented
  | .cases s t R _ arms => s.anyUnrepresented || t.anyUnrepresented || R.anyUnrepresented || arms.anyUnrepresented
  | .model t R => t.anyUnrepresented || R.anyUnrepresented
  | _ => false
def KTms.anyUnrepresented : KTms → Bool
  | .nil => false
  | .cons t rest => t.anyUnrepresented || rest.anyUnrepresented
def Shape.anyUnrepresented : Shape → Bool
  | .scalar A | .proof A => A.anyUnrepresented
  | .record _ fs => fs.anyUnrepresented
  | .named _ as => as.anyUnrepresented
def Fields.anyUnrepresented : Fields → Bool
  | .nil => false
  | .cons _ s rest => s.anyUnrepresented || rest.anyUnrepresented
end

mutual
/-- The constants the term writes, each occurrence counted. -/
def KTm.constCount : KTm → Nat
  | .const .. => 1
  | .app f a => f.constCount + a.constCount
  | .lam d b | .pi d b => d.constCount + b.constCount
  | .letE A v b => A.constCount + v.constCount + b.constCount
  | .field t _ | .isBool t _ => t.constCount
  | .setField t _ v => t.constCount + v.constCount
  | .record s vs | .variant s _ vs => s.constCount + vs.constCount
  | .shapeTy s => s.constCount
  | .cases s t R _ arms => s.constCount + t.constCount + R.constCount + arms.constCount
  | .model t R => t.constCount + R.constCount
  | _ => 0
def KTms.constCount : KTms → Nat
  | .nil => 0
  | .cons t rest => t.constCount + rest.constCount
def Shape.constCount : Shape → Nat
  | .scalar A | .proof A => A.constCount
  | .record _ fs => fs.constCount
  | .named _ as => 1 + as.constCount
def Fields.constCount : Fields → Nat
  | .nil => 0
  | .cons _ s rest => s.constCount + rest.constCount
end

mutual
/-- Each variable of the term, once per occurrence, left to right. -/
def KTm.vars : KTm → List String
  | .var x => [x]
  | .app f a => f.vars ++ a.vars
  | .lam d b | .pi d b => d.vars ++ b.vars
  | .letE A v b => A.vars ++ v.vars ++ b.vars
  | .field t _ | .isBool t _ => t.vars
  | .setField t _ v => t.vars ++ v.vars
  | .record s vs | .variant s _ vs => s.vars ++ vs.vars
  | .shapeTy s => s.vars
  | .cases s t R _ arms => s.vars ++ t.vars ++ R.vars ++ arms.vars
  | .model t R => t.vars ++ R.vars
  | _ => []
def KTms.vars : KTms → List String
  | .nil => []
  | .cons t rest => t.vars ++ rest.vars
def Shape.vars : Shape → List String
  | .scalar A | .proof A => A.vars
  | .record _ fs => fs.vars
  | .named _ as => as.vars
def Fields.vars : Fields → List String
  | .nil => []
  | .cons _ s rest => s.vars ++ rest.vars
end

mutual
/-- The structs, enums and unions whose snapshot types the term writes. -/
def KTm.snapNames : KTm → List String
  | .app f a => f.snapNames ++ a.snapNames
  | .lam d b | .pi d b => d.snapNames ++ b.snapNames
  | .letE A v b => A.snapNames ++ v.snapNames ++ b.snapNames
  | .field t _ | .isBool t _ => t.snapNames
  | .setField t _ v => t.snapNames ++ v.snapNames
  | .record s vs | .variant s _ vs => s.snapNames ++ vs.snapNames
  | .shapeTy s => s.snapNames
  | .cases s t R _ arms => s.snapNames ++ t.snapNames ++ R.snapNames ++ arms.snapNames
  | .model t R => t.snapNames ++ R.snapNames
  | _ => []
def KTms.snapNames : KTms → List String
  | .nil => []
  | .cons t rest => t.snapNames ++ rest.snapNames
def Shape.snapNames : Shape → List String
  | .scalar A | .proof A => A.snapNames
  | .record _ fs => fs.snapNames
  | .named n as => n :: as.snapNames
def Fields.snapNames : Fields → List String
  | .nil => []
  | .cons _ s rest => s.snapNames ++ rest.snapNames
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
  | .cases s t R _ arms => s.loose d || t.loose d || R.loose d || arms.loose d
  | .model t R => t.loose d || R.loose d
  | _ => false
def KTms.loose (d : Nat) : KTms → Bool
  | .nil => false
  | .cons t rest => t.loose d || rest.loose d
def Shape.loose (d : Nat) : Shape → Bool
  | .scalar A | .proof A => A.loose d
  | .record _ fs => fs.loose d 1
  | .named _ as => as.loose d
/-- Each field of a record (`step` 1) is under the binders of those before. -/
def Fields.loose (d step : Nat) : Fields → Bool
  | .nil => false
  | .cons _ s rest => s.loose d || rest.loose (d + step) step
end

mutual
/-- A bound variable of the term, `d` binders in, is one of the `n`
nearest outside it. -/
def KTm.boundBelow (n d : Nat) : KTm → Bool
  | .bound i => d ≤ i && i < d + n
  | .app f a => f.boundBelow n d || a.boundBelow n d
  | .lam A b | .pi A b => A.boundBelow n d || b.boundBelow n (d + 1)
  | .letE A v b => A.boundBelow n d || v.boundBelow n d || b.boundBelow n (d + 1)
  | .field t _ | .isBool t _ => t.boundBelow n d
  | .setField t _ v => t.boundBelow n d || v.boundBelow n d
  | .record s vs | .variant s _ vs => s.boundBelow n d || vs.boundBelow n d
  | .shapeTy s => s.boundBelow n d
  | .cases s t R _ arms => s.boundBelow n d || t.boundBelow n d || R.boundBelow n d || arms.boundBelow n d
  | .model t R => t.boundBelow n d || R.boundBelow n d
  | _ => false
def KTms.boundBelow (n d : Nat) : KTms → Bool
  | .nil => false
  | .cons t rest => t.boundBelow n d || rest.boundBelow n d
def Shape.boundBelow (n d : Nat) : Shape → Bool
  | .scalar A | .proof A => A.boundBelow n d
  | .record _ fs => fs.boundBelow n d 1
  | .named _ as => as.boundBelow n d
def Fields.boundBelow (n d step : Nat) : Fields → Bool
  | .nil => false
  | .cons _ s rest => s.boundBelow n d || rest.boundBelow n (d + step) step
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
  | .cases s t R u arms => .cases (s.lift k c) (t.lift k c) (R.lift k c) u (arms.lift k c)
  | .model t R => .model (t.lift k c) (R.lift k c)
  | t => t
def KTms.lift (k c : Nat) : KTms → KTms
  | .nil => .nil
  | .cons t rest => .cons (t.lift k c) (rest.lift k c)
def Shape.lift (k c : Nat) : Shape → Shape
  | .scalar A => .scalar (A.lift k c)
  | .proof A => .proof (A.lift k c)
  | .record n fs => .record n (fs.lift k c 1)
  | .named n as => .named n (as.lift k c)
def Fields.lift (k c step : Nat) : Fields → Fields
  | .nil => .nil
  | .cons f s rest => .cons f (s.lift k c) (rest.lift k (c + step) step)
end

mutual
/-- The term with every bound variable that points outside it, from `c`
binders in, moved `k` binders further in: the same term read outside `k`
binders it does not mention. -/
def KTm.drop (k c : Nat) : KTm → KTm
  | .bound i => .bound (if i ≥ c then i - k else i)
  | .app f a => .app (f.drop k c) (a.drop k c)
  | .lam A b => .lam (A.drop k c) (b.drop k (c + 1))
  | .pi A b => .pi (A.drop k c) (b.drop k (c + 1))
  | .letE A v b => .letE (A.drop k c) (v.drop k c) (b.drop k (c + 1))
  | .field t f => .field (t.drop k c) f
  | .setField t f v => .setField (t.drop k c) f (v.drop k c)
  | .record s vs => .record (s.drop k c) (vs.drop k c)
  | .variant s v vs => .variant (s.drop k c) v (vs.drop k c)
  | .isBool t b => .isBool (t.drop k c) b
  | .shapeTy s => .shapeTy (s.drop k c)
  | .cases s t R u arms => .cases (s.drop k c) (t.drop k c) (R.drop k c) u (arms.drop k c)
  | .model t R => .model (t.drop k c) (R.drop k c)
  | t => t
def KTms.drop (k c : Nat) : KTms → KTms
  | .nil => .nil
  | .cons t rest => .cons (t.drop k c) (rest.drop k c)
def Shape.drop (k c : Nat) : Shape → Shape
  | .scalar A => .scalar (A.drop k c)
  | .proof A => .proof (A.drop k c)
  | .record n fs => .record n (fs.drop k c 1)
  | .named n as => .named n (as.drop k c)
def Fields.drop (k c step : Nat) : Fields → Fields
  | .nil => .nil
  | .cons f s rest => .cons f (s.drop k c) (rest.drop k (c + step) step)
end

mutual
/-- The term with each bound variable free at binder depth `d`, `i` with
`i ≥ d`, replaced by `f (i - d) d`: its index outside the term and the
binders it stands under (`terms::map_free`). -/
def KTm.mapFree (f : Nat → Nat → KTm) (d : Nat) : KTm → KTm
  | .bound i => if i ≥ d then f (i - d) d else .bound i
  | .app g a => .app (g.mapFree f d) (a.mapFree f d)
  | .lam A b => .lam (A.mapFree f d) (b.mapFree f (d + 1))
  | .pi A b => .pi (A.mapFree f d) (b.mapFree f (d + 1))
  | .letE A v b => .letE (A.mapFree f d) (v.mapFree f d) (b.mapFree f (d + 1))
  | .field t g => .field (t.mapFree f d) g
  | .setField t g v => .setField (t.mapFree f d) g (v.mapFree f d)
  | .record s vs => .record (s.mapFree f d) (vs.mapFree f d)
  | .variant s v vs => .variant (s.mapFree f d) v (vs.mapFree f d)
  | .isBool t b => .isBool (t.mapFree f d) b
  | .shapeTy s => .shapeTy (s.mapFree f d)
  | .cases s t R u arms => .cases (s.mapFree f d) (t.mapFree f d) (R.mapFree f d) u (arms.mapFree f d)
  | .model t R => .model (t.mapFree f d) (R.mapFree f d)
  | t => t
def KTms.mapFree (f : Nat → Nat → KTm) (d : Nat) : KTms → KTms
  | .nil => .nil
  | .cons t rest => .cons (t.mapFree f d) (rest.mapFree f d)
def Shape.mapFree (f : Nat → Nat → KTm) (d : Nat) : Shape → Shape
  | .scalar A => .scalar (A.mapFree f d)
  | .proof A => .proof (A.mapFree f d)
  | .record n fs => .record n (fs.mapFree f d 1)
  | .named n as => .named n (as.mapFree f d)
def Fields.mapFree (f : Nat → Nat → KTm) (d step : Nat) : Fields → Fields
  | .nil => .nil
  | .cons g s rest => .cons g (s.mapFree f d) (rest.mapFree f (d + step) step)
end

mutual
/-- Replace variables by terms written `d` binders out, each moved under
the binders it enters: unlike `subst`, an image may have bound variables. -/
def KTm.instNames (σ : List (String × KTm)) (d : Nat) : KTm → KTm
  | .var x => match σ.lookup x with
    | some t => t.lift d 0
    | none => .var x
  | .app f a => .app (f.instNames σ d) (a.instNames σ d)
  | .lam A b => .lam (A.instNames σ d) (b.instNames σ (d + 1))
  | .pi A b => .pi (A.instNames σ d) (b.instNames σ (d + 1))
  | .letE A v b => .letE (A.instNames σ d) (v.instNames σ d) (b.instNames σ (d + 1))
  | .field t f => .field (t.instNames σ d) f
  | .setField t f v => .setField (t.instNames σ d) f (v.instNames σ d)
  | .record s vs => .record (s.instNames σ d) (vs.instNames σ d)
  | .variant s v vs => .variant (s.instNames σ d) v (vs.instNames σ d)
  | .isBool t b => .isBool (t.instNames σ d) b
  | .shapeTy s => .shapeTy (s.instNames σ d)
  | .cases s t R u arms => .cases (s.instNames σ d) (t.instNames σ d) (R.instNames σ d) u (arms.instNames σ d)
  | .model t R => .model (t.instNames σ d) (R.instNames σ d)
  | t => t
def KTms.instNames (σ : List (String × KTm)) (d : Nat) : KTms → KTms
  | .nil => .nil
  | .cons t rest => .cons (t.instNames σ d) (rest.instNames σ d)
def Shape.instNames (σ : List (String × KTm)) (d : Nat) : Shape → Shape
  | .scalar A => .scalar (A.instNames σ d)
  | .proof A => .proof (A.instNames σ d)
  | .record n fs => .record n (fs.instNames σ d 1)
  | .named n as => .named n (as.instNames σ d)
def Fields.instNames (σ : List (String × KTm)) (d step : Nat) : Fields → Fields
  | .nil => .nil
  | .cons f s rest => .cons f (s.instNames σ d) (rest.instNames σ (d + step) step)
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
  | .cases s t R u arms => return .cases (← s.abstr p) (← t.abstr p) (← R.abstr p) u (← arms.abstr p)
  | .model t R => return .model (← t.abstr p) (← R.abstr p)
  | t => pure t
partial def KTms.abstr (p : String → Bool) : KTms → StateM (List KTm) KTms
  | .nil => pure .nil
  | .cons t rest => return .cons (← t.abstr p) (← rest.abstr p)
partial def Shape.abstr (p : String → Bool) : Shape → StateM (List KTm) Shape
  | .scalar A => return .scalar (← A.abstr p)
  | .proof A => return .proof (← A.abstr p)
  | .record n fs => return .record n (← fs.abstr p)
  | .named n as => return .named n (← as.abstr p)
/-- A part that mentions an earlier field of its record is bound there,
so it is kept. -/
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
  | .cases s t R u arms => .cases (s.fill σ) (t.fill σ) (R.fill σ) u (arms.fill σ)
  | .model t R => .model (t.fill σ) (R.fill σ)
  | t => t
def KTms.fill (σ : List (Nat × KTm)) : KTms → KTms
  | .nil => .nil
  | .cons t rest => .cons (t.fill σ) (rest.fill σ)
def Shape.fill (σ : List (Nat × KTm)) : Shape → Shape
  | .scalar A => .scalar (A.fill σ)
  | .proof A => .proof (A.fill σ)
  | .record n fs => .record n (fs.fill σ)
  | .named n as => .named n (as.fill σ)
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
  | .cases s t R _ arms => s.holes ++ t.holes ++ R.holes ++ arms.holes
  | .model t R => t.holes ++ R.holes
  | _ => []
def KTms.holes : KTms → List (Nat × Option String)
  | .nil => []
  | .cons t rest => t.holes ++ rest.holes
def Shape.holes : Shape → List (Nat × Option String)
  | .scalar A | .proof A => A.holes
  | .record _ fs => fs.holes
  | .named _ as => as.holes
def Fields.holes : Fields → List (Nat × Option String)
  | .nil => []
  | .cons _ s rest => s.holes ++ rest.holes
end

def KTy.subst (σ : List (String × KTm)) : KTy → KTy
  | .ty A => .ty (A.subst σ)
  | .snap s => .snap (s.subst σ)
  | .none => .none
  | .defined A v => .defined (A.subst σ) (v.subst σ)

def KTy.instNames (σ : List (String × KTm)) (d : Nat) : KTy → KTy
  | .ty A => .ty (A.instNames σ d)
  | .snap s => .snap (s.instNames σ d)
  | .none => .none
  | .defined A v => .defined (A.instNames σ d) (v.instNames σ d)

def KTy.mapFree (f : Nat → Nat → KTm) (d : Nat) : KTy → KTy
  | .ty A => .ty (A.mapFree f d)
  | .snap s => .snap (s.mapFree f d)
  | .none => .none
  | .defined A v => .defined (A.mapFree f d) (v.mapFree f d)

def KTy.fill (σ : List (Nat × KTm)) : KTy → KTy
  | .ty A => .ty (A.fill σ)
  | .snap s => .snap (s.fill σ)
  | .defined A v => .defined (A.fill σ) (v.fill σ)
  | t => t

def KTy.holes : KTy → List (Nat × Option String)
  | .ty A => A.holes
  | .snap s => s.holes
  | .defined A v => A.holes ++ v.holes
  | _ => []

def KTy.abstr (p : String → Bool) : KTy → StateM (List KTm) KTy
  | .ty A => return .ty (← A.abstr p)
  | .snap s => return .snap (← s.abstr p)
  | A => pure A

def KTy.anyVar (p : String → Bool) : KTy → Bool
  | .ty A => A.anyVar p
  | .snap s => s.anyVar p
  | .none => false
  | .defined A v => A.anyVar p || v.anyVar p

/-! ## Kernel vocabulary -/

def c (name : String) (levels : List ProofKernel.Univ := []) : KTm := .const name levels
def apps (f : KTm) (xs : List KTm) : KTm := xs.foldl .app f
def unitTy : KTm := c "PUnit" [1]
def boolTy : KTm := c "Bool"
/-- `a = b` at a type in `Type`. -/
def eq (A a b : KTm) : KTm := apps (c "Eq" [1]) [A, a, b]
def refl (A a : KTm) : KTm := apps (c "Eq.refl" [1]) [A, a]

private def kc (name : String) (levels : List ProofKernel.Univ := []) : KTerm := .constant name levels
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

/-- `value <= max` for two numerals, decided by computation. -/
def numeralLe (value max : Nat) : KTerm :=
  let yes := kapps (kc "Eq.refl" [1]) [kc "Bool", kc "Bool.true"]
  kapps (kc "Nat.ble.sound") [.nat (toString value), .nat (toString max), yes]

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

/-- A character snapshot carries the scalar invariant, including the
surrogate exclusion. The logical model is the code point alone. -/
def scalarProp (n : KTm) : KTm :=
  andProp (natLe n (.nat 0x10FFFF))
    (apps (c "Or") [natLe n (.nat 0xD7FF), natLe (.nat 0xE000) n])

def charRange : KTm := .lam (c "Nat") (scalarProp (.bound 0))
def charTy : KTm := apps (c "PSigma" [1, 0]) [c "Nat", charRange]
/-- Encode the equality classes of the IEEE model in the existing
    bounded word. Each non-NaN is its own code, including both signed
    zeros. Above infinity in magnitude, every payload and sign maps to
    the same NaN code. Snapshots still use the original word. -/
def floatModel (w : Nat) (x : KTm) : KTm :=
  let (domain, range) := intParts w false
  let bits := apps (c "PSigma.fst" [1, 0]) [embed domain, embed range, x]
  let magnitude := apps (c "Nat.mod") [bits, .nat (2 ^ (w - 1))]
  let inf := if w == 32 then 0x7f800000 else 0x7ff0000000000000
  let nan := apps (c "Nat.ble") [.nat (inf + 1), magnitude]
  apps (c "Bool.rec" [1]) [.lam (c "Bool") (intTy w false), x,
    intConst (Int.ofNat (2 ^ w - 1)) w false, nan]

def charModel (x : KTm) : KTm := apps (c "PSigma.fst" [1, 0]) [c "Nat", charRange, x]
def charSnap (x h : KTm) : KTm := apps (c "PSigma.mk" [1, 0]) [c "Nat", charRange, x, h]

def scalarProof (n : Nat) : KTm :=
  let low := natLe (.nat n) (.nat 0xD7FF)
  let high := natLe (.nat 0xE000) (.nat n)
  let side := if n ≤ 0xD7FF then apps (c "Or.inl") [low, high, embed (numeralLe n 0xD7FF)]
              else apps (c "Or.inr") [low, high, embed (numeralLe 0xE000 n)]
  apps (c "And.intro") [natLe (.nat n) (.nat 0x10FFFF), apps (c "Or") [low, high],
    embed (numeralLe n 0x10FFFF), side]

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

/-- The logical variable for the layout of the type variable `a`
(`Kernel.layoutTerm`): what a proof about `size_of<a>()` names, since two
types with one snapshot type can differ in size (`mach.value`). -/
def layoutName (a : String) : String := a ++ "::layout"

/-- The logical variable for the exact type of the type variable `a`
(`Kernel.exactTerm`, `core.type.exact`), a function of the type that holds the
named parts of the tuple types around a use. -/
def exactName (a : String) : String := a ++ "::exact"

/-- The logical variable for the exact type of the form of `Snap<a>`
(`Kernel.exactTerm`, `core.type.logical`), a function as `exactName a`'s is.
At `a` a type of the logic it is that of `a`. -/
def exactSnapName (a : String) : String := a ++ "::exact_snap"

/-- The same for `ModelOf<a>`. -/
def exactModelName (a : String) : String := a ++ "::exact_model"

/-- The same for `a` as an argument of a type of the logic, as in `List<a>`. -/
def exactSelfName (a : String) : String := a ++ "::exact_self"

/-- The variables for exact types that go with the type variable `a`. -/
def exactNames (a : String) : List String := [exactName a, exactSnapName a, exactModelName a, exactSelfName a]

/-- The type of those variables. -/
def exactVarType : KTm := .pi (.sort 1) (c "ExactType")

/-- The logical variable for the proof that the const parameter `n`, a
number, fits `usize` (`core.check.const`). -/
def fitsVar (n : String) : String := n ++ "::fits"

/-- A comparison's decider over its operands' models (`core.check.prim`):
`Nat.beq` and `Nat.ble` on unsigned operands, `Int.beq`, `Int.ble` and
`Int.blt` on signed ones, with `<` on `Nat` as `a + 1 <= b`, `>` and `>=`
with the operands swapped, and `!=` as `Bool.not` of `==`; and `!` on a
`bool` is `Bool.not`. The deciders agree with the propositions by the
prelude's reflection lemmas (`D.sound`, `D.refute`), so a branch on the
result knows the comparison or its negation.

A proved `+`, `*` or `<<` on unsigned operands, which owes that its exact
result `e` is below `2^W`, gives the snapshot of `e` itself: its fit,
`e <= 2^W - 1`, comes from the proof parameter `pf : e + 1 <= 2^W` through
the prelude's `Nat.le_of_succ_le_succ'` (`(2^W - 1) + 1` computes to `2^W`),
with `e` bound once by a `let` that the kernel unfolds.
Other operations' results stay fresh variables.

A shift is stated with the prelude's `pow2`, as `x * pow2 n` and
`x / pow2 n`. -/
def primValue (i : Intrinsic) (types : List String) (ins : List (String × CTy KTm KTy))
    (ret : CTy KTm KTy) (proofs : List String) : Option KTm :=
  let two (n : KTm) : KTm := .app (c "pow2") n
  -- `x + 1 <= m + 1` from `pf : x <= m`, and back.
  let raised (x : KTm) (m : Nat) (pf : KTm) : KTm := apps (c "Nat.succ_le_succ'") [x, .nat m, pf]
  let lowered (x : KTm) (m : Nat) (pf : KTm) : KTm :=
    apps (c "Nat.le_of_succ_le_succ'") [x, .nat m, pf]
  -- The value `e` of a `W`-bit unsigned result, from `pf : e + 1 <= 2^W`,
  -- `e` bound once by a `let` (its fit mentions it twice more): `pf` has
  -- no loose bound variables.
  let fitting (w : Nat) (e : KTm) (pf : KTm) : KTm :=
    let (domain, range) := intParts w false
    let fits := lowered (.bound 0) (2 ^ w - 1) pf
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
    let below (v : String) : KTm :=
      let (domain, range) := intParts w false
      raised (intModel w false v) (2 ^ w - 1)
        (apps (c "PSigma.snd" [1, 0]) [embed domain, embed range, .var v])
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
  -- `size_of<T>()` and `align_of<T>()` at pointer width `W`: the size and
  -- alignment of `T`'s layout at the target's `isize::MAX`, which fit
  -- `usize` by `Layout.fits` (`mach.value`, layout-bound-by-target)
  | .mem op, [], .int w false true => do
    if !(op == .sizeOf || op == .alignOf) || w == 0 then none
    let [T] := types | none
    let max : KTm := .nat (2 ^ (w - 1) - 1)
    let A : KTm := .var (layoutName T)
    let size := apps (c "Layout.size") [max, A]
    let align := apps (c "Layout.align") [max, A]
    let sizeFits := natLe size max
    let alignFits := natLe align (.app (c "Nat.succ") max)
    let fits := apps (c "Layout.fits") [max, A]
    if op == .sizeOf then
      some (snap w false size (apps (c "Nat.le_trans") [size, max, .nat (cap w false),
        apps (c "And.left") [sizeFits, alignFits, fits], decided (2 ^ (w - 1) - 1) (cap w false)]))
    else
      some (snap w false align (apps (c "Nat.le_trans") [align, .nat (2 ^ (w - 1)), .nat (cap w false),
        apps (c "And.right") [sizeFits, alignFits, fits], decided (2 ^ (w - 1)) (cap w false)]))
  -- The signature checker restricts this to matching unsigned widths.
  | .floatBits, [(a, .float w)], .int v false false
  | .floatBits, [(a, .int v false false)], .float w =>
    if w == v && (w == 32 || w == 64) then some (.var a) else none
  | .charFrom, [(a, .int 32 false false)], .char => do
    let [pf] := proofs | none
    some (charSnap (intModel 32 false a) (.var pf))
  | .charCode, [(a, .char)], .int 32 false false =>
    let x := charModel (.var a)
    let valid := apps (c "PSigma.snd" [1, 0]) [c "Nat", charRange, .var a]
    let upper := apps (c "And.left") [natLe x (.nat 0x10FFFF),
      apps (c "Or") [natLe x (.nat 0xD7FF), natLe (.nat 0xE000) x], valid]
    some (snap 32 false x (apps (c "Nat.le_trans")
      [x, .nat 0x10FFFF, .nat (cap 32 false), upper, decided 0x10FFFF (cap 32 false)]))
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
      some (snap wt true (.app (c "Int.ofNat") x) (lowered x (cap wt true) (.var pf)))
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
  | .cmp op, [(a, .char), (b, .char)] =>
    let (x, y) := (charModel (.var a), charModel (.var b))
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
      let below := raised x (lim - 1) snd
      let e := apps (c "Nat.xor") [x, ones]
      let pf := apps (c "Nat.xor_lt") [.nat w, x, ones, below,
        apps (c "Nat.ble.sound") [.app (c "Nat.succ") ones, .nat lim, yes]]
      some (fitting w e pf)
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
  | .charFrom, [(a, .int 32 false false)], .char => some (scalarProp (intModel 32 false a))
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

abbrev Datum := DataTree KTm KTy

private def staticBase : Place KTm KTy → List String
  | .stat x => [x]
  | .loc _ => []
  | .field p _ | .elem p .. | .range p .. | .fixed p .. | .payload p _ | .anyPayload p => staticBase p

/-- The statics whose addresses the data holds. -/
partial def Datum.addresses : Datum → List String
  | .pointer (.staticAddr p) => staticBase p
  | .const _ | .absent | .unwritten | .null | .empty | .proof _ | .pointer _ => []
  | .run _ x => addresses x
  | .fields xs | .variant _ xs | .array xs => xs.flatMap addresses
  | .repeated x | .within _ x => addresses x
  | .address x => [x]

#guard Datum.addresses (DataTree.run "make" (.fields [.pointer (.staticAddr (.field (.stat "TABLE") "x"))]) : Datum) == ["TABLE"]

abbrev Ty := CTy KTm KTy
abbrev TyParam := CoreSpec.TyParam KTm KTy
abbrev Bound := CoreSpec.Bound KTm KTy
abbrev Ev := CoreSpec.Ev KTm KTy

/-- The modes of a function pointer's parameters, in the key of its type. -/
def modeNames (ms : List Mode) : String :=
  toString (ms.map fun | .val => "val" | .shr => "shr" | .mut => "mut")

mutual
/-- A text that two types share only when they are one type, up to the
evidence in them, which their arguments fix. -/
partial def tyKey (T : Ty) : String :=
  let types (Ts : List Ty) := String.join (Ts.map fun T => " " ++ tyKey T)
  let terms (ts : List KTm) := String.join (ts.map fun t => " " ++ t.key)
  let len : Len → String
    | .lit n => s!"{n}"
    | .param a => s!"(length {keyName a})"
  match T with
  | .int w s size => s!"(int {w} {s} {size})"
  | .bool => "bool"
  | .char => "char"
  | .float w => s!"(float {w})"
  | .str => "str"
  | .never => "never"
  | .ptr T => s!"(ptr {tyKey T})"
  | .static T => s!"(static {tyKey T})"
  | .slice T => s!"(slice {tyKey T})"
  | .array T n => s!"(array {tyKey T} {len n})"
  | .const n => s!"(const {len n})"
  | .param a => s!"(param {keyName a})"
  | .logical A .plain => s!"(logical {A.key})"
  | .logical A f => s!"(logical {A.key} {formKey f})"
  | .tuple Ts proofs => s!"(tuple {proofs}{types Ts})"
  | .named n Ts is _ => s!"(named {keyName n} {Ts.length}{types Ts}{terms is})"
  | .assoc I n Ts is _ => s!"(assoc {keyName I} {keyName n} {Ts.length}{types Ts}{terms is})"
  | .fnPtr modes Ts R => s!"(fn {modeNames modes}{types Ts} {tyKey R})"
  | .externFn modes Ts R => s!"(extern {modeNames modes}{types Ts} {tyKey R})"
  | .any bs ls body =>
    let bound (b : String × List Ty × List (String × Ty)) :=
      let fixed := String.join (b.2.2.map fun (n,t) => s!" (= {keyName n} {tyKey t})")
      s!" ({keyName b.1}{types b.2.1}{fixed})"
    let binder (b : List (String × List Ty × List (String × Ty)) × BinderMarks) := s!" ({b.2.maybeLinear} {b.2.maybeLocal}{String.join (b.1.map bound)})"
    s!"(any{String.join (bs.map binder)}{String.join (ls.map fun A => " " ++ A.key)} {tyKey body})"

partial def formKey : Form KTm KTy → String
  | .plain => "plain"
  | .snap T => s!"(snap {tyKey T})"
  | .model T => s!"(model {tyKey T})"
  | .self T => s!"(self {tyKey T})"
  | .parts fs => s!"(parts{String.join (fs.map fun f => " " ++ formKey f)})"
end

/-- What stands for something of `T` that no term is known for. It says
which type, since a term that nothing is known of may still be compared as it
is written: two such types never pass for one another. -/
def unknownOf (what : String) (T : Ty) : KTm := .unrepresented s!"{what} of {tyKey T}"

/-- Evidence with `tm d` and `lt d` applied to the terms and logical types in
it, `d` as in `CTy.mapAt`: a type's evidence stays evidence for it when the
type's own terms are replaced. -/
partial def Ev.mapAt (tm : Nat → KTm → KTm) (lt : Nat → KTy → KTy) (d : Nat) : Ev → Ev
  | .impl m ts is rs =>
    .impl m (ts.map (CTy.mapAt tm lt d (Ev.mapAt tm lt))) (is.map (tm d)) (rs.map (Ev.mapAt tm lt d))
  | .bound r k via => .bound (r.mapAt tm lt d (Ev.mapAt tm lt)) k via

/-- The type with each index free in its terms, `i` outside the type and
under `d` binders in it, replaced by `f i d` (`Ty::map_free`). -/
def mapFreeTy (f : Nat → Nat → KTm) (T : Ty) : Ty :=
  let tm (d : Nat) (t : KTm) : KTm := t.mapFree f d
  let lt (d : Nat) (A : KTy) : KTy := A.mapFree f d
  T.mapAt tm lt 0 (Ev.mapAt tm lt)

/-- Element `i` of the tuple `elems`, outside the tuple: each element before
it that it mentions as a bound variable named by its position, as a
struct's field names an earlier one (`types.tuple.dependent`). Inside
element `i`, `bound k` is element `i - 1 - k`. `name` gives an element
another name. -/
def tupleElement (elems : List Ty) (i : Nat) (name : Nat → String := fun k => fieldName (toString k)) : Ty :=
  let f (j d : Nat) : KTm := if j < i then .var (name (i - 1 - j)) else .bound (j - i + d)
  mapFreeTy f (elems.getD i .never)

/-- An enum: each variant with its payload types, which may mention the
type parameters by name. -/
structure EnumDecl where
  fixedLayout : Bool := false
  /-- The parameters, type and logical, that it bounds `Closed`
  (`gen.any.closed`). -/
  closed : List String := []
  name : String
  typeParams : List TyParam := []
  variants : List (String × List Ty)
  /-- Declared with no cleanup of its own: not `!Discard`, and no `Drop` but
  a derived one. The enum is
  plain when this holds and its payloads' types are plain. -/
  plain : Bool := false
  /-- The enum itself is declared `!Discard`, independently of its payloads. -/
  linear : Bool := false
  /-- Declared `Copy` (`types.class.copy`). The enum is Copy when this
  holds and its payloads' types are Copy. -/
  copy : Bool := false
  /-- The Literal class of constant array elements. -/
  literal : Bool := false
  /-- The `drop` method of its `Drop` implementation (`core.check.drop-def`). -/
  drop : Option String := none
  /-- That implementation is derived: it only lets the parts go, so a value
  may be taken apart instead (`values.drop.derive`). -/
  derivedDrop : Bool := false
  /-- Its structural model type (`core.syntax.terms`): the inductive type
  that elaboration declares for it, applied to those of its type
  parameters' logical variables (each `a`'s snapshot type `a` and model
  type `a::model`) that its fields' models mention. It is what its values
  are in a trait's logical members (`core.check.trait`). -/
  model : Option KTm := none
  /-- A union (`types.union`): its tag is logical, so it has no `case`
  (`core.check.select`) and holds no tag at run time. -/
  union : Bool := false
  /-- A fixed union's logical observation. An ordinary checked function
  of its snapshot, the offset and the length, over the declaration's
  type parameters. It need not inspect a run-time tag. -/
  storage : Option KTm := none
  /-- The type of an enum with a declared tag's tag, an integer (`layout.repr.tag`): a
  value is a struct of C of the tag and a union of the payloads. Any other enum
  has a tag of the compiler's choice, or none. -/
  tag : Option Ty := none
  /-- Stored bit patterns in variant order. Empty for compiler-chosen tags. -/
  tagValues : List Nat := []
  /-- Declared `Phantom` (`types.class.phantom`): at most one variant, whose
  payloads are Phantom (`types.class.phantom`). -/
  phantom : Bool := false

/-- A struct's own model (`types.logical.model.replace`): its model type,
a term over the logical variables of the struct's type parameters (each
`a`'s snapshot type `a`, model type `a::model` and model function
`a::model_of`), and the definition that reads a snapshot into it. The
definition takes those variables in the order of the parameters, then the
variables `bounds` of the parameters' bounds, which the snapshot's type may
name, then the snapshot. -/
structure OwnModel where
  ty : KTm
  fn : String
  bounds : List String := []
  /-- The form of `ty` over the struct's type parameters
  (`core.type.logical`). -/
  form : Form KTm KTy := .plain

/-- An operator in a bound (`layout.spare.read`), on `Int`. -/
inductive BoundOp where
  | add | sub | mul | div | rem | shl
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A bound of a number in a struct (`core.check.spare`), as it was written.
A constant stands in it as its value. -/
inductive NumBound where
  | lit (n : Int)
  | param (name : String)
  | neg (a : NumBound)
  | op (o : BoundOp) (a b : NumBound)
  deriving Repr, BEq, Inhabited

/-- The bound as a `Nat`, where nothing in it can be below 0. -/
def NumBound.natTerm : NumBound → Option KTm
  | .lit (.ofNat n) => some (.nat n)
  | .lit _ | .neg _ => none
  | .param a => some (.var a)
  | .op o a b => do
    let f ← match o with
      | .add => some "Nat.add"
      | .mul => some "Nat.mul"
      | .div => some "Nat.div"
      | .rem => some "Nat.mod"
      | .shl => some "shl"
      | .sub => none
    return apps (c f) [← a.natTerm, ← b.natTerm]

/-- The bound as an `Int`. The count of a shift is a `Nat`. -/
def NumBound.term : NumBound → Option KTm
  | .lit n => some (intLit n)
  | .param a => some (.app (c "Int.ofNat") (.var a))
  | .neg a => return .app (c "Int.neg") (← a.term)
  | .op .shl a b => return apps (c "Int.mul") [← a.term, .app (c "Int.ofNat") (.app (c "pow2") (← b.natTerm))]
  | .op o a b => do
    let f := match o with
      | .add => "Int.add"
      | .sub => "Int.sub"
      | .mul => "Int.mul"
      | .div => "Int.tdiv"
      | _ => "Int.tmod"
    return apps (c f) [← a.term, ← b.term]

/-- What the bound comes to, with the const parameters `σ`: `none` where one
is not known, and `some none` where a part is over the limit of
`layout.spare.read`, so that the condition is ignored. -/
def NumBound.value (σ : String → Option Nat) : NumBound → Option (Option Int)
  | .lit n => some (within n)
  | .param a => return within (← σ a)
  | .neg a => return (← a.value σ).map (- ·)
  | .op o a b => do
    let (a, b) := (← a.value σ, ← b.value σ)
    return do
      let (a, b) := (← a, ← b)
      match o with
      | .add => within (a + b)
      | .sub => within (a - b)
      | .mul => within (a * b)
      | .div => within (a.tdiv b)
      | .rem => within (a.tmod b)
      | .shl => if b < 0 || b > 128 then none else within (a * 2 ^ b.toNat)
where
  within (n : Int) : Option Int := if n.natAbs ≤ 2 ^ 128 then some n else none

/-- A condition that a field meets in every value of its struct
(`core.check.spare`): the field's number compared with the bound. `proof`
proves it over the struct's parameters and its snapshot `%s`. For a field
whose declared type is a type parameter, `given` is the struct at an integer
type for that parameter, and the condition counts only there. -/
structure Condition where
  field : String
  given : Option Ty := none
  compare : SpareValues.Compare
  bound : NumBound
  proof : KTm

def Condition.prop (d : Condition) (x : KTm) : Option KTm := do
  let b ← d.bound.term
  return match d.compare with
  | .lt => apps (c "Int.lt") [x, b]
  | .le => apps (c "Int.le") [x, b]
  | .gt => apps (c "Int.lt") [b, x]
  | .ge => apps (c "Int.le") [b, x]
  | .eq => eq (c "Int") x b
  | .ne => notProp (eq (c "Int") x b)

/-- A struct. A field's type may mention the type parameters and the
indices by name. -/
structure StructDecl where
  /-- Resolved language item, like oneThread. -/
  root : Option String := none
  /-- What its proof fields say of its numbers (`core.check.spare`). -/
  conditions : List Condition := []
  fixedLayout : Bool := false
  /-- The parameters, type and logical, that it bounds `Closed`
  (`gen.any.closed`). -/
  closed : List String := []
  cAbi : Bool := false
  name : String
  typeParams : List TyParam := []
  /-- Its logical parameters, each with its type over the type parameters
  and those before it. -/
  indices : List (String × KTy) := []
  fields : List (String × Ty)
  /-- The fields whose types are propositions, which elaboration knows
  from the source: a proof field's snapshot is the proof
  (`types.logical.snapshot`). -/
  proofs : List String := []
  /-- The logical parameters whose types are propositions, checked with the
  declaration. No two arguments for one make two types (`mach.type`). -/
  proofIndices : List String := []
  /-- Declared with no cleanup of its own: not `!Discard`, and no `Drop` but
  a derived one. The struct is
  plain when this holds and its fields' types are plain. -/
  plain : Bool := false
  /-- Declared `!Discard`: an open place of it keeps an enclosing obligation
  until `destruct` (`core.check.destruct`). -/
  linear : Bool := false
  /-- Declared `Copy` (`types.class.copy`). The struct is Copy when this
  holds and its fields' types are Copy. -/
  copy : Bool := false
  /-- The Literal class of constant array elements. -/
  literal : Bool := false
  /-- The `drop` method of its `Drop` implementation (`core.check.drop-def`). -/
  drop : Option String := none
  /-- That implementation is derived: it only lets the fields go, so a value
  may be taken apart instead (`values.drop.derive`). -/
  derivedDrop : Bool := false
  /-- Its structural model type (`core.syntax.terms`): the inductive type
  that elaboration declares for it, applied to those of its type
  parameters' logical variables (each `a`'s snapshot type `a` and model
  type `a::model`) that its fields' models mention. It is what its values
  are in a trait's logical members (`core.check.trait`). -/
  model : Option KTm := none
  /-- Its own model, from its `Model` implementation, which replaces the
  structural one wherever the struct is modeled. -/
  own : Option OwnModel := none
  /-- Declared `Phantom` (`types.class.phantom`): every field is Phantom
  (`types.class.phantom`), so its values erase (`erase.phantom`). -/
  phantom : Bool := false
  /-- `Merged<A, B>` (`core.check.merged`): the sides are its two fields. -/
  merged : Bool := false
  /-- Sealed by a private field (RFC 0080 `perm.struct`): the path of the
  module that declares it. Code outside that module and its descendants
  neither builds it nor opens its fields (`perm.struct`). -/
  sealed : Option String := none
  /-- The type of an object that foreign code makes (`foreign.object.foreign`).
  Its fields are logical and only contracts read them. The last one,
  `foreignRest`, stands for everything the declaration does not say, so
  that no two objects are proved equal (`foreign.object.fields`). -/
  foreign : Bool := false
  /-- Declared `#[repr(align(n))]` (`layout.repr.align`): its values are
  aligned to `n`, where `n` is a power of two up to `2^29` and they would be
  aligned to less. A const parameter may stand for `n`. -/
  align : Option Len := none
  /-- The field of a transparent newtype, before substitution of its
  parameters. Visibility is checked at use (`coerce.match`). -/
  coerceField : Option Nat := none
  /-- The order of atomic steps that the struct is (`mach.atomic`), which has
  no type parameters, indices or fields. -/
  order : Option Order := none
  /-- What the content of a cell is (`cell.primitive`), its type parameter: a
  value has the bytes of one and no field, so nothing in the logic tells its
  content. Only a trusted function builds one, opens it or reaches a part. -/
  cell : Option Ty := none

/-- The types of what a value holds: its fields, and what a cell hides. A
question about size, cleanup, `Send` or ownership goes over these, and one
about its snapshot over the fields alone. -/
def StructDecl.parts (d : StructDecl) : List Ty :=
  d.fields.map (·.2) ++ d.cell.toList

/-- The name that a cell's content has at run time, where it is a field. -/
def cellContent : String := "content"

/-- The fields of a value at run time: a cell's content is one. -/
def StructDecl.stored (d : StructDecl) : List (String × Ty) :=
  d.fields ++ d.cell.toList.map (cellContent, ·)

/-- The field of a foreign object that stands for what its declaration does
not say. No source name has this form. -/
def foreignRest : String := "%rest"

/-- `static X: T = c` or `static mut X: T = c` (`core.syntax.programs`):
its initializer is data. A string literal is a static of type `str`
with no name in the source.

The type of a `static mut` is the one of its place, a `StaticMut<T>`
(`staticMutOf`), and its initializer is of type `T`. -/
structure StaticDecl where
  name : String
  ty : Ty
  init : Datum
  mutable : Bool := false
  /-- ThreadLocal<T> stores T. No term denotes its per-thread contents. -/
  thread : Bool := false
  /-- `static X: T = c` where `T` holds a cell (`static.shared`): its value
  may change while it is lent with `&`. Only the function that gives its
  place names it (`MemOp.sharedStatic`), and no proof knows its value. -/
  shared : Bool := false

/-- A trait, as far as the logic sees it: the family `Type → Type` of the
types of its logical members and laws, a closed term. -/
structure TraitDecl where
  paramDecls : List TyParam := []
  markedParams : List String := []
  markedAssocs : List String := []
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
  /-- Associated types explicitly declared `?Discard` (`gen.assoc.discard`). -/
  maybeLinearAssocs : List String := []
  /-- Associated types that stand for permissions that a member borrows, so
  an implementation may define one as a `Merged` (`gen.trait.perm.modes`).
  A place of one is only lent (`core.check.merged`). -/
  lentAssocs : List String := []
  /-- Its `Self` is marked `?Send` (`types.class.send`): it may be
  implemented for types without `Send`. -/
  maybeLocal : Bool := false
  /-- Associated types marked `?Send`. -/
  maybeLocalAssocs : List String := []
  /-- Those of `params` that are marked `?Discard`, and `?Send`. -/
  maybeLinearParams : List String := []
  maybeLocalParams : List String := []
  /-- Associated types declared `Copy` (`gen.assoc.copy`). -/
  copyAssocs : List String := []
  /-- Bounds on the associated value, in the trait's type scope. -/
  assocBounds : List (String × Bound) := []
  /-- The logical parameters of an associated type that takes them
  (`gen.assoc`: `type Inside<k: Key>`), with their types, written over
  `Self` and the trait's parameters as a member's signature is. -/
  assocParams : List (String × List (String × Ty)) := []
  /-- `trait I: I' + ..`: its supertraits, which every implementer also
  implements and every bound `a: I` brings (`core.check.trait`). -/
  supers : List Bound := []
  /-- The supertraits whose dictionaries its interface takes after its
  associated types, over `Self` and the trait's parameters, each after the
  supertraits it lists itself: a logical member's type may name a
  supertrait's members through them (`core.check.trait`). -/
  superDicts : List Bound := []
  /-- Its runtime members, with the receiver written as the type parameter
  `Self` and the trait's parameters as type parameters
  (`core.syntax.decls`). -/
  members : List (String × FnSig KTm KTy) := []
  /-- For a member with a default body, the function that is its body: it
  takes `Self: I` and the trait's parameters first, then the member's own,
  and an implementation that names no function for the member uses it at
  its receiver and arguments (`core.check.trait`). -/
  defaults : List (String × String) := []

/-- The `n` innermost binders, outermost first. -/
def boundIndices (n : Nat) : List KTm := (List.range n).reverse.map .bound

/-- The type parameters a trait's member signatures are written over:
`Self`, bounded by the trait at its own parameters, then those parameters.
`Self` may be linear: any type may implement a trait, so a default body
never drops a `Self` value. -/
def TraitDecl.lead (t : TraitDecl) : List TyParam :=
  let args : List Ty := t.params.map fun n =>
    if t.paramDecls.any (fun q => q.name == n && q.const) then .const (.param n) else .param n
  { name := "Self", anyLevel := t.markedParams.contains "Self",
    bounds := [{ trait := t.name, args, indices := t.indices.map (.var ·.1) }],
    maybeLinear := true, maybeLocal := t.maybeLocal } ::
    t.params.map fun n =>
      let q := (t.paramDecls.find? (·.name == n)).getD { name := n, maybeLinear := t.maybeLinearParams.contains n, maybeLocal := t.maybeLocalParams.contains n }
      { q with anyLevel := t.markedParams.contains n }

/-- An implementation: the closed term it gives for the trait's family at
the type's model type. -/
structure Impl where
  /-- The parameters, type and logical, that it bounds `Closed`
  (`gen.any.closed`). -/
  closed : List String := []
  argumentEvidence : List Ev := []
  /-- Its name, by which evidence names it (`core.check.evidence`): unique
  in the program. -/
  name : String := ""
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
  /-- For an associated type with logical parameters, the names its
  definition binds them to (`type Inside<k: Lifetime> = Ref<k, T>`). -/
  assocBinders : List (String × List String) := []
  /-- The function it names for each runtime member. -/
  members : List (String × String) := []
  /-- The evidence that its receiver meets each supertrait of its trait, in
  the trait's order, at its head and under its own parameters and bounds
  (`core.check.evidence`): what `bound a I .. via p` follows where a
  caller's evidence for `a` names this implementation. -/
  supers : List Ev := []
  /-- For each associated type it gives, the evidence that its definition
  meets each bound the trait declares on it, in the trait's order
  (`core.check.evidence`). -/
  assocEvidence : List (String × List Ev) := []
  /-- For each member it gives its own function in place of a default that
  asks more of an associated type: for each hidden type parameter of the
  member, fixed to a projection whose receiver does not meet its trait by
  this implementation or by a bound of the member, the evidence by which the
  receiver does. The function's signature is compared at the types these
  give. One left out leaves its projection as written
  (`core.check.evidence`). -/
  memberEvidence : List (String × List (String × Ev)) := []

/-- The evidence that type parameters meet their own bounds, each by that
bound in scope: how a declaration sees the type it declares, at its own
parameters (`core.check.evidence`). -/
def boundsEv (ps : List TyParam) : List Ev :=
  ps.flatMap fun q => q.bounds.zipIdx.map fun (_, k) => .bound (.param q.name) k []

/-- The evidence that an implementation's receiver meets its trait, at the
implementation's own parameters and indices, each bound of a parameter by
that bound: how its own declarations see `Self` (`core.check.evidence`). -/
def Impl.selfEv (i : Impl) : Ev :=
  .impl i.name (i.typeParams.map (·.arg)) (i.indices.map (.var ·.1)) (boundsEv i.typeParams)

/-- A trait's interface at these arguments. One of them that proofs can't
describe, as a function's model type, is put in place of its parameter: it
is then nowhere in the type unless some law speaks about it, and a type that
holds it is refused. -/
def applyInterface (interface : KTm) (args : List KTm) : KTm :=
  if args.any KTm.anyUnrepresented then args.foldl put interface else apps interface args
where
  put (f a : KTm) : KTm := match f with
    | .lam _ body => body.mapFree (fun j d => if j == 0 then a.lift d 0 else .bound (j - 1 + d)) 0
    | f => .app f a

/-- The type of a witness of the trait `t` (`core.check.trait`): its
interface applied to the receiver's model type `self`, then the model
types of the trait's arguments `args` and of its associated types
`assocs`, in declaration order, then the receiver's dictionaries `dicts` for
the supertraits `superDicts` lists. The trait's indices are not among them: a
logical member whose type mentions them takes them as its first arguments,
so a witness is closed over the indices of every use. It may mention an
implementation's index that the receiver's or the arguments' indices fix:
an implementation's evidence gives it (`evDict`). -/
def TraitDecl.dictTy (t : TraitDecl) (self : KTm) (args assocs : List KTm)
    (dicts : List KTm := []) : KTm :=
  applyInterface t.interface (self :: args ++ assocs ++ dicts)

/-- The supertraits whose dictionaries `t`'s interface takes, at the receiver
`T` and the trait's arguments `args`. -/
def TraitDecl.superDictsAt (t : TraitDecl) (T : Ty) (args : List Ty) : List Bound :=
  t.superDicts.map (·.subst (("Self", T) :: t.params.zip args))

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

deriving instance BEq for CTy, Proverb.CoreSpec.Ev, NeedsParam, Proverb.CoreSpec.Bound, Proverb.CoreSpec.TyParam,
  Result, FnSig
deriving instance BEq for TraitDecl

/-- A library declaration bound to the prelude's of the same name by
language item (`core.check.bound`), as elaboration lowered it: a logical
type or a trait. -/
inductive BoundDecl where
  | inductive (d : ProofKernel.Inductive)
  | trait (d : TraitDecl)
  deriving Inhabited

/-- The alignments in bytes that differ between targets: a 64-bit integer's,
a 128-bit integer's and a 64-bit float's, as the target's C compiler places
them (`mach.value`). Every other scalar is aligned to its size. -/
structure ScalarAlign where
  u64 : Nat := 8
  u128 : Nat := 16
  f64 : Nat := 8
  deriving BEq, Repr

instance : Inhabited ScalarAlign := ⟨{}⟩

/-- The alignment of an integer of `w` bits. -/
def ScalarAlign.int (a : ScalarAlign) (w : Nat) : Nat :=
  if w == 64 then a.u64 else if w == 128 then a.u128 else w / 8

/-- The alignment of a float of `w` bits. -/
def ScalarAlign.float (a : ScalarAlign) (w : Nat) : Nat :=
  if w == 64 then a.f64 else w / 8

/-- Each alignment is a power of two and at most the scalar's size, so that
it divides the size. A `usize` is aligned as a pointer, and the run-time
program has one type for it and the integer of its width. -/
def ScalarAlign.valid (a : ScalarAlign) (pointerWidth : Nat) : Bool :=
  let fits (align size : Nat) := align.isPowerOfTwo && align ≤ size
  fits a.u64 8 && fits a.u128 16 && fits a.f64 8 && a.int pointerWidth == pointerWidth / 8

/-- The snapshot type of a struct, enum or union: an inductive type with one
constructor per variant, and one for a struct, which takes the snapshot of
each field (`core.check.snapshot.inductive`). Its parameters are the logical
variables of the declaration's type and logical parameters that a field's
snapshot type mentions, in the order of the declaration's scope. -/
structure SnapDecl where
  name : String
  params : List (String × KTy) := []
  isStruct : Bool
  /-- Each variant's fields, over the parameters by name: a struct's one is
  `mk`. A field's shape is under the binders of those before it. -/
  variants : List (String × Fields) := []
  /-- The declarations that contain each other, this one among them, in the
  order of their names (`types.group`); none for one that is alone. Their
  snapshot types are declared together. -/
  group : List String := []
  /-- Whether a field's type mentions the type itself or one of its group. -/
  recursive : Bool := false
  /-- The universe that the fields need at ordinary type arguments: 2 where
  one holds a record of typed memory, itself or through other declarations,
  and else 1. At other arguments the type is in the largest universe among
  this one and theirs. -/
  level : Nat := 1
  deriving DecidableEq, Inhabited

/-- The kernel's name of the type. No name a program declares has a dot or
a `#`, so none of these is one. -/
def SnapDecl.type (d : SnapDecl) : String := d.name ++ ".snap"

/-- The kernel's name of a variant's constructor. -/
def SnapDecl.ctor (d : SnapDecl) (v : String) : String :=
  d.type ++ ".mk" ++ if d.isStruct then "" else "#" ++ v

/-- The kernel's name of the definition that reads a struct's field. -/
def SnapDecl.get (d : SnapDecl) (f : String) : String := d.type ++ ".get#" ++ f

/-- The names of the types that the snapshot type is declared with, itself
among them. -/
def SnapDecl.members (d : SnapDecl) : List String :=
  if d.group.isEmpty then [d.name] else d.group

/-- A snapshot only keeps the used part of the declaration's telescope.
Keep the level indices of its remaining type parameters. -/
def SnapDecl.levelSlots (d : SnapDecl) : List (Nat × Nat) :=
  d.params.zipIdx.filterMap fun
    | ((_, .ty (.sort (.param j))), i) => some (i,j)
    | _ => none

def SnapDecl.levels (d : SnapDecl) : List ProofKernel.Univ :=
  (List.range (d.levelSlots.foldl (fun n p => max n (p.2 + 1)) 0)).map .param

def SnapDecl.arity (d : SnapDecl) : Option Nat :=
  if d.levels.isEmpty then none else some d.levels.length

/-- The kernel's name of case analysis into `Sort u`: the recursor, and for
a type that mentions itself or one of its group, whose recursor also takes
what is known of its parts, a definition by it. A level parameter stands for
a level above `Prop`, so there is one definition into `Prop` and one into
every level above, which takes that level last. `us` are the type's own
levels. -/
def SnapDecl.casesFn (d : SnapDecl) (u : ProofKernel.Univ) (us : List ProofKernel.Univ) : KTerm :=
  if !d.recursive then .constant (d.type ++ ".rec") (us ++ [u])
  else if u.isProp then .constant s!"{d.type}.cases#0" us
  else .constant s!"{d.type}.cases#1" (us ++ [u])

/-- The fields of each variant at arguments for the parameters. -/
def SnapDecl.variantsAt (d : SnapDecl) (args : List KTm) : List (String × Fields) :=
  let σ := (d.params.map (·.1)).zip args
  d.variants.map fun (v, fs) => (v, fs.instNames σ 0 1)

/-- What every instance of a declaration reaches (`types.class.send`):
`OneThread`, or some of its own type parameters and associated types of what
it is given. -/
structure Reached where
  oneThread : Bool := false
  parts : List Ty := []
  deriving BEq, Inhabited

/-- The declarations of a program over the kernel logic. -/
structure Program where
  env : Lean.Environment
  /-- A context already checked by the proof kernel, when checking a body against a replayed library. -/
  proofContext : Option ProofKernel.Admitted := none
  /-- A missing header denotes the original 64-bit corpus. -/
  pointerWidth? : Option Nat := none
  /-- How the target aligns scalars. -/
  scalarAlign : ScalarAlign := {}
  /-- Byte order of a scalar representation in the reference run. -/
  bigEndian : Bool := false
  /-- The standard library's declarations bound to the prelude's by
  language item (`core.check.bound`): each prelude inductive's name, with
  the library's declaration of it as elaboration lowered it. -/
  bound : List (String × BoundDecl) := []
  /-- The prelude's inductive types no program builds or takes apart:
  their constructors and recursor may not be named (`core.check.bound`). -/
  reserved : List String := []
  /-- The trait that is `std`'s language item `scope` (`core.check.enter`),
  if the program has it. -/
  scopeTrait : Option String := none
  /-- The trait that is `std`'s language item `scope_mut`: a scope entered
  through an exclusive hold (`core.check.enter`), if the program has it. -/
  scopeTraitMut : Option String := none
  /-- The traits that are `std`'s language items `during` and `during_mut`:
  scopes entered for a key that already exists (`core.check.enter.key`), if
  the program has them. -/
  duringTrait? : Option String := none
  duringTraitMut? : Option String := none
  /-- The struct that is `std`'s language item `one_thread`: a type that
  reaches it has no `Send` (`types.class.send`). -/
  oneThread : Option String := none
  /-- What each struct, enum and union reaches (`Program.withReached`). -/
  sendTable : Option (List (String × Reached)) := none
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
  fns : List (String × FnSig KTm KTy) := []
  /-- Erased functions that must have a body (RFC 0023). They call each
  other with no cycle (`fn.erase.body`). -/
  erasedFns : List (String × FnSig KTm KTy × Option (Stmt KTm KTy)) := []
  /-- The bodies of the functions that have one. -/
  bodies : List (String × Stmt KTm KTy) := []
  statics : List StaticDecl := []
  /-- The snapshot types of the structs, enums and unions that have one
  (`Program.withSnapshots`). -/
  snaps : List SnapDecl := []
  /-- A `Merged` is the tuple of its sides, as at run time
  (`core.check.merged`): set where bodies are lowered, never where they are
  checked. -/
  lentAsTuple : Bool := false

mutual
/-- `T` is the pattern `pat` with each of `vars` replaced, extending `σ`
(first-order matching). A const parameter stands for a const argument as a
type parameter stands for a type (`gen.impl.const`). -/
partial def matchTy (vars : List String) (σ : List (String × Ty)) : Ty → Ty → Option (List (String × Ty))
  | p@(.param a), T | p@(.const (.param a)), T@(.const _) =>
    if vars.contains a then
      match σ.lookup a with
      | some U => if U == T then some σ else none
      | none => some (σ ++ [(a, T)])
    else if T == p then some σ else none
  | .ptr p, .ptr T | .static p, .static T | .slice p, .slice T => matchTy vars σ p T
  | .array p n, .array T m => do matchTy vars (← matchTy vars σ (.const n) (.const m)) p T
  | .tuple ps .., .tuple Ts .. => matchTys vars σ ps Ts
  -- indices are disregarded: an implementation is selected by types alone
  -- (`gen.impl.coherence`), its index constraints checked after
  | .named n ps _ _, .named m Ts _ _ => if n == m then matchTys vars σ ps Ts else none
  | .fnPtr ms ps r, .fnPtr ns Ts R =>
    if ms == ns then matchTys vars σ (r :: ps) (R :: Ts) else none
  | .externFn ms ps r, .externFn ns Ts R =>
    if ms == ns then matchTys vars σ (r :: ps) (R :: Ts) else none
  | p, T => if p == T then some σ else none

partial def matchTys (vars : List String) (σ : List (String × Ty)) :
    List Ty → List Ty → Option (List (String × Ty))
  | [], [] => some σ
  | p :: ps, T :: Ts => do matchTys vars (← matchTy vars σ p T) ps Ts
  | _, _ => none
end

/-- A bound with its type parameters replaced by `types`, and the logical
variables of each replaced parameter (its snapshot type, model type, model
function, layout and exact type, `Kernel.typeVarContext`) replaced by `σ`'s terms
in its arguments, indices and bindings: a binding's logical type may name
them, as a receiver's snapshot type does (`core.ty.assoc`). -/
def Bound.substAt (b : Bound) (types : List (String × Ty)) (σ : List (String × KTm)) : Bound :=
  { b with args := b.args.map (·.subst types (KTm.subst σ) (KTy.subst σ)),
           indices := b.indices.map (KTm.subst σ),
           bindings := b.bindings.map fun (n, t) => (n, t.subst types (KTm.subst σ) (KTy.subst σ)) }

/-- The logical variables of the parameters `types` replaces by other type
parameters, renamed to theirs (`Bound.substAt`). A parameter replaced by
any other type keeps its variables: those sites substitute types alone. -/
def paramRenaming (types : List (String × Ty)) : List (String × KTm) :=
  types.flatMap fun (a, T) => match T with
    | .param b =>
      if a == b then [] else
        [(a, .var b), (modelName a, .var (modelName b)), (modelFnName a, .var (modelFnName b)),
         (layoutName a, .var (layoutName b))] ++ (exactNames a).zip ((exactNames b).map .var)
    | _ => []

/-- Breadth-first search with a bound on inheritance depth. All siblings at
one depth are processed before moving to the next depth. Pending entries
and visited bounds are stored in reverse order for constant-time insertion. -/
-- spec: core.check.trait core.check.evidence core.check.trait.acyclic
def walkBounds {α : Type} (key : α → Bound) (found : α → Bool) (parents : α → List α) :
    Nat → List α → List α → List Bound → List Bound × Option α
  | 0, _, _, seen => (seen.reverse, none)
  | depth + 1, [], pending, seen =>
    if pending.isEmpty then (seen.reverse, none)
    else walkBounds key found parents depth pending.reverse [] seen
  | depth + 1, b :: rest, pending, seen =>
    if found b then (seen.reverse, some b)
    else if seen.contains (key b) then walkBounds key found parents (depth + 1) rest pending seen
    else walkBounds key found parents (depth + 1) rest ((parents b).reverseAux pending) (key b :: seen)
termination_by depth current _ _ => (depth, current.length)

/-- The immediate supertraits of an applied bound, at its receiver, type
arguments and trait indices. -/
-- spec: core.check.trait
def Program.superBounds (P : Program) (T : Ty) (b : Bound) : List Bound :=
  match P.traits.find? (·.name == b.trait) with
  | some t =>
    let ι := (t.indices.map (·.1)).zip b.indices
    let types := ("Self", T) :: t.params.zip b.args
    t.supers.map fun S =>
      let S := S.substAt types (paramRenaming types)
      { S with indices := S.indices.map (KTm.subst ι) }
  | none => []

/-- A bound and its inherited applications in breadth-first order. In an
acyclic hierarchy no path visits more trait declarations than the program
contains. Multiple applications of one trait may occur at the same depth. -/
-- spec: core.check.trait core.check.trait.acyclic
def Program.closureAt (P : Program) (T : Ty) (b : Bound) : List Bound :=
  (walkBounds id (fun _ => false) (P.superBounds T) (P.traits.length + 1) [b] [] []).1

/-- The bound `J<args..>`, by its trait and arguments as written. -/
def Bound.isAt (J : String) (args : List Ty) (b : Bound) : Bool :=
  b.trait == J && b.args == args

/-- The traits a bound on `I` brings, by name: a cycle can give its bounds
larger arguments at every step, but names only finitely many traits. -/
def Program.boundClosure (P : Program) (I : String) : List String :=
  let supers (b : Bound) : List Bound := match P.traits.find? (·.name == b.trait) with
    | none => []
    | some t => t.supers.map fun S => { trait := S.trait }
  (walkBounds id (fun _ => false) supers (P.traits.length + 1) [{ trait := I }] [] []).1.map (·.trait)

/-- The index positions of a pattern type against a type of the same
structure, pairwise: each index of a struct, enum or union in `p` with the
one at the same place in `T`. -/
partial def indexPairs : Ty → Ty → List (KTm × KTm)
  | .ptr p, .ptr T | .static p, .static T | .slice p, .slice T | .array p _, .array T _ => indexPairs p T
  | .tuple ps .., .tuple Ts .. => (ps.zip Ts).flatMap fun (p, T) => indexPairs p T
  | .named _ ps is _, .named _ Ts js _ =>
    is.zip js ++ (ps.zip Ts).flatMap fun (p, T) => indexPairs p T
  | .fnPtr _ ps r, .fnPtr _ Ts R | .externFn _ ps r, .externFn _ Ts R =>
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
changes with it. `consts` are the terms of the implementation's const
parameters, which an index may name. -/
def implIndices (i : Impl) (ts : List Ty) (idx : Option (List KTm))
    (consts : List (String × KTm) := []) : Option (List (String × KTm)) := do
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
    guard (pairs.all fun (p, t) => p.subst (consts ++ σ) == t)
    pure σ

/-! ## Type keys (`logic.typeid`)

The trait the library binds to `Typed` has one member, the type's key, a
`TypeId`. The kernel computes it with `TypeKey.enc` over kernel terms
(`ktmKeys`), reading a type parameter's from its `Typed` dictionary. Two
ground types with the same key are the same type, their evidence aside
(`typeIdOf_inj`). -/

/-- Keys as kernel terms: `TypeId.Atom n` and `TypeId.App f x`. -/
def ktmKeys : TypeKey.KeyAlg KTm where
  atom n := .app (c "TypeId.Atom") (.nat n)
  app f x := apps (c "TypeId.App") [f, x]

theorem ktmKeys_lawful : ktmKeys.Lawful where
  atom_inj := by intro m n h; simp [ktmKeys, c] at h; exact h
  app_inj := by intro f x g y h; simp [ktmKeys, apps, c] at h; exact h
  atom_ne_app := by intro n f x h; simp [ktmKeys, apps, c] at h

/-- The key in a dictionary `w` of `Typed` for the type variable `a`: its
one field. -/
def typedKey (a : String) (w : KTm) : KTm :=
  let self := KTm.var (modelName a)
  apps (c "Typed.interface.rec" [1]) [self, .lam (.app (c "Typed.interface") self) (c "TypeId"),
    .lam (c "TypeId") (.bound 0), w]

/-- `T`'s key, a type parameter's read from its dictionary `dict`. -/
def typeIdOf (dict : String → KTm) (T : Ty) : Option KTm :=
  TypeKey.enc ktmKeys (fun a => some (typedKey a (dict a))) T

/-- Two ground types with the same key are the same type, whatever the
dictionaries, their evidence aside. -/
theorem typeIdOf_inj {d : String → KTm} {a b : Ty} {k : KTm}
    (ga : (TypeKey.genc ktmKeys a).isSome) (gb : (TypeKey.genc ktmKeys b).isSome)
    (ha : typeIdOf d a = some k) (hb : typeIdOf d b = some k) : TypeKey.bare a = TypeKey.bare b := by
  obtain ⟨ka, hka⟩ := Option.isSome_iff_exists.mp ga
  obtain ⟨kb, hkb⟩ := Option.isSome_iff_exists.mp gb
  have ea := TypeKey.enc_ground (fun x => some (typedKey x (d x))) a ka hka
  have eb := TypeKey.enc_ground (fun x => some (typedKey x (d x))) b kb hkb
  unfold typeIdOf at ha hb
  rw [ea] at ha; rw [eb] at hb
  cases ha; cases hb
  exact TypeKey.key_inj ktmKeys_lawful hka hkb

/-- Whether `T` has a key, its type parameters by `param` (`logic.typeid`). -/
partial def typedBy (param : String → Bool) : Ty → Bool
  | .param a => param a
  | .named _ ts [] _ => ts.all (typedBy param)
  | .int .. | .bool | .char | .float _ | .str | .never | .const (.lit _) => true
  | .ptr t | .static t | .array t (.lit _) | .slice t => typedBy param t
  | .tuple ts [] => ts.all (typedBy param)
  | _ => false

/-- Number distinct bounds of a family before substituting actual types.
Direct bounds come first so inherited bounds cannot shift their names. -/
def slotTrait (I : String) (n : Nat) : String :=
  if n == 0 then I else I ++ "$bound" ++ toString n

def boundSlots (P : Program) (q : TyParam) : List (String × Bound) :=
  let inherited := q.bounds.flatMap fun b => P.closureAt (.param q.name) b
  (q.bounds ++ inherited).foldl (fun acc b =>
    let family := acc.filter (fun x => x.2.trait == b.trait)
    if family.any (fun x => x.2.args == b.args) then acc
    else acc ++ [(slotTrait b.trait family.length, b)]) []

def boundKey (P : Program) (a I : String) (args : List Ty) : String :=
  let slots := (P.scope.find? (·.name == a)).toList.flatMap (boundSlots P)
  ((slots.find? (fun x => x.2.trait == I && x.2.args == args)).map Prod.fst).getD I

def Shape.asType : Shape → KTm
  | .scalar A | .proof A => A
  | s => .shapeTy s

/-- The type of the field that the condition `k` is on, where `k` counts. -/
def StructDecl.numberType (d : StructDecl) (k : Condition) : Option Ty := do
  let t ← d.fields.lookup k.field
  let some given := k.given | return t
  let (.param a, .named _ args ..) := (t, given) | none
  return (← (d.typeParams.zip args).find? (·.1.name == a)).2

/-- The declaration with each field's mention of a field before it made
the bound variable of that field (`Shape`), before any argument is put in
for a parameter: an argument's variable is never taken for a field. -/
def StructDecl.fieldsBound (d : StructDecl) : StructDecl :=
  { d with fields := d.fields.mapIdx fun j (f, T) =>
      let σ := (d.fields.take j).reverse.mapIdx fun i e => (e.1, KTm.bound i)
      let tm := KTm.instNames σ 0
      let lt := KTy.instNames σ 0
      (f, T.subst [] tm lt (Ev.mapAt (fun _ => tm) (fun _ => lt) 0)) }

/-- The declaration with each field's mention of a field before it made the
name kept for that field (`fieldName`), before any argument is put in for a
parameter. -/
def StructDecl.fieldsNamed (d : StructDecl) : StructDecl :=
  { d with fields := d.fields.mapIdx fun j (f, T) =>
      let σ := (d.fields.take j).map fun e => (e.1, KTm.var (fieldName e.1))
      let tm := KTm.subst σ
      let lt := KTy.subst σ
      (f, T.subst [] tm lt (Ev.mapAt (fun _ => tm) (fun _ => lt) 0)) }

/-- The record shape of a tuple or a payload: its components named by
position. -/
def positional (name : String) (shapes : List Shape) : Shape :=
  -- component `i`, written outside the record, is under the binders of
  -- the `i` components before it
  .record name (.ofList (shapes.mapIdx fun i s => (toString i, s.lift i 0)))

/-! ### The kernel type of a trait value type (`core.any.kernel`) -/

/-- The type mentions a type binder of one of the `k` trait value types it
stands in (`lvl` more were entered inside it). -/
partial def mentionsAnyBinder (k : Nat) (lvl : Nat) : Ty → Bool
  | .param n => (anyBinderDepth? n).any fun d => d ≥ lvl && d < lvl + k
  | .ptr t | .static t | .slice t | .array t _ => mentionsAnyBinder k lvl t
  | .tuple ts .. | .named _ ts _ _ | .assoc _ _ ts _ _ => ts.any (mentionsAnyBinder k lvl)
  | .fnPtr _ ps r | .externFn _ ps r => ps.any (mentionsAnyBinder k lvl) || mentionsAnyBinder k lvl r
  | .any bs _ body =>
    (bs.any fun b => b.1.any fun e => (e.2.1 ++ e.2.2.map Prod.snd).any (mentionsAnyBinder k (lvl + 1)))
      || mentionsAnyBinder k (lvl + 1) body
  | _ => false

/-- The skeleton of a part of a trait value type, `k` trait value types
in: every largest part that mentions no binder is a hole, collected in
order; the rest is written out. None where a part that mentions a binder
has a form not given a kernel type yet: a logical binder, an index term, a
logical type, or a const parameter. -/
partial def anySkeletonAt (k : Nat) (T : Ty) : StateT (List Ty) Option String := do
  -- a const argument is no type to abstract
  if let .const (.lit n) := T then return toString n
  if !T.isConst && !mentionsAnyBinder k 0 T then
    let holes ← get
    set (holes ++ [T])
    return s!"_{holes.length}"
  let list (ts : List Ty) : StateT (List Ty) Option String :=
    return ", ".intercalate (← ts.mapM (anySkeletonAt k))
  match T with
  | .param n => pure n
  | .ptr t => return s!"Ptr<{← anySkeletonAt k t}>"
  -- no program declares a type of this name
  | .static t => return s!"#static<{← anySkeletonAt k t}>"
  | .slice t => return s!"[{← anySkeletonAt k t}]"
  | .array t (.lit n) => return s!"[{← anySkeletonAt k t}; {n}]"
  | .tuple ts .. => return s!"({← list ts})"
  | .named n ts [] _ => return s!"{n}<{← list ts}>"
  | .assoc I N ts [] _ => return s!"{I}::{N}<{← list ts}>"
  | .fnPtr ms ps r => return s!"fn({← lent ms ps}) -> {← anySkeletonAt k r}"
  | .externFn ms ps r => return s!"extern fn({← lent ms ps}) -> {← anySkeletonAt k r}"
  | .any bs [] body => anySkeletonAny k bs body
  | _ => failure
where
  lent (ms : List Mode) (ts : List Ty) : StateT (List Ty) Option String := do
    let m : Mode → String
      | .val => ""
      | .shr => "&"
      | .mut => "&mut "
    return ", ".intercalate ((ms.zip (← ts.mapM (anySkeletonAt k))).map fun e => m e.1 ++ e.2)
  anySkeletonAny (k : Nat) (bs : List (List (String × List Ty × List (String × Ty)) × BinderMarks)) (body : Ty) :
      StateT (List Ty) Option String := do
    let binders ← bs.mapM fun (bounds, marks) => do
      let bounds ← bounds.mapM fun (I, args, bindings) => do
        let args ← args.mapM (anySkeletonAt (k + 1))
        let fixed ← bindings.mapM fun (n, t) => return s!"{n} = {← anySkeletonAt (k + 1) t}"
        return s!"{I}<{", ".intercalate (args ++ fixed)}>"
      return (if marks.maybeLinear then "?Discard + " else "") ++ (if marks.maybeLocal then "?Send + " else "") ++ " + ".intercalate bounds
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
  let tele (mk : KTerm → KTerm → KTerm) (body : KTerm) :=
    (List.range n).foldr (fun i b => mk (.sort (.param i)) b) body
  { name := anyConst skeleton
    levelParams? := some n
    type := tele .pi (.sort 1)
    value := tele .lam (.constant "PUnit" [1])
    opaqueBody := true }

/-- The kernel's constant for the key of the `static mut` named `x`. -/
def staticKey (x : String) : String := s!"Static#{x}"

/-- Which static `x` is, a number of which nothing is known
(`static.mut.handle`): a definition whose body the kernel does not unfold.
So no proof shows that two statics are one, or that they are not. -/
def staticKeyDefinition (x : String) (i : Nat) : ProofKernel.Definition :=
  { name := staticKey x, type := .constant "Nat" [], value := .nat (toString i), opaqueBody := true }

/-! ## Array and slice contents (RFC 0031) -/

/-- `List E`, the prelude's list (`Lists.listInductive`), the logical
twin of array and slice contents, for `E` in `Sort u`. In all of these `u`
is the level of the elements' type (`Program.typeLevel`), and the list and
the sequence are at that level too. -/
def listTy (u : ProofKernel.Univ) (E : KTm) : KTm := .app (c "List" [u]) E

/-- `List.length E l`. -/
def listLen (u : ProofKernel.Univ) (E l : KTm) : KTm := apps (c "List.length" [u]) [E, l]

/-- An array's length as a term. -/
def lenTm : Len → KTm
  | .lit n => .nat n
  | .param x => .var x

/-- What an array's snapshot proves of its list: `fun l => len E l = n`. -/
def arrayRange (u : ProofKernel.Univ) (E n : KTm) : KTm :=
  .lam (listTy u E) (apps (c "Eq" [1]) [c "Nat", listLen u (E.lift 1 0) (.bound 0), n.lift 1 0])

/-- A sequence's snapshot type: its list of elements of snapshot type `E`
with the proof that `R` holds of it, as an integer's snapshot is its value
with the proof of its range. -/
def seqTy (u : ProofKernel.Univ) (E R : KTm) : KTm := apps (c "PSigma" [u, 0]) [listTy u E, R]

/-- The list of a sequence's snapshot `x`. -/
def seqList (u : ProofKernel.Univ) (E R x : KTm) : KTm := apps (c "PSigma.fst" [u, 0]) [listTy u E, R, x]

/-- The proof a sequence's snapshot `x` carries, of `R` at its list. -/
def seqProof (u : ProofKernel.Univ) (E R x : KTm) : KTm := apps (c "PSigma.snd" [u, 0]) [listTy u E, R, x]

/-- A sequence's snapshot from its list `l` and a proof `h` of `R l`. -/
def seqMk (u : ProofKernel.Univ) (E R l h : KTm) : KTm := apps (c "PSigma.mk" [u, 0]) [listTy u E, R, l, h]

/-- The snapshot type of an array of `n` elements of snapshot type `E`: its
list with the proof of its length. -/
def arrayTy (u : ProofKernel.Univ) (E n : KTm) : KTm := seqTy u E (arrayRange u E n)

/-- The list of an array's snapshot `x`. -/
def arrayList (u : ProofKernel.Univ) (E n x : KTm) : KTm := seqList u E (arrayRange u E n) x

/-- The width of `usize` that snapshots are stated at (`Decls.usize`). -/
def Program.usize (P : Program) : Nat := P.pointerWidth?.getD 64

/-- `usize`'s largest value. -/
def Program.usizeMax (P : Program) : Nat := 2 ^ P.usize - 1

/-- What the const parameter `a` brings into `L` (`core.check.const`): the
number, and the proof that it fits `usize`. The number is a `Nat`, as an
array's length and an index of a type are, so that the types of a use are
the ones written with its argument. -/
def constVarContext (P : Program) (a : String) : List (String × KTy) :=
  [(a, .ty (c "Nat")), (fitsVar a, .ty (.app (c (fitsName P.usize false)) (.var a)))]

/-- What a const parameter `a` replaced by the argument `n` puts for those
variables. -/
def constVarTerms (P : Program) (a : String) : Len → List (String × KTm)
  | .lit n => [(a, .nat n), (fitsVar a, embed (numeralLe n P.usizeMax))]
  | .param b => [(a, .var b), (fitsVar a, .var (fitsVar b))]

/-- The terms for the const parameters among those `σ` replaces. -/
def constTerms (P : Program) (σ : List (String × Ty)) : List (String × KTm) :=
  σ.flatMap fun
    | (a, .const n) => constVarTerms P a n
    | _ => []

/-- What a slice's snapshot proves of its list: its length fits `usize`
(`core.check.len`), so that `len(&p)` has a `usize` content. -/
def sliceRange (width : Nat) (u : ProofKernel.Univ) (E : KTm) : KTm :=
  .lam (listTy u E) (.app (c (fitsName width false)) (listLen u (E.lift 1 0) (.bound 0)))

/-- The snapshot type of a slice of elements of snapshot type `E`. -/
def sliceTy (width : Nat) (u : ProofKernel.Univ) (E : KTm) : KTm := seqTy u E (sliceRange width u E)

/-- A text snapshot retains a proof of UTF-8 validity in addition to
the bound on its byte length. Both facts erase with the proof. -/
def textValid (xs : KTm) : KTm := apps (c "Bytes.remaining") [xs, .nat 0]

def textFits (width : Nat) (xs : KTm) : KTm :=
  .app (c (fitsName width false)) (listLen 1 (intTy 8 false) xs)

def textRange (width : Nat) : KTm :=
  .lam (listTy 1 (intTy 8 false)) (andProp (textFits width (.bound 0)) (textValid (.bound 0)))

/-- `f` applied to each element of `l : List E`, a `List M`, by the list's
recursor, for `E` in `Sort u` and `M` in `Sort v`. `E`, `M` and `f` are
closed under the binders it adds. -/
def listMap (u v : ProofKernel.Univ) (E M f l : KTm) : KTm :=
  apps (c "List.rec" [u, v])
    [E, .lam (listTy u E) (listTy v M), .app (c "List.Nil" [v]) M,
     .lam E (.lam (listTy u E) (.lam (listTy v M) (apps (c "List.Cons" [v]) [M, .app f (.bound 2), .bound 0]))),
     l]

def fuel : Nat := 64

/-! ## Exact types (`core.type.exact`) -/

/-- What a built-in form of type is named by in an exact type. A name of a
declaration is 256 or more (`nameNumber`). -/
inductive ExactHead where
  | int | bool | char | float | str | never | ptr | slice | array | tuple
  | fnPtr | externFn | any | logical | proof | static

def ExactHead.number : ExactHead → Nat
  | .int => 2 | .bool => 3 | .char => 4 | .float => 5 | .str => 6 | .never => 7 | .ptr => 8
  | .array => 9 | .slice => 10 | .tuple => 11 | .fnPtr => 12 | .externFn => 13 | .any => 14
  | .logical => 15 | .proof => 16 | .static => 17

/-- A path as a number, 256 or more: its UTF-8 bytes in base 256, after a 1. -/
def nameNumber (path : String) : Nat :=
  path.toUTF8.data.toList.foldl (fun n b => 256 * n + b.toNat) 1

/-- The variable for part `n` of the tuple types around a type, counted from
the outermost. -/
def partName (n : Nat) : String := s!"%part{n}"

/-- `fun x : A => b`, where `b` mentions `x` as a variable. -/
def lamName (x : String) (A b : KTm) : KTm := .lam A ((b.lift 1 0).instNames [(x, .bound 0)] 0)

/-- The parts of the tuple types around a type that the exact types of its
arguments are functions of. -/
structure Around where
  /-- The type that holds them, `()` where there are none. -/
  type : KTm := unitTy
  /-- Each with its variable, its snapshot type, which may mention those
  before it, and what it is in `type`'s value, the variable `%around`. -/
  parts : List (String × KTm × KTm) := []
  /-- The number of parts of the tuple types around the type, held or not. -/
  next : Nat := 0

def Around.isPart (_ : Around) (x : String) : Bool := x.startsWith "%part"

/-- `t`, which may mention the parts, as a function of `type`. -/
def Around.close (Γ : Around) (t : KTm) : KTm :=
  let over := Γ.parts.foldr (fun (x, A, _) b => lamName x A b) t
  lamName "%around" Γ.type (apps over (Γ.parts.map (·.2.2)))

/-- `Γ` with one more part, of the snapshot type `A` in the universe `u`: the
pairs of a value of `Γ` and one of `A` there. -/
def Around.extend (Γ : Around) (x : String) (A : KTm) (u : Nat) : Around :=
  let A' := Γ.close A
  let of (f : String) : KTm := apps (c f [1, u]) [Γ.type, A', .var "%around"]
  { Γ with
    type := apps (c "PSigma" [1, u]) [Γ.type, A']
    parts := Γ.parts.map (fun (y, B, t) => (y, B, t.subst [("%around", of "PSigma.fst")]))
      ++ [(x, A, of "PSigma.snd")] }

/-- The arguments of `n<..; is..>` that are values and no proofs, each with
the type its parameter has as the declaration writes it. -/
def valueArgs (P : Program) (n : String) (is : List KTm) : List (KTy × KTm) :=
  match P.structs.find? (·.name == n) with
  | some d => (d.indices.zip is).filterMap fun ((x, A), t) =>
      if d.proofIndices.contains x then none else some (A, t)
  | none => []

/-- `T` mentions the variable `x`, a part of a tuple type around it, other
than in an argument that is a proof (`mach.type`). -/
partial def namesPart (P : Program) (x : String) (T : Ty) : Bool :=
  let term (t : KTm) : Bool := t.anyVar (· == x)
  match T with
  | .ptr t | .static t | .slice t | .array t _ => namesPart P x t
  | .tuple ts _ => ts.any (namesPart P x)
  | .named n ts is _ => ts.any (namesPart P x) || (valueArgs P n is).any (term ·.2)
  | .assoc _ _ ts is _ => ts.any (namesPart P x) || is.any term
  | .fnPtr _ ps r | .externFn _ ps r => (r :: ps).any (namesPart P x)
  | .logical A f => A.anyVar (· == x) || f.mentions "" (·.anyVar (· == x)) (·.anyVar (· == x))
  | .any bs ls body => (bs.any fun b => b.1.any fun e => (e.2.1 ++ e.2.2.map Prod.snd).any (namesPart P x)) ||
      ls.any (·.anyVar (· == x)) || namesPart P x body
  | _ => false

/-- For each part of the tuple type `(Ts..)` the parts before it that it
names, as positions. A part that is a proof is never named. The variables of
the parts are numbered from `n`. -/
def partsNamed (P : Program) (n : Nat) (Ts : List Ty) (proofs : List Nat) : List (List Nat) :=
  (List.range Ts.length).map fun i =>
    let T := tupleElement Ts i fun k => partName (n + k)
    (List.range i).filter fun j => !proofs.contains j && namesPart P (partName (n + j)) T

/-- A logical type as a term. -/
def KTy.asType : KTy → KTm
  | .ty A => A
  | .snap s => s.asType
  | .defined A _ => A.asType
  | .none => .unrepresented "this logical type"

def KTy.vars : KTy → List String
  | .ty A => A.vars
  | .snap s => s.vars
  | .none => []
  | .defined A v => A.vars ++ v.vars

/-- The target's largest size of a value, `isize::MAX`. -/
def Program.maxSize (P : Program) : Nat := 2 ^ (P.usize - 1) - 1

/-- The type of a layout at a target whose largest size of a value is
`maxSize`. -/
def layoutType (maxSize : Nat) : KTm := .app (c "Layout") (.nat maxSize)

/-- The constructor `v` of the inductive type `M`, at `M`'s arguments. -/
private def ctorOf (v : String) : KTm → KTm
  | .app f a => .app (ctorOf v f) a
  | .const I us => .const (I ++ "." ++ v) us
  | M => M

/-- The structs and enums a type mentions, in every position. -/
partial def mentioned : Ty → List String
  | .named n Ts _ _ => n :: Ts.flatMap mentioned
  | .tuple Ts .. | .assoc _ _ Ts _ _ => Ts.flatMap mentioned
  | .array T _ | .slice T | .ptr T | .static T | .any _ _ T => mentioned T
  | _ => []

/-- The structs and enums whose values a value of the type holds, in its
fields' types as they are written: not what a pointer points at. -/
partial def heldBy : Ty → List String
  | .named n Ts _ _ => n :: Ts.flatMap heldBy
  | .tuple Ts .. => Ts.flatMap heldBy
  -- the snapshot of a handle is that of the value it refers to
  | .array T _ | .slice T | .static T => heldBy T
  | _ => []

/-- Whether a value of the type holds one of an associated type, whose
struct or enum the type as it is written does not name. -/
partial def holdsProjection : Ty → Bool
  | .assoc .. => true
  | .named _ Ts _ _ | .tuple Ts .. => Ts.any holdsProjection
  | .array T _ | .slice T | .static T => holdsProjection T
  | _ => false

/-- The types of the fields of the struct or enum `n`, as it declares them. -/
def Program.fieldTypes (P : Program) (n : String) : List Ty :=
  match P.structs.find? (·.name == n), P.enums.find? (·.name == n) with
  | some d, _ => d.parts
  | _, some d => d.variants.flatMap (·.2)
  | _, _ => []

/-- The structs and enums that the fields of those in `start` name,
themselves or through the fields of the declarations they name. `names`
says what a field's type names. -/
def Program.reached (P : Program) (names : Ty → List String) (start : List String) :
    List String := Id.run do
  let mut seen : List String := []
  let mut next := start
  for _ in [:P.structs.length + P.enums.length + 1] do
    let found := (next.flatMap P.fieldTypes).flatMap names
    next := found.eraseDups.filter (!seen.contains ·)
    seen := seen ++ next
  seen

/-- Whether the fields of the struct or enum `n` mention it, themselves or
through the fields of the declarations they mention. -/
def Program.mentionsItself (P : Program) (n : String) : Bool :=
  (P.reached mentioned [n]).contains n

/-- Whether a value of type `T` may hold one of a struct with its own model,
in a field or an element at any depth. One of an associated type may: a
declaration does not say which type that is at its arguments. -/
def Program.holdsOwn (P : Program) (T : Ty) : Bool :=
  let own := (P.structs.filter (·.own.isSome)).map (·.name)
  let here := heldBy T
  let held := here ++ P.reached heldBy here
  !own.isEmpty && (held.any own.contains || holdsProjection T ||
    held.any fun n => (P.fieldTypes n).any holdsProjection)

/-- Whether a walk in the fields of the types `inside` is in those of `T`
already: at the same arguments, or at others when its declaration mentions
itself, as `struct P<T> { next: Ptr<P<(T, T)>> }` never comes back to the
same type. -/
def Program.within (P : Program) (inside : List Ty) (T : Ty) : Bool :=
  inside.contains T || match T with
    | .named n .. => inside.any (match · with
        | .named m .. => m == n
        | _ => false) && P.mentionsItself n
    | _ => false

/-- The name evidence gives to what proves `Typed` of a concrete type: the
type's own structure, which no implementation declares (`logic.typeid`,
`core.check.evidence`). Its one type is the receiver. -/
def typedImplName : String := "typed.structure"

/-- The name of the built-in implementation of `Scope` for tuples of `n`
scopes (`gen.scope.tuple`), by which evidence names it. -/
def tupleScopeImplName (n : Nat) : String := s!"scope.tuple.{n}"

/-- The name of the function that runs the member `m` (`enter` or `exit`)
of the built-in implementation of `Scope` for tuples of `n` scopes
(`gen.scope.tuple`). -/
def tupleScopeName (n : Nat) (m : String) : String := s!"{tupleScopeImplName n}.{m}"

/-- The implementation `tupleScopeImplName n` names (`gen.scope.tuple`):
for the tuple of its `n` parameters, each bounded by `Scope`. Each
associated type is the tuple of the components', at the components of the
key where it has one. Its logical members have no term here. -/
def Program.tupleScopeImpl (P : Program) (name : String) : Option Impl := do
  let I ← P.scopeTrait
  let ["scope", "tuple", n] := name.splitOn "." | none
  let n ← n.toNat?
  guard (n ≥ 2 && name == tupleScopeImplName n)
  let t ← P.traits.find? (·.name == I)
  let names := (List.range n).map fun j => s!"A{j}"
  let ty : Ty := .tuple (names.map .param)
  let keys (N : String) : List String :=
    (List.range ((t.assocParams.lookup N).getD []).length).map fun l => s!"k{l}"
  pure {
    name, ty, trait := I
    typeParams := names.map fun a => { name := a, bounds := [{ trait := I }], maybeLinear := true, maybeLocal := true }
    witness := .unrepresented "the logical members of a tuple of scopes"
    assocTys := t.assocs.map fun N => (N, .tuple (names.zipIdx.map fun (a, j) =>
      .assoc I N [.param a] ((keys N).map fun k => .field (.var k) (toString j)) [.bound (.param a) 0 []]))
    assocBinders := t.assocs.map fun N => (N, keys N)
    members := ["enter", "exit"].map fun m => (m, tupleScopeName n m) }

/-- `Drop`: the trait whose member lets a value go (`core.ctx.drop`). -/
def Program.dropTrait (P : Program) : Option TraitDecl :=
  P.traits.find? (·.members.any (·.2.dropDef))

/-- The name evidence gives to what proves `Drop` of a type that is `Discard`
and has no implementation of its own (`values.drop.discard`): its values go
with no permission, and give nothing. Its one type is the receiver. -/
def discardImplName : String := "drop.discard"

/-- The name of that implementation's function. -/
def discardDropName : String := "drop.discard.drop"

/-- The implementation `discardImplName` names. -/
def Program.discardImpl (P : Program) (name : String) : Option Impl := do
  guard (name == discardImplName)
  let t ← P.dropTrait
  pure {
    name, ty := .param "T", trait := t.name, typeParams := [{ name := "T" }]
    witness := .unrepresented "the dictionary of a built-in implementation"
    assocTys := t.assocs.map (·, .tuple [])
    members := t.members.map fun (m, _) => (m, discardDropName) }

/-- The implementation evidence names (`core.check.evidence`): one the
program declares, or a built-in one, for tuples of scopes or for the `Drop`
of a type that is `Discard`. -/
def Program.implNamed (P : Program) (m : String) : Option Impl :=
  P.tupleScopeImpl m <|> P.discardImpl m <|> P.impls.find? (·.name == m)

/-- The program inside the body of a trait value type with these binders:
each binder a type parameter so bounded (`gen.any.class`), the names of
enclosing binders one level further out. -/
def Program.inAny (P : Program) (bs : List (List (String × List Ty × List (String × Ty)) × BinderMarks)) : Program :=
  { P with scope := P.scope.map (fun p => { p with name := anyBinderIn p.name }) ++
      bs.mapIdx fun i (bounds, marks) =>
        { name := anyBinder 0 i, bounds := bounds.map fun (I, args, bindings) => { trait := I, args, bindings }, maybeLinear := marks.maybeLinear, maybeLocal := marks.maybeLocal } }

/-- The evidence for the bounds of a type's own `drop`, `sig`: what the type
holds at `args`, and for a bound `Drop` that only its `drop` has, the built-in
one. -/
def dropEvidence (params : List TyParam) (args : List Ty) (es : List Ev) (sig : FnSig KTm KTy) : List Ev :=
  let own := evidenceFor params es
  sig.typeParams.flatMap fun q =>
    let held := (own.lookup q.name).getD []
    let arg := ((sig.typeParams.map (·.name)).zip args).lookup q.name
    held ++ (q.bounds.drop held.length).map fun _ => .impl discardImplName arg.toList [] []

/-- The bound slots `slots` (`boundSlots`) with each after the slots of the
applications its trait's interface takes the dictionaries of
(`TraitDecl.superDicts`), otherwise in order, so that each dictionary's type
names only dictionaries before it. -/
partial def slotOrder (P : Program) (slots : List (String × Bound)) : List (String × Bound) :=
  let needs (b : Bound) : List String :=
    match P.traits.find? (·.name == b.trait) with
    | some t => t.superDicts.map (·.trait)
    | none => []
  let rec visit (fuel : Nat) (s : String × Bound) (out : List (String × Bound)) :
      List (String × Bound) :=
    if out.any (·.1 == s.1) then out
    else match fuel with
      | 0 => out ++ [s]
      | fuel + 1 =>
        let out := (needs s.2).foldl (fun out n =>
          match slots.find? (·.2.trait == n) with
          | some c => visit fuel c out
          | none => out) out
        if out.any (·.1 == s.1) then out else out ++ [s]
  slots.foldl (fun out s => visit slots.length s out) []

/-- Two independent universe parameters per mark. Fixed associated
types use their binding and introduce no parameters (core.level). -/
def Program.levelVars (P : Program) : List String := Id.run do
  let mut vars := (P.scope.filter (·.anyLevel)).map (·.name)
  for q in P.scope do
    for (key, b) in slotOrder P (boundSlots P q) do
      if let some t := P.traits.find? (·.name == b.trait) then
        for n in t.assocs do
          if t.markedAssocs.contains n && (b.bindings.lookup n).isNone then
            vars := vars ++ [assocName q.name key n]
  return vars.flatMap fun x => [x, modelName x]


private def putLevel (σ : List ProofKernel.Univ) : ProofKernel.Univ → ProofKernel.Univ
  | .num n => .num n
  | .param i => σ[i]?.getD (.param i)
  | .succ a => .succ (putLevel σ a)
  | .max a b => .max (putLevel σ a) (putLevel σ b)

mutual
def KTm.atLevels (σ : List ProofKernel.Univ) : KTm → KTm
  | .sort u => .sort (putLevel σ u)
  | .const n us => .const n (us.map (putLevel σ))
  | .app f a => .app (f.atLevels σ) (a.atLevels σ)
  | .lam d b => .lam (d.atLevels σ) (b.atLevels σ)
  | .pi d b => .pi (d.atLevels σ) (b.atLevels σ)
  | .letE A v b => .letE (A.atLevels σ) (v.atLevels σ) (b.atLevels σ)
  | .field t f => .field (t.atLevels σ) f
  | .setField t f v => .setField (t.atLevels σ) f (v.atLevels σ)
  | .record s vs => .record (s.atLevels σ) (vs.atLevels σ)
  | .variant s v vs => .variant (s.atLevels σ) v (vs.atLevels σ)
  | .isBool t b => .isBool (t.atLevels σ) b
  | .shapeTy s => .shapeTy (s.atLevels σ)
  | .cases s t R u arms => .cases (s.atLevels σ) (t.atLevels σ) (R.atLevels σ) (putLevel σ u) (arms.atLevels σ)
  | .model t R => .model (t.atLevels σ) (R.atLevels σ)
  | t => t
def KTms.atLevels (σ : List ProofKernel.Univ) : KTms → KTms
  | .nil => .nil
  | .cons t rest => .cons (t.atLevels σ) (rest.atLevels σ)
def Shape.atLevels (σ : List ProofKernel.Univ) : Shape → Shape
  | .scalar A => .scalar (A.atLevels σ)
  | .proof A => .proof (A.atLevels σ)
  | .record n fs => .record n (fs.atLevels σ)
  | .named n as => .named n (as.atLevels σ)
def Fields.atLevels (σ : List ProofKernel.Univ) : Fields → Fields
  | .nil => .nil
  | .cons f s rest => .cons f (s.atLevels σ) (rest.atLevels σ)
end

private def resultSort : KTerm → ProofKernel.Univ
  | .pi _ b => resultSort b
  | .sort u => u
  | _ => 1

mutual
/-- Read the sort declared for a type head, substituting the levels of
this use. The kernel subsequently checks the resulting application. -/
def Program.typeLevel (P : Program) : KTm → ProofKernel.Univ
  | .var n =>
    let xs := P.levelVars
    if xs.contains n then .param (xs.idxOf n) else 1
  | .app f _ => P.typeLevel f
  | .lam _ b => P.typeLevel b
  | .pi a b =>
    let u := P.typeLevel b
    match u with
    | .num 0 => 0
    | _ => (P.typeLevel a).join u
  | .const "PSigma" [u, v] => (u.join v).join 1
  | .const n us =>
    if let some i := P.inductives.find? (·.name == n) then putLevel us (resultSort i.type)
    else if let some d := P.definitions.find? (·.name == n) then putLevel us (resultSort d.type)
    else 1
  | .sort u => .succ u
  | .shapeTy s => P.shapeLevel s
  | _ => 1

def Program.shapeLevel (P : Program) : Shape → ProofKernel.Univ
  | .scalar t => P.typeLevel t
  | .proof _ => 0
  | .record _ fs => P.fieldsLevel fs
  | .named n args => match P.snaps.find? (·.name == n) with
    | some d =>
      let us := P.argLevels args
      d.levelSlots.foldl (fun u (i, _) => u.join (us[i]?.getD 1)) d.level
    | none => 1

def Program.argLevels (P : Program) : KTms → List ProofKernel.Univ
  | .nil => []
  | .cons t ts => P.typeLevel t :: P.argLevels ts

def Program.fieldsLevel (P : Program) : Fields → ProofKernel.Univ
  | .nil => 1
  | .cons _ s fs => (P.shapeLevel s).join (P.fieldsLevel fs)
end

def Program.interfaceAt (P : Program) (t : TraitDecl) (self : KTm) (args assocs dicts : List KTm) : KTm :=
  if t.markedParams.isEmpty && t.markedAssocs.isEmpty then t.dictTy self args assocs dicts else
  let params := (("Self" :: t.params).zip (self :: args)).filter (fun (n,_) => t.markedParams.contains n)
  let associated := (t.assocs.zip assocs).filter (fun (n,_) => t.markedAssocs.contains n)
  let levels := (params ++ associated).map (fun (_,x) => P.typeLevel x)
  applyInterface (t.interface.atLevels levels) (self :: args ++ assocs ++ dicts)

/-- Instantiate a signature's universes before inserting the caller's terms. -/
private def substLogical (P : Program) (params : List TyParam) (σ : List (String × KTm))
    (A : KTy) : KTy :=
  let us := { P with scope := params }.levelVars.map fun x =>
    ((σ.lookup x).map P.typeLevel).getD 1
  match A with
  | .ty a => .ty ((a.atLevels us).subst σ)
  | _ => A.subst σ
/-- The modes of a function pointer's parameters as one number, in base 3
after a 1. -/
def modesNumber (ms : List Mode) : Nat :=
  ms.foldl (fun n m => 3 * n + (match m with | .val => 0 | .shr => 1 | .mut => 2)) 1

/-- A type parameter or an associated type of one, which can use either a bound
or a blanket implementation (`core.check.evidence`). -/
def isAbstract : Ty → Bool
  | .param _ | .assoc _ _ (.param _ :: _) _ _ => true
  | _ => false

/-- Arrays and tuples inherit an ownership class from every component.
Their finite syntax can be traversed independently of declaration expansion. -/
def structuralClass (leaf : Ty → Bool) : Ty → Bool
  | .array t _ => structuralClass leaf t
  | .tuple ts _ => ts.all (structuralClass leaf)
  | t => leaf t

mutual
/-- Instantiate an associated type's declared bounds at a particular receiver;
`own` are the values of its logical parameters. -/
partial def assocRequirements (P : Program) (t : TraitDecl) (N : String) (recv : Ty)
    (args : List Ty) (idx : List KTm) (own : List KTm := []) : List Bound :=
  let ι := (t.indices.map (·.1)).zip idx
  t.assocBounds.filterMap fun (name, b) =>
    if name != N then none else
      let types := ("Self", recv) :: t.params.zip args
      let given := (((t.assocParams.lookup N).getD []).map (·.1)).zip own
      let b := b.substAt types (paramRenaming types ++ given)
      some { b with args := b.args.map (normTy P), indices := b.indices.map (KTm.subst ι) }

/-- `T` implements `I<args..; idx..>` by the bounds in scope
(`core.check.trait`): a type parameter by a declared bound or one it
brings, an associated type of one by a bound its trait declares on it, at
the same indices. Without `idx` the indices are not asked about. No
implementation is looked for: a concrete type implements a trait only by
the evidence a program gives (`core.check.evidence`). -/
partial def implementsTy (P : Program) (T : Ty) (I : String) (args : List Ty := [])
    (idx : Option (List KTm) := none) : Bool :=
  -- a use gives every index of the trait
  idx.all (fun js => (P.traits.find? (·.name == I)).all (·.indices.length == js.length)) &&
  match T with
  | .param a => P.scope.any fun q => q.name == a && q.bounds.any fun b =>
      (P.closureAt T b).any fun c => c.trait == I && c.args == args &&
        idx.all (c.indices == ·)
  | .assoc J N ((.param a) :: js) own _ =>
    let recv : Ty := .param a
    (P.traits.find? (·.name == J)).any fun t =>
      t.indices.isEmpty && t.params.length == js.length && implementsTy P recv J js (some []) &&
        (assocRequirements P t N recv js [] own).any fun b =>
          (P.closureAt T b).any fun c => c.trait == I && c.args == args && idx.all (c.indices == ·)
  | _ => false

/-- The logical variables an implementation's logical bindings name, of its
parameters `params` and of their associated types, are instantiated together
with its indices: each one's snapshot type, model type, model function,
layout and exact type (`typeVarTerms`), and each bound's dictionary (`evDict`). `evs` is
the evidence of each parameter's bounds, by which its associated types and
dictionaries are read. Only compute the terms actually mentioned by these
bindings. -/
partial def bindingTerms (P : Program) (σ : List (String × Ty)) (ι : List (String × KTm))
    (params : List TyParam) (evs : List (String × List Ev)) (bindings : List Ty) : List (String × KTm) :=
  let mentions (p : String → Bool) := bindings.any fun
    | .logical A f => A.anyVar p || f.mentions "" (·.anyVar p) (·.anyVar p)
    | _ => false
  let image (T : Ty) : KTm := imageWith P (shapeWithin P fuel) T
  let model (T : Ty) : KTm := modelWith P (shapeWithin P fuel) (modelWithin P fuel) T
  let ofType (v : String) (T : Ty) : List (String × (Unit → KTm)) :=
    (v, fun _ => image T) :: (modelName v, fun _ => model T) ::
      (modelFnName v, fun _ => modelFnWith P (shapeWithin P fuel) (modelWithin P fuel) [] fuel T) ::
      (layoutName v, fun _ => layoutTerm P T) :: exactTerms P v T
  -- one with logical parameters of the types `Us` is a function of them
  let terms := fun (v, T, (Us : List Ty)) =>
    (ofType v T).filterMap fun (x, t) =>
      if mentions (· == x) then some (x, Us.foldr (fun U b => .lam (model U) b) (t ())) else none
  let every (v : String) (T : Ty) : List (String × KTm) := (ofType v T).map fun (x, t) => (x, t ())
  ι ++ constTerms P σ ++ (σ.filter (!·.2.isConst)).flatMap fun (a, T) =>
    let slots := if !mentions (·.startsWith (a ++ "::")) then [] else
      (params.filter (·.name == a)).flatMap fun q => (boundSlots P q).map fun (key, formal) =>
        (key, formal.subst σ, P.slotEv q ((evs.lookup a).getD []) formal)
    let dicts := slots.filterMap fun (key, _, e) =>
      if mentions (· == dictName a key) then (e.bind (evDict P every)).map ((dictName a key, ·)) else none
    let assocs := slots.flatMap fun (key, b, e) =>
      (P.traits.filter (·.name == b.trait)).flatMap fun t => t.assocs.map fun N =>
        let Us := P.assocIndexTys t N T b.args e
        (assocName a key N, .assoc b.trait N (T :: b.args) (boundIndices Us.length) e.toList, Us)
    dicts ++ ((a, T, []) :: assocs).flatMap terms

/-- `T` meets the bound `b`: it implements the trait, at the bound's indices
when `indexed`, and each associated type the bound fixes is that type
(`core.check.trait`, `core.ty.assoc`). -/
partial def meets (P : Program) (T : Ty) (b : Bound) (indexed : Bool := true) : Bool :=
  implementsTy P T b.trait b.args (if indexed then some b.indices else none) &&
    b.bindings.all fun (n, u) => normTy P (.assoc b.trait n (T :: b.args) [] []) == normTy P u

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
  | .static T => .static (normTyIn P seen T)
  | .array T n => .array (normTyIn P seen T) n
  | .slice T => .slice (normTyIn P seen T)
  | .tuple Ts ps => .tuple (Ts.map (normTyIn P seen)) ps
  | .named n ts is es =>
    let ts := ts.map (normTyIn P seen)
    if P.lentAsTuple && (P.structs.find? (·.name == n)).any (·.merged) then .tuple ts
    else .named n ts is es
  | .fnPtr ms ps r => .fnPtr ms (ps.map (normTyIn P seen)) (normTyIn P seen r)
  | .externFn ms ps r => .externFn ms (ps.map (normTyIn P seen)) (normTyIn P seen r)
  | .any bs ls body => .any bs ls (normTyIn P seen body)
  | .logical A f => .logical A (normForm P seen f)
  | .assoc I N ts is es =>
    let ts := ts.map (normTyIn P seen)
    match ts with
    | recv :: args =>
      match recv with
      | .param _ =>
        let me : Ty := .assoc I N ts is es
        if seen.contains me then me
        else
          let seen := seen ++ [me]
          match fixedBy P seen recv I N args with
          | some T => normTyIn P seen T
          | none =>
            -- An explicit blanket witness can now reduce here too.
            match es with
            | [e@(.impl m types idx reqs)] => ((P.evAssoc e recv I args N is m types idx reqs).map
                (normTyIn P seen)).getD me
            | _ => me
      | _ =>
        match es with
        -- by its evidence (`core.check.evidence`): the implementation's
        -- definition, once the evidence proves the receiver meets the trait
        | [e@(.impl m types idx reqs)] =>
          match P.evAssoc e recv I args N is m types idx reqs with
          | some T => normTyIn P seen T
          | none => .assoc I N ts is es
        -- a bound's stays abstract, and so does one without evidence: no
        -- implementation is looked for
        | _ => .assoc I N ts is es
    | [] => .assoc I N ts is es
  | T => T

/-- The form of a type of the logic with everything done that `Snap` and
`ModelOf` do at a type that is known (`types.logical.snapshot`,
`types.logical.model.structural`): two types of the logic are one type if
they are one to proofs and their forms are one here (`core.type.logical`).
`seen` also bounds how often a struct's own model names another's. -/
partial def normForm (P : Program) (seen : List Ty) : Form KTm KTy → Form KTm KTy
  | .plain => .plain
  | .parts fs => .parts (fs.map (normForm P seen))
  | .self T => match normTyIn P seen T with
    | .logical _ f => f
    | .bool => .plain
    | .tuple Ts ps => if apart Ts ps then normForm P seen (.parts (Ts.map .self)) else .self (.tuple Ts ps)
    | T => .self T
  | .snap T => match normTyIn P seen T with
    | .logical _ f => f
    | .bool => .plain
    -- `usize` is the integer type of its width to proofs
    | .int w s true => .snap (.int w s false)
    -- a handle is the value it leads to (`types.static`)
    | .static T => normForm P seen (.snap T)
    | T => .snap T
  | .model T => match normTyIn P seen T with
    | .logical _ f => f
    | .int .. | .char | .bool => .plain
    | .ptr T => .self (.ptr T)
    | .static T => normForm P seen (.model T)
    | .tuple Ts ps => if apart Ts ps then normForm P seen (.parts (Ts.map .model)) else .model (.tuple Ts ps)
    | .array T _ | .slice T => normForm P seen (.parts [.model T])
    | T@(.named n ts _ es) =>
      match P.structs.find? (·.name == n) with
      | some { own := some o, typeParams, .. } =>
        if o.form matches .plain then .plain else
        if seen.length ≥ 64 then .model T else
        let types := (typeParams.map (·.name)).zip ts
        let evs := evidenceFor typeParams es
        let image (T : Ty) : KTm := imageWith P (shapeWithin P fuel) T
        let model (T : Ty) : KTm := modelWith P (shapeWithin P fuel) (modelWithin P fuel) T
        let read (T : Ty) : KTm := modelFnWith P (shapeWithin P fuel) (modelWithin P fuel) [] fuel T
        let σ := typeTerms P image model read types typeParams evs ++
          (types.filter (!·.2.isConst)).map fun (a, T) => (modelName a, model T)
        match P.declTyAt typeParams types evs σ (.logical .none o.form) with
        | .logical _ f => normForm P (seen ++ [T]) f
        | _ => .model T
      | _ => .model T
    | T => .model T
where
  /-- No part of a tuple type mentions another. -/
  apart (Ts : List Ty) (proofs : List Nat) : Bool :=
    proofs.isEmpty && !Ts.any (·.mentions "" (·.boundBelow 1000 0) (·.asType.boundBelow 1000 0))

/-- A type with each associated type of a concrete receiver replaced by
the type its implementation gives, and of a type parameter by the type a
bound in scope fixes it to (`core.ty.assoc`, `core.check.trait`). Any other
associated type of a type parameter stays as written.

The implementation functions here are `partial`: finding an
implementation and normalizing call on each other, and they end by the
form rules (`core.check.impl.founded`, RFC 0044) and the `seen` list,
which is not a measure Lean sees. -/
partial def normTy (P : Program) (t : Ty) : Ty := normTyIn P [] t



/-- The bound `bound recv k via` stands for: the `k`-th bound of the type
parameter `recv` in scope, or the `k`-th bound its trait declares on the
associated type `recv` of a type parameter whose trait is in scope,
followed along `via`, each step the supertrait at that position, at its
arguments (`core.check.evidence`). -/
partial def Program.boundAlong (P : Program) (recv : Ty) (k : Nat) (via : List Nat) : Option Bound := do
  let b ← match recv with
    | .param a => do
      let q ← P.scope.find? (·.name == a)
      q.bounds[k]?
    | .assoc J N ((.param a) :: js) own _ => do
      let t ← P.traits.find? (·.name == J)
      guard (t.indices.isEmpty && t.params.length == js.length && implementsTy P (.param a) J js (some []))
      (assocRequirements P t N (.param a) js [] own)[k]?
    | _ => none
  via.foldlM (fun (c : Bound) j => do
    let t ← P.traits.find? (·.name == c.trait)
    let S ← t.supers[j]?
    let ι := (t.indices.map (·.1)).zip c.indices
    let types := ("Self", recv) :: t.params.zip c.args
    let S := S.substAt types (paramRenaming types)
    pure { S with indices := S.indices.map (KTm.subst ι) }) b

/-- A value of the type may be discarded with no action (`core.ctx`'s
*plain*): a primitive, a pointer, a function pointer, a proof or a logical
value, or a struct, enum, tuple or array of plain types, a struct or enum
being plain only where its declaration says it has no cleanup and holds no
permission. A type parameter is plain only when bounded `Copy`, and an
abstract associated type only when its trait declares it `Copy`
(`gen.assoc.copy`), since a Copy type has no cleanup and holds no permission
(`types.class.copy`). A runtime
type does not contain itself, so `fuel` only bounds a malformed program. -/
partial def isPlainF (P : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => structuralClass (fun u =>
    match normTy P u with
    | .bool | .int _ _ _ | .char | .float _ | .ptr _ | .static _ | .fnPtr .. | .externFn .. | .never => true
    | .tuple ts .. => ts.all (isPlainF P n)
    | .array e _ => isPlainF P n e
    | .any bs _ body => isPlainF (P.inAny bs) n body
    | .logical .. => true
    | .param x => (P.scope.find? (·.name == x)).any (·.copy)
    | .assoc I N _ _ _ => (P.traits.find? (·.name == I)).any (·.copyAssocs.contains N)
    | .named nm args _ es =>
      match P.structs.find? (·.name == nm), P.enums.find? (·.name == nm) with
      | some d, _ =>
        d.plain && d.parts.all fun u => isPlainF P n (P.partTyAt d.typeParams args es u)
      | none, some d =>
        d.plain && d.variants.all fun v => v.2.all fun u => isPlainF P n (P.partTyAt d.typeParams args es u)
      | none, none => false
    | _ => false ) t

/-- Such an entry asks for nothing (`perm.tuple.parts`): its type is `()`, or a
tuple or a `Merged` of types that ask for nothing, or it is what the `drop`
of a type that is `Discard` borrows. -/
partial def isPartless (P : Program) (n : Nat) (t : Ty) : Bool :=
  match normTy P t with
  | .tuple ts .. => ts.all (isPartless P n)
  | .named nm ts _ _ => (P.structs.find? (·.name == nm)).any (·.merged) && ts.all (isPartless P n)
  | .assoc I _ (T :: _) _ _ => P.dropTrait.any (·.name == I) && isDiscardF P n T
  | _ => false

/-- A type with a `drop` of its own, or a derived one, is `Discard` when that
asks for nothing and gives nothing (`values.drop.discard`). It applies where
each type that it is written to let go is `Discard` too. -/
partial def isDiscardByDrop (P : Program) (n : Nat) (params : List TyParam) (args : List Ty)
    (es : List Ev) (f : String) : Bool :=
  (P.fns.lookup f).any fun sig =>
    let bounded := (sig.typeParams.zip args).all fun (q, T) =>
      let declared := ((params.find? (·.name == q.name)).map (·.bounds.length)).getD 0
      q.bounds.length == declared || isDiscardF P n T
    let at' (T : Ty) : Ty := P.partTyAt sig.typeParams args (dropEvidence params args es sig) T
    bounded && (sig.params.drop 1).all (fun q => isPartless P n (at' q.2.2)) &&
      match sig.ret with
      | .owned R => isPartless P n (at' R)
      | .places _ => false

/-- A value of the type may be discarded (`types.class.discard`,
`values.drop.discard`): nothing in it is declared `!Discard`, is a type
parameter marked `?Discard`, or has a `drop` that asks for a permission or
gives one. A type's own `drop` consumes its fields, whatever they are. -/
partial def isDiscardF (P : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => structuralClass (fun u =>
    match normTy P u with
    | .assoc I N _ _ _ =>
      (P.traits.find? (·.name == I)).any fun tr =>
        tr.assocs.contains N && !tr.maybeLinearAssocs.contains N
    | .tuple ts .. => ts.all (isDiscardF P n)
    | .array e _ => isDiscardF P n e
    | .any bs _ body => isDiscardF (P.inAny bs) n body
    | .param x => (P.scope.find? (·.name == x)).any (!·.maybeLinear)
    | .named nm args _ es =>
      match P.structs.find? (·.name == nm), P.enums.find? (·.name == nm) with
      | some d, _ =>
        !d.linear && !d.foreign && match d.drop with
          | some f => isDiscardByDrop P n d.typeParams args es f
          | none => d.parts.all fun u => isDiscardF P n (P.partTyAt d.typeParams args es u)
      -- a union is dropped only where its variant is known
      -- (`values.drop.union`): implicitly, only when it is plain
      | none, some d =>
        if d.linear then false
        else if d.union then d.plain && d.variants.all fun v => v.2.all fun u => isPlainF P n (P.partTyAt d.typeParams args es u)
        else match d.drop with
          | some f => isDiscardByDrop P n d.typeParams args es f
          | none => d.variants.all fun v => v.2.all fun u => isDiscardF P n (P.partTyAt d.typeParams args es u)
      | none, none => false
    | _ => true ) t

/-- A type with a `drop` in the program: its own, or a derived one. -/
partial def declaredDrop (P : Program) (t : Ty) : Option String :=
  match normTy P t with
  | .named nm _ _ _ =>
    ((P.structs.find? (·.name == nm)).bind (·.drop)) <|> ((P.enums.find? (·.name == nm)).bind (·.drop))
  | _ => none

/-- The evidence proves that `T` meets the bound `b` (`core.check.evidence`):
an implementation by name whose head, with its parameters at the evidence's
types and its indices at its terms, is `T` and the bound's arguments, whose
trait indices are the bound's and whose index constraints hold there, each
of whose requirements its evidence proves, and which defines each
associated type the bound fixes as fixed; or a bound in scope, followed
along its path, that is `b`. Nothing is matched or selected: every check is
a substitution and an equality. The receiver of implementation evidence is
not a type parameter or an associated type of one: a bound is the evidence
there, so a requirement has one dictionary. `Typed` holds of a concrete type
by the type's structure, its parameters by the bounds in scope
(`logic.typeid`), and `Drop` of any type that is `Discard` and has no `drop`
in the program (`values.drop.discard`). -/
partial def checkEvidence (P : Program) (e : Ev) (T : Ty) (b : Bound) : Bool :=
  let T := normTy P T
  let args := b.args.map (normTy P)
  match e with
  | .impl m types idx reqs =>
    let abstract := isAbstract T
    if m == discardImplName then
      -- a type with a `drop` in the program has that one alone
      P.dropTrait.any (·.name == b.trait) && b.args.isEmpty && b.indices.isEmpty &&
        types.map (normTy P) == [T] && idx.isEmpty && reqs.isEmpty &&
        isDiscardF P 64 T && (declaredDrop P T).isNone &&
        b.bindings.all fun (_, u) => normTy P u == .tuple []
    else if m == typedImplName then
      !abstract && b.trait == "Typed" && b.args.isEmpty && b.indices.isEmpty && b.bindings.isEmpty &&
        types.map (normTy P) == [T] && idx.isEmpty && reqs.isEmpty &&
        typedBy (fun a => implementsTy P (.param a) "Typed" []) T
    else match P.implNamed m with
    | none => false
    | some i =>
      let σ := (i.typeParams.map (·.name)).zip types
      let ι := (i.indices.map (·.1)).zip idx ++ constTerms P σ
      let evs := evidenceFor i.typeParams reqs
      -- a projection of one of the implementation's parameters is read by
      -- the evidence for that parameter's bound
      let under (U : Ty) : Ty := P.substTyEv σ (bindingTerms P σ ι i.typeParams evs [U]) evs i.typeParams U
      let inst (U : Ty) : Ty := normTy P (under U)
      let reqBounds := i.typeParams.flatMap fun q =>
        q.bounds.map fun J => ((σ.lookup q.name).getD (.param q.name),
          { J with args := J.args.map under
                   indices := J.indices.map (KTm.subst ι)
                   bindings := J.bindings.map fun (n, u) => (n, under u) })
      (!abstract || (i.ty matches .param _)) && i.trait == b.trait &&
        types.length == i.typeParams.length && kindsMatch i.typeParams types &&
        idx.length == i.indices.length &&
        inst i.ty == T && i.args.map inst == args &&
        i.traitIndices.map (KTm.subst ι) == b.indices &&
        -- the index constraints: every index position of the head is the
        -- term its index takes
        (implIndices i (T :: args) (some b.indices) (constTerms P σ)).isSome &&
        reqs.length == reqBounds.length &&
        (reqBounds.zip reqs).all (fun ((U, J), r) => checkEvidence P r U J) &&
        b.bindings.all fun (n, u) => ((i.assocTys.lookup n).map inst) == some (normTy P u)
  | .bound recv k via =>
    normTy P recv == T &&
    match P.boundAlong recv k via with
    | none => false
    | some c =>
      c.trait == b.trait && c.args.map (normTy P) == args && c.indices == b.indices &&
        b.bindings.all fun (n, u) => normTy P (.assoc b.trait n (T :: b.args) [] []) == normTy P u

/-- Evidence with the type parameters of `σ` replaced, each carrying the
evidence `evs` of its bounds, and the indices of `ι` (`core.check.evidence`):
substitution carries evidence. A bound of a replaced parameter becomes that
parameter's evidence for it, followed along the bound's path; a bound of an
associated type of one becomes what the implementation meeting its trait
gives for it; a bound of a parameter `σ` leaves alone stays. The types the
evidence is at are types under the substitution like any other
(`Program.substTyEv`, by the bounds of `params`). `none` where a replaced
parameter has no evidence for the bound. -/
partial def Program.substEv (P : Program) (σ : List (String × Ty)) (ι : List (String × KTm))
    (evs : List (String × List Ev)) (params : List TyParam) : Ev → Option Ev
  | .impl m ts is rs => do
    let rs ← rs.mapM (P.substEv σ ι evs params)
    pure (.impl m (ts.map (P.substTyEv σ ι evs params)) (is.map (KTm.subst ι)) rs)
  | .bound (.param a) k via =>
    match σ.lookup a with
    | none => pure (.bound (.param a) k via)
    | some _ => do
      let e ← ((evs.lookup a).getD [])[k]?
      via.foldlM P.followEv e
  -- a bound on an associated type `<a as J>::N` of a replaced parameter:
  -- where an implementation meets `J` at `a`'s type, the evidence it gives
  -- for that bound of `N`, followed along the bound's path
  | .bound recv@(.assoc J N ((.param a) :: _js) _ _) k via =>
    let recv' := P.substTyEv σ ι evs params recv
    let kept := Ev.bound recv' k via
    match σ.lookup a, recv' with
    | some T, .assoc _ _ (_ :: js') own _ =>
      let byImpl := ((evs.lookup a).getD []).findSome? fun e => do
        let .impl m ts is _ := e | none
        let i ← P.implNamed m
        let σi := (i.typeParams.map (·.name)).zip ts
        let ιi := (i.indices.map (·.1)).zip is ++ constTerms P σi
        let b : Bound := { trait := i.trait, args := i.args.map (·.subst σi (KTm.subst ιi) (KTy.subst ιi)) }
        let (_, path) ← P.pathTo T [b] (Bound.isAt J js')
        path.foldlM P.followEv e
      match byImpl with
      | some (Ev.impl m ts is rs) => do
        let i ← P.implNamed m
        let e ← ((i.assocEvidence.lookup N).getD [])[k]?
        let σ := (i.typeParams.map (·.name)).zip ts
        let ι := (i.indices.map (·.1)).zip is ++ ((i.assocBinders.lookup N).getD []).zip own ++ constTerms P σ
        let e ← P.substEv σ ι (evidenceFor i.typeParams rs) i.typeParams e
        via.foldlM P.followEv e
      | _ => pure kept
    | _, _ => pure kept
  | .bound recv k via => pure (.bound (P.substTyEv σ ι evs params recv) k via)

/-- Evidence for the supertrait at position `j` of the trait evidence `e`
proves: a bound's path one step longer, or the supertrait evidence the
named implementation carries, at the evidence's types, indices and
requirements (`core.check.evidence`). -/
partial def Program.followEv (P : Program) (e : Ev) (j : Nat) : Option Ev :=
  match e with
  | .bound recv k via => some (.bound recv k (via ++ [j]))
  | .impl m ts is rs => do
    let i ← P.implNamed m
    let s ← i.supers[j]?
    let σ := (i.typeParams.map (·.name)).zip ts
    P.substEv σ ((i.indices.map (·.1)).zip is ++ constTerms P σ)
      (evidenceFor i.typeParams rs) i.typeParams s

/-- The position of the first of `bs`, the bounds of the receiver `recv`,
whose closure (`Program.closureAt`) has a bound `found` picks, and the
positions of supertraits from it to the first such bound, breadth first,
each supertrait at its arguments: a trait applied at two argument lists is
two bounds (`core.check.evidence`). No implementation is consulted. The depth bound follows the
number of trait declarations, as in `Program.closureAt`. -/
partial def Program.pathTo (P : Program) (recv : Ty) (bs : List Bound) (found : Bound → Bool) :
    Option (Nat × List Nat) :=
  bs.zipIdx.findSome? fun (b, k) =>
    let result := walkBounds Prod.fst (fun step => found step.1) parents
      (P.traits.length + 1) [(b, [])] [] []
    result.2.map fun step => (k, step.2)
where
  parents : Bound × List Nat → List (Bound × List Nat)
    | (b, via) =>
      match P.traits.find? (·.name == b.trait) with
      | some t =>
        let types := ("Self", recv) :: t.params.zip b.args
        t.supers.zipIdx.map fun (S, j) => (S.substAt types (paramRenaming types), via ++ [j])
      | none => []

/-- The evidence for the first bound `found` picks among those the type
parameter `p` brings, from `es`, the evidence for its declared bounds:
along the first path of supertraits from a declared bound to it
(`Program.pathTo`, `core.check.evidence`). -/
partial def Program.broughtEv (P : Program) (p : TyParam) (es : List Ev) (found : Bound → Bool) :
    Option Ev := do
  let (k, via) ← P.pathTo (.param p.name) p.bounds found
  let e ← es[k]?
  via.foldlM (fun e j => P.followEv e j) e

/-- What `<recv as I<args..>>::N<own..>[e]` is by the implementation evidence
`e` names (`core.check.evidence`): its definition of `N`, at the evidence's
types, indices and requirements and with the definition's own logical
parameters at `own`, once `e` proves the receiver meets the trait there. -/
partial def Program.evAssoc (P : Program) (e : Ev) (recv : Ty) (I : String) (args : List Ty) (N : String)
    (own : List KTm) (m : String) (types : List Ty) (idx : List KTm) (reqs : List Ev) : Option Ty := do
  let i ← P.implNamed m
  let σ := (i.typeParams.map (·.name)).zip types
  let ι := (i.indices.map (·.1)).zip idx ++ constTerms P σ
  guard (checkEvidence P e recv { trait := I, args, indices := i.traitIndices.map (KTm.subst ι) })
  let D ← i.assocTys.lookup N
  let ι := ι ++ ((i.assocBinders.lookup N).getD []).zip own
  let evs := evidenceFor i.typeParams reqs
  pure (P.substTyEv σ (bindingTerms P σ ι i.typeParams evs [D]) evs i.typeParams D)

/-- A type with the type parameters of `σ` replaced and the indices of `ι`,
substitution carrying evidence (`core.check.evidence`): each projection of
one of `params` first takes the evidence of the bound it projects from, and
that evidence then becomes the replacing type's, from `evs`. -/
partial def Program.substTyEv (P : Program) (σ : List (String × Ty)) (ι : List (String × KTm))
    (evs : List (String × List Ev)) (params : List TyParam) (T : Ty) : Ty :=
  (P.annotateEv params evs T).subst σ (KTm.subst ι) (KTy.subst ι) (fun e => (P.substEv σ ι evs params e).getD e)

/-- A type with each projection `a::N` of one of `params` that carries no
evidence given the evidence of the bound of `a` it projects from: the first
path from `a`'s bounds to the projection's trait at its arguments, as the
bounds of `params` make both (`Program.pathTo`), where `evs` gives `a`
evidence for that bound to carry. -/
partial def Program.annotateEv (P : Program) (params : List TyParam)
    (evs : List (String × List Ev)) : Ty → Ty
  | .ptr T => .ptr (P.annotateEv params evs T)
  | .static T => .static (P.annotateEv params evs T)
  | .array T n => .array (P.annotateEv params evs T) n
  | .slice T => .slice (P.annotateEv params evs T)
  | .tuple Ts ps => .tuple (Ts.map (P.annotateEv params evs)) ps
  | .named n ts is es => .named n (ts.map (P.annotateEv params evs)) is es
  | .fnPtr ms ps r => .fnPtr ms (ps.map (P.annotateEv params evs)) (P.annotateEv params evs r)
  | .externFn ms ps r => .externFn ms (ps.map (P.annotateEv params evs)) (P.annotateEv params evs r)
  | .any bs ls body => .any bs ls (P.annotateEv params evs body)
  | .assoc I N written is es =>
    let ts := written.map (P.annotateEv params evs)
    match ts, es with
    | (.param a) :: _, [] =>
      let found := (params.find? (·.name == a)).bind fun q =>
        -- `F: J<I::Item>` where `I: Src<Item = u32>` is a bound at `u32`
        let read := normTy { P with scope := params }
        P.pathTo (.param a) q.bounds fun b => b.trait == I && b.args.map read == written.tail.map read
      match found with
      | some (k, via) =>
        if ((evs.lookup a).bind (·[k]?)).isSome then .assoc I N ts is [.bound (.param a) k via]
        else .assoc I N ts is es
      | none => .assoc I N ts is es
    | _, _ => .assoc I N ts is es
  | T => T

/-- The types of the logical parameters of the associated type `N` of `t`
at the receiver `T` and the trait's arguments `args`, where `self` is the
evidence that `T` meets the trait there: a parameter's type may be another
associated type of `Self`, which that evidence works out
(`core.check.evidence`). -/
partial def Program.assocIndexTys (P : Program) (t : TraitDecl) (N : String) (T : Ty) (args : List Ty)
    (self : Option Ev) : List Ty :=
  ((t.assocParams.lookup N).getD []).map fun (_, A) =>
    normTy P (P.substTyEv (("Self", T) :: t.params.zip args) [] [("Self", self.toList)] t.lead A)

/-- The evidence for `formal`, one of the bounds the type parameter `q`
brings (`boundSlots`), from `es`, the evidence for its declared bounds: a
declared bound's own; a supertrait's that of a declared bound's evidence
along the first path of supertraits to it (`Program.pathTo`). No
implementation is looked for (`core.check.evidence`). -/
partial def Program.slotEv (P : Program) (q : TyParam) (es : List Ev) (formal : Bound) : Option Ev :=
  match (q.bounds.zip es).find? fun ((d : Bound), (_ : Ev)) => d.trait == formal.trait && d.args == formal.args with
  | some (_, e) => some e
  | none => P.broughtEv q es (Bound.isAt formal.trait formal.args)

/-- The dictionary evidence gives (`core.check.evidence`): a bound's one
dictionary variable for its trait at the end of the path, whatever the
path; a type's key, computed from the type itself (`logic.typeid`); or the
implementation's witness with its parameters' logical variables replaced as
`vars` gives them, its bounds' dictionaries by its requirements' evidence,
and its indices by the evidence's terms. A witness can name any of a
parameter's variables, so `vars` gives every one of them. -/
partial def evDict (P : Program) (vars : String → Ty → List (String × KTm)) : Ev → Option KTm
  | .bound recv k via => do
    let .param a := recv | none
    let b ← P.boundAlong recv k via
    pure (.var (dictName a (boundKey P a b.trait b.args)))
  | .impl m types idx reqs =>
    if m == typedImplName then do
      let [T] := types | none
      let T := normTy P T
      -- the receiver's model type, as `vars` gives a type variable's
      let self := ((vars "%typed" T).lookup (modelName "%typed")).getD (c "PUnit" [1])
      let k ← typeIdOf (fun a => .var (dictName a (boundKey P a "Typed" []))) T
      pure (apps (c "Typed.interface.mk") [self, k])
    else do
      let i ← P.implNamed m
      if types.isEmpty && idx.isEmpty then pure i.witness else
      let σ := (i.typeParams.map (·.name)).zip types
      let ι := (i.indices.map (·.1)).zip idx
      let terms := typeTermsWith P vars vars σ i.typeParams (evidenceFor i.typeParams reqs) ++ ι
      let us ← { P with scope := i.typeParams }.levelVars.mapM fun n => do
        return P.typeLevel (← terms.lookup n)
      let witness := if us.isEmpty then i.witness else i.witness.atLevels us
      pure (witness.subst terms)

/-- Arguments as terms for the logical variables of the parameters
`params`: a const parameter's (`constVarTerms`); for a type parameter, what
`vars` gives for it and for the associated types of each bound it brings,
and the bound's dictionary, at what `all` gives (`evDict`). With `evs`, the
evidence of each parameter's bounds, a declared bound's dictionary is its
evidence's, and a supertrait's that of a bound's evidence along the way. -/
partial def typeTermsWith (P : Program) (vars all : String → Ty → List (String × KTm))
    (types : List (String × Ty)) (params : List TyParam)
    (evs : List (String × List Ev) := []) : List (String × KTm) :=
  types.flatMap fun (a, T) =>
    if let .const n := T then constVarTerms P a n else
    let q? := params.find? (·.name == a)
    -- each bound the parameter brings, as its declaration states it, with
    -- its dictionary's slot (`boundSlots`)
    let brought := match q? with
      | some q => boundSlots P q
      | none => []
    let es := (evs.lookup a).getD []
    vars a T ++ brought.flatMap fun (key, formal) =>
      let b := formal.subst types
      let e? := q?.bind fun q => P.slotEv q es formal
      -- its dictionary: its evidence's; at a type parameter with no
      -- evidence, the variable of the bound's slot in scope
      let dict := match e?, T with
        | some e, _ => evDict P all e
        | none, .param a' => if implementsTy P T b.trait b.args then some (.var (dictName a' (boundKey P a' b.trait b.args))) else none
        | none, _ => none
      match P.traits.find? (·.name == b.trait), dict with
      -- each associated type of the bound by its evidence
      | some t, some w => (dictName a key, w) ::
          t.assocs.flatMap fun N =>
            -- an indexed one's are functions of its indices, each of its
            -- type's model, as the trait's interface takes them, where
            -- `vars` gives models (`typeModelTerms`); else of the snapshot
            -- type it gives
            let As := (P.assocIndexTys t N T b.args e?).map fun U =>
              let us := vars "" U
              ((us.lookup (modelName "")) <|> (us.head?.map (·.2))).getD
                (.unrepresented "an index type")
            (vars (assocName a key N) (.assoc b.trait N (T :: b.args) (boundIndices As.length) e?.toList)).map
              fun (x, m) => (x, As.foldr (fun A body => .lam A body) m)
      | _, _ => []

/-- A Phantom type (`types.class.phantom`): `()`, a
logical type or a proof, `!`, a tuple or array of Phantom types, a type
parameter bounded `Phantom`, or a struct or enum declared `Phantom` whose
fields or payloads, at its arguments, are Phantom (an enum with at most one
variant, and no union). Its values have no runtime representation
(`erase.phantom`). The budget bounds recursive declaration and projection expansion. -/
partial def isPhantomF (P : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t =>
    match normTy P t with
    | .never | .logical .. => true
    | .tuple ts .. => ts.all (isPhantomF P n)
    | .array e _ => isPhantomF P n e
    | .param x => (P.scope.find? (·.name == x)).any (·.phantom)
    | .named nm args _ es =>
      match P.structs.find? (·.name == nm), P.enums.find? (·.name == nm) with
      | some d, _ =>
        d.phantom && d.parts.all fun u => isPhantomF P n (P.partTyAt d.typeParams args es u)
      | none, some d =>
        d.phantom && !d.union && d.variants.length ≤ 1 &&
          d.variants.all fun v => v.2.all fun u => isPhantomF P n (P.partTyAt d.typeParams args es u)
      | none, none => false
    | _ => false

/-- The bytes of an integer type and the spare values that the conditions on the field
`f` of `d` leave it at the arguments `args` (`core.check.spare`): `none`
where it has no conditions, and `some none` where a const parameter in one, or the
type of the field, is not known. -/
partial def conditionedField (P : Program) (d : StructDecl) (args : List Ty) (f : String) (t : Ty) :
    Option (Option (Nat × Option SpareValues.Spare)) := do
  let conditions := d.conditions.filter (·.field == f)
  guard !conditions.isEmpty
  let t := normTy P t
  if t matches .param _ | .assoc .. then return none
  let .int w signed size := t | none
  let conditions := conditions.filter fun k => (d.numberType k).map (normTy P) == some t
  guard !conditions.isEmpty
  let bytes := (if w == 0 || size then P.usize else w) / 8
  let known (a : String) : Option Nat :=
    match (d.typeParams.zip args).find? (·.1.name == a) with
    | some (_, .const (.lit n)) => some n
    | _ => none
  return do
    let values ← conditions.mapM fun k => return (k.compare, ← k.bound.value known)
    return (bytes, SpareValues.conditioned bytes signed (values.filterMap fun (o, b) => b.map (o, ·)))

/-- The layout of a runtime type (`mach.value`), computed by the
prelude's `Layout` definitions from the layouts of its parts, by the rule
the backends place values with (`Proverb.CoreSpec.Layout`). It is the
type's own, not its snapshot type's: a union and an enum of the same
variants differ, as do `Snap<u32>` and `u32`.

A type parameter's layout is its own variable, as is an associated type's
of one, so a type's layout with its type parameters replaced is the
layout of the type with them replaced. A pointer's asks nothing of its
target, so a type that holds itself through a pointer has one. A trait
value is its payload and the member tables of its bounds: its size is not
computed, but two with the same bounds and one payload layout agree. A
length that is a const parameter is a parameter where `T` stands: those of
a declaration on the way are replaced by its arguments. -/
partial def layoutTerm (P : Program) (T : Ty) : KTm :=
  let max : KTm := .nat P.maxSize
  let zero : KTm := .app (c "Layout.zero") max
  -- of a size and alignment in bytes; both are powers of two
  let scalar (size align : Nat) : KTm :=
    apps (c "Layout.make") [max, .nat (Nat.log2 align), .nat (size / align)]
  let word := scalar (P.usize / 8) (P.usize / 8)
  let spared (bytes count : Nat) (l : KTm) : KTm :=
    apps (c "Layout.spared") [max, apps (c "Layout.niche") [.nat 0, .nat bytes, .nat count, c "Bool.false"], l]
  let pointer : KTm := apps (c "Layout.pointer") [max, .nat (Nat.log2 (P.usize / 8))]
  let partsFrom (bytes : KTm) : KTm := apps (c "Layout.placed") [bytes, .nat 0, .nat 0, c "Layout.nothing"]
  let noParts : KTm := partsFrom (.nat 0)
  let whole (parts : KTm) : KTm := apps (c "Layout.whole") [max, parts]
  -- a struct's fields in order; a logical one takes no bytes
  let place (start : KTm) (ts : List KTm) : KTm :=
    ts.foldl (fun p t => apps (c "Layout.field") [max, p, t]) (partsFrom start)
  let struct (ts : List KTm) : KTm := whole (place (.nat 0) ts)
  -- an enum whose variants have fields of these layouts (`layout.enum`)
  let enum (variants : List (List KTm)) : KTm :=
    let parts := variants.map (place (.nat 0))
    let scan := (parts.zipIdx).foldl (fun st (p, i) => apps (c "Layout.scan") [max, st, p, .nat i])
      (.app (c "Layout.scanned") max)
    let beside := (parts.zipIdx).foldl (fun b (p, i) => apps (c "Layout.beside") [max, scan, b, p, .nat i])
      (c "Layout.beside_none")
    -- up to 256 variants have a tag of one byte, whichever can have values
    let tag : KTm := if variants.length ≤ 256 then .nat 0 else apps (c "Layout.tag_log") [max, scan]
    let start : KTm := if variants.length ≤ 256 then .nat 1 else .app (c "pow2") tag
    let after := (parts.zip variants).foldl (fun a (p, v) => apps (c "Layout.after") [max, a, p, place start v])
      (.app (c "Layout.tag") tag)
    let whole (w : Nat) : KTm := if P.scalarAlign.int w == w / 8 then c "Bool.true" else c "Bool.false"
    apps (c "Layout.enum") [max, whole 64, whole 128, scan, beside, after, tag]
  let runtime (ts : List Ty) := ts.filter fun t => !(t matches .logical ..)
  let rec go (depth : Nat) (T : Ty) : KTm :=
    let T := normTy P T
    let unknown := unknownOf "the layout" T
    if depth == 0 then unknown else
    let all (ts : List Ty) := (runtime ts).map (go (depth - 1))
    match T with
    | .param a =>
      if (anyBinderDepth? a).isSome then unknown else .var (layoutName a)
    | .assoc I N (.param a :: args) is _ => apps (.var (layoutName (assocName a (boundKey P a I args) N))) is
    | .assoc .. | .const _ => unknown
    | .int w _ size => if w == 0 || size then word else scalar (w / 8) (P.scalarAlign.int w)
    | .float w => scalar (w / 8) (P.scalarAlign.float w)
    | .bool => spared 1 254 (scalar 1 1)
    | .char => spared 4 (2 ^ 32 - 0x110000) (scalar 4 4)
    | .static (.slice _) | .static .str => struct [pointer, word]
    -- a type parameter may stand for text or a slice, whose handle has a
    -- length
    | .static (.param _) | .static (.assoc ..) => unknown
    | .ptr _ | .externFn .. | .static _ | .fnPtr .. => pointer
    | .slice t => apps (c "Layout.slice") [max, go (depth - 1) t, struct [pointer, word]]
    | .str => struct [pointer, word]
    | .never => .app (c "Layout.never") max
    | .logical .. => zero
    | .array t n => apps (c "Layout.array") [max, go (depth - 1) t, lenTm n]
    | .tuple ts _ => struct (all ts)
    | .named n args _ es =>
      match P.structs.find? (·.name == n), P.enums.find? (·.name == n) with
      | some d, _ =>
        -- One field preserves its spare values. Two or more identical
        -- fields have an array's stride, size limit and empty layout.
        -- A trait binding must keep the same shape after substitution.
        let declared := runtime (d.parts)
        let stored := (d.fields.map fun (f, t) => (f, t)) ++ (d.cell.toList.map ("", ·))
        let parts := (stored.filter fun (_, t) => !(t matches .logical ..)).map fun (f, t) =>
          let t := P.partTyAt d.typeParams args es t
          let l := go (depth - 1) t
          match conditionedField P d args f t with
          | none | some (some (_, none)) => l
          | some none => unknownOf "the layout" T
          | some (some (bytes, some s)) => spared bytes s.count l
        let fields := match parts with
          | [x] => x
          | x :: _ => if d.conditions.isEmpty && declared.all (fun t => some t == declared.head?) then
              apps (c "Layout.array") [max, x, .nat parts.length]
            else struct parts
          | [] => zero
        -- what lies in a cell gives no spare values (`cell.bytes`), so an
        -- enum around it has a tag
        let fields := if d.cell.isSome then apps (c "Layout.bare") [max, fields] else fields
        match d.align with
        | some n => match P.partTyAt d.typeParams args es (.const n) with
          | .const n => apps (c "Layout.aligned") [max, lenTm n, fields]
          | _ => unknown
        | none => fields
      | none, some d =>
        -- a Phantom enum has no tag (`erase.phantom`)
        if isPhantomF P 64 T then zero else
        let variants := d.variants.map fun v => all (v.2.map fun t => P.partTyAt d.typeParams args es t)
        let union := whole <| variants.foldl (fun p ts => apps (c "Layout.variant") [max, p, struct ts]) noParts
        if d.union then union else
        -- a struct of C: the tag, then the union of the payloads
        -- (`layout.repr.tag`)
        if let some tag := d.tag then struct [go (depth - 1) tag, union] else enum variants
      | none, none => unknown
    | .any bs _ body =>
      if bs.any fun (bounds, _) => bounds.any fun (_, args, _) => !args.isEmpty then unknown else
        let key := TypeKey.spine ktmKeys 0 (bs.map fun (bounds, _) =>
          TypeKey.spine ktmKeys 1 (bounds.map fun (I, _) => TypeKey.path ktmKeys I))
        apps (c "Layout.package") [max, key, go (depth - 1) body]
  go fuel T

/-- The snapshot type of `T`, which `shape` finds, as a term. -/
partial def imageWith (P : Program) (shape : Ty → Option Shape) (T : Ty) : KTm :=
  match shape T with
  | some s => s.asType
  | none => unknownOf "the snapshot type" (normTy P T)

partial def modelWith (P : Program) (shape : Ty → Option Shape) (model : Ty → Option KTm) (T : Ty) : KTm :=
  (model T).getD (imageWith P shape T)

/-- The structural model type `M` of a declaration at its arguments: each of
its type parameters' variables is replaced by the argument's, a const one's
by its number, and a type's by its snapshot type and model type, the
snapshot type again where it has no model, as a pointer has none
(`types.logical.model.structural`). -/
partial def modelAtArgs (P : Program) (shape : Ty → Option Shape) (model : Ty → Option KTm)
    (ps : List TyParam) (M : KTm) (Ts : List Ty) : Option KTm := do
  let σ ← (ps.zip Ts).flatMapM fun (a, T) => do
    if let .const n := T then return constVarTerms P a.name n
    pure [(a.name, imageWith P shape T), (modelName a.name, ← (model T) <|> ((shape T).map Shape.asType))]
  let us ← (ps.filter (·.anyLevel)).flatMapM fun p =>
    [p.name, modelName p.name].mapM fun x => return P.typeLevel (← σ.lookup x)
  return (M.atLevels us).subst σ

/-- The exact type of a type (`mach.type`): a head, its name, applied to its
arguments in order, as a function of the type that holds the parts of the
tuple types around it, which `T` mentions none of. A type that names records
gives a term that the kernel refuses, since a value of it would be of no type
in `Type` (`mach.type.records`, `hasExact`). `unnamed`, if given, stands for
the exact type of an associated type that no variable is for, one of another
associated type. -/
partial def exactTerm (P : Program) (T : Ty) (unnamed : Option KTm := none) : KTm :=
  exactOf P (.inl T) unnamed

/-- The exact type of the form `f`, as `exactTerm` gives a type's
(`core.type.logical`). -/
partial def exactForm (P : Program) (f : Form KTm KTy) : KTm := exactOf P (.inr (normForm P [] f)) none

partial def exactOf (P : Program) (T : Ty ⊕ Form KTm KTy) (unnamed : Option KTm) : KTm :=
  let Γ : Around := { type := .var "%outer" }
  lamName "%outer" (.sort 1) (T.elim (go Γ) (form Γ))
where
  name (n : Nat) : KTm := .app (c "ExactType.Name") (.nat n)
  apply (f : KTm) (xs : List KTm) : KTm := xs.foldl (fun f x => apps (c "ExactType.Apply") [f, x]) f
  head (h : ExactHead) (xs : List KTm) : KTm := apply (name h.number) xs
  flag (b : Bool) : KTm := name (if b then 1 else 0)
  /-- The value `t : A`, which may mention the parts of `Γ`. -/
  value (Γ : Around) (A t : KTm) : KTm := apps (c "ExactType.Value") [Γ.type, Γ.close A, Γ.close t]
  number (n : KTm) : KTm := value {} (c "Nat") n
  image (T : Ty) : KTm := imageWith P (shapeWithin P fuel) T
  model (T : Ty) : KTm := modelWith P (shapeWithin P fuel) (modelWithin P fuel) T
  read (T : Ty) : KTm := modelFnWith P (shapeWithin P fuel) (modelWithin P fuel) [] fuel T
  go (Γ : Around) (T : Ty) : KTm :=
    let T := normTy P T
    let unknown := unknownOf "the exact type" T
    match T with
    | .int w s size => head .int [name w, flag s, flag size]
    | .bool => head .bool []
    | .char => head .char []
    | .float w => head .float [name w]
    | .str => head .str []
    | .never => head .never []
    | .ptr t => head .ptr [go Γ t]
    | .static t => head .static [go Γ t]
    | .slice t => head .slice [go Γ t]
    | .array t n => head .array [go Γ t, number (lenTm n)]
    | .const n => number (lenTm n)
    | .param a => if (anyBinderDepth? a).isSome then unknown else .app (.var (exactName a)) Γ.type
    -- which values an associated type of a parameter mentions is not known
    -- before the parameter is, so it is at no part of a tuple type
    | .assoc I N (.param a :: args) is _ =>
      if is.any (·.anyVar Γ.isPart) then unknown
      else apps (.var (exactName (assocName a (boundKey P a I args) N))) (is ++ [Γ.type])
    | .assoc _ _ _ is _ => if is.any (·.anyVar Γ.isPart) then unknown else unnamed.getD unknown
    | .fnPtr ms ps r =>
      head .fnPtr (name (modesNumber ms) :: ps.map (go Γ) ++ [go Γ r])
    | .externFn ms ps r => head .externFn (name (modesNumber ms) :: ps.map (go Γ) ++ [go Γ r])
    -- a type of the logic is told apart by which type it is to the kernel,
    -- and by its form where that is not all
    | .logical A f =>
      let A := KTy.asType A
      if A.anyVar Γ.isPart || f.mentions "" (·.anyVar Γ.isPart) (·.anyVar Γ.isPart) then unknown
      else
        -- A closed large inductive is only a name here (RFC 0166).
        -- Value would take its carrier as an ordinary type.
        let identity := match A with
          | .const n [] =>
            if P.inductives.any (fun i => i.name == n && i.type == .sort 2)
            then name (nameNumber n)
            else value { type := A } unitTy (c "PUnit.unit" [1])
          | _ => value { type := A } unitTy (c "PUnit.unit" [1])
        unnamed.getD (head .logical [identity, form Γ f])
    | T@(.any ..) =>
      match anySkeleton T with
      | some (skeleton, holes) => head .any (name (nameNumber skeleton) :: holes.map (go Γ))
      | none => unknown
    | .named n ts is es =>
      let values := valueArgs P n is
      match P.snapTerms image model read (values.flatMap (·.1.vars)) n ts is es with
      | some σ => apply (name (nameNumber n))
          (ts.map (go Γ) ++ values.map fun (A, t) => value Γ (A.asType.instNames σ 0) t)
      | none => unknown
    | .tuple Ts proofs => tuple Γ Ts proofs
  /-- The exact type of a form that `normForm` gives (`core.type.logical`). -/
  form (Γ : Around) (f : Form KTm KTy) : KTm :=
    -- `Snap` or `ModelOf` of a type that is not known yet
    let of (n : Nat) (var : String → String) (T : Ty) : KTm :=
      match T with
      | .param a => if (anyBinderDepth? a).isSome then apply (name n) [go Γ T] else .app (.var (var a)) Γ.type
      | .assoc I N (.param a :: args) is _ =>
        apps (.var (var (assocName a (boundKey P a I args) N))) (is ++ [Γ.type])
      | _ => apply (name n) [go Γ T]
    match f with
    | .plain => name 0
    | .snap T => of 1 exactSnapName T
    | .model T => of 2 exactModelName T
    | .self T => of 3 exactSelfName T
    | .parts fs => apply (name 4) (fs.map (form Γ))
  /-- Each part after a number that says whether `Γ` holds it, in bit 0, and
  whether it names part `j`, in bit `j + 1`. -/
  tuple (Γ : Around) (Ts : List Ty) (proofs : List Nat) : KTm := Id.run do
    let n := Γ.next
    let named := partsNamed P n Ts proofs
    let part (i : Nat) : Ty := tupleElement Ts i fun k => partName (n + k)
    -- `Γ` holds the proofs, the parts that a later one names, and those that
    -- the snapshot type of a part that it holds mentions
    let mut held := proofs
    for j in (List.range Ts.length).reverse do
      let mentions (T : Ty) : Bool :=
        T.mentions (partName (n + j)) (·.anyVar (· == partName (n + j))) (·.anyVar (· == partName (n + j)))
      if named.any (·.contains j) || held.any (fun i => j < i && mentions (part i)) then
        held := j :: held
    let mut Γ := { Γ with next := n + Ts.length }
    let mut out := []
    for i in List.range Ts.length do
      let T := part i
      out := out ++ [name ((named.getD i []).foldl (fun s j => s + 2 ^ (j + 1)) (if held.contains i then 1 else 0)),
        if proofs.contains i then head .proof [value Γ (.sort 0) (image T)] else go Γ T]
      if held.contains i then
        Γ := Γ.extend (partName (n + i)) (image T) (if proofs.contains i then 0 else 1)
    return head .tuple out

/-- What the variables for exact types of `v` stand for at `T`. -/
partial def exactTerms (P : Program) (v : String) (T : Ty) : List (String × (Unit → KTm)) :=
  [(exactName v, fun _ => exactTerm P T), (exactSnapName v, fun _ => exactForm P (.snap T)),
   (exactModelName v, fun _ => exactForm P (.model T)), (exactSelfName v, fun _ => exactForm P (.self T))]

/-- What a type variable `v` instantiated at `T` replaces: its snapshot
type, model type, model function, layout and exact type, the first three as
the walk that asks gives them. -/
partial def varTerms (P : Program) (image model read : Ty → KTm) (v : String) (T : Ty) :
    List (String × KTm) :=
  [(v, image T), (modelName v, model T), (modelFnName v, read T), (layoutName v, layoutTerm P T)] ++
    (exactTerms P v T).map fun (x, t) => (x, t ())

/-- The snapshot types, by `image`, layouts, exact types and dictionaries: what a
declaration's field and payload types need for their shapes. A dictionary
is a term over models too (`varTerms`). -/
partial def typeTerms (P : Program) (image model read : Ty → KTm) (types : List (String × Ty))
    (params : List TyParam) (evs : List (String × List Ev) := []) : List (String × KTm) :=
  typeTermsWith P (fun v T =>
    let terms := [(v, image T), (layoutName v, layoutTerm P T)] ++
      (exactTerms P v T).map fun (x, t) => (x, t ())
    match T with
    | .assoc .. => terms ++ [(modelName v, model T)]
    | _ => terms)
    (varTerms P image model read) types params evs

/-- A declaration's type parameters at `types` meet their bounds
(`core.check.instance`): by the evidence `es` the type instance carries,
one per bound in order (`core.check.evidence`). A const parameter takes a
const argument, any other a type. A bound is read at the arguments, its
logical variables and the declaration's indices `ι` included, as an
implementation's requirement is (`checkEvidence`). -/
partial def boundsMetBy (P : Program) (params : List TyParam) (types : List Ty) (es : List Ev)
    (ι : List (String × KTm) := []) : Bool :=
  let σ := (params.map TyParam.name).zip types
  let ι := ι ++ constTerms P σ
  let evs := evidenceFor params es
  let under (U : Ty) : Ty := P.substTyEv σ (bindingTerms P σ ι params evs [U]) evs params U
  let bounds := (params.zip types).flatMap fun (q, T) => q.bounds.map fun b =>
    (T, { b with args := b.args.map under
                 indices := b.indices.map (KTm.subst ι)
                 bindings := b.bindings.map fun (n, u) => (n, under u) })
  kindsMatch params types && es.length == bounds.length &&
    (es.zip bounds).all fun (e, T, b) => checkEvidence P e T b

/-- A type a declaration writes over its type parameters `params`, at
`types`, its logical variables and indices as `σ` gives them: substitution
carries evidence, each bounded type and projection taking what meets its
bounds at `types` from `evs` (`core.check.evidence`). -/
partial def Program.declTyAt (P : Program) (params : List TyParam) (types : List (String × Ty))
    (evs : List (String × List Ev)) (σ : List (String × KTm)) (T : Ty) : Ty :=
  (P.annotateEv params evs T).subst types (KTm.subst σ) (substLogical P params σ)
    (fun e => (P.substEv types σ evs params e).getD e)

/-- `declTyAt` at the arguments and evidence of an instance, its indices
left as the declaration writes them: enough for a layout or a class, which
no index is part of. -/
partial def Program.partTyAt (P : Program) (params : List TyParam) (args : List Ty) (es : List Ev)
    (T : Ty) : Ty :=
  P.declTyAt params ((params.map (·.name)).zip args) (evidenceFor params es) [] T

/-- The fields of a struct at type arguments and indices; none where the
number of indices or type arguments differs, or a bound is unmet. `read`
gives an argument's model function, to its dictionaries and to a field that
names it. -/
partial def StructDecl.fieldsAt (P : Program) (image model read : Ty → KTm) (d : StructDecl)
    (types : List Ty) (indices : List KTm) (es : List Ev := []) (bound : Bool := false) :
    Option (List (String × Ty)) :=
  if indices.length == d.indices.length && types.length == d.typeParams.length &&
      boundsMetBy P d.typeParams types es ((d.indices.map (·.1)).zip indices) then
    let evs := evidenceFor d.typeParams es
    let types := (d.typeParams.map TyParam.name).zip types
    -- a logical field of type `ModelOf<a>` names `a::model`, the type
    -- argument's model type (`types.logical.model`)
    let models := (types.filter (!·.2.isConst)).map fun (a, T) => (modelName a, model T)
    -- A dependent index may call a logic function at a type parameter.
    -- Instantiate its reader too, under exactly the same binders.
    let readers := types.filterMap fun (a, T) =>
      let x := modelFnName a
      if d.fields.any (fun (_, U) => U.mentions x (·.anyVar (· == x)) (·.anyVar (· == x)))
      then some (x, read T) else none
    let σ := typeTerms P image model read types d.typeParams evs ++ models ++ readers ++
      (d.indices.map (·.1)).zip indices
    -- with `bound` (`fieldsBound`), field `j` is under the binders of the
    -- `j` fields before it, which an argument written outside is not
    some (d.fields.mapIdx fun j f =>
      let σ := if bound then σ.map fun (x, t) => (x, t.lift j 0) else σ
      (f.1, P.declTyAt d.typeParams types evs σ f.2))
  else none

/-- The terms for the logical variables `wanted` of a struct's or enum's
parameters, at an instance; none where the numbers of arguments differ or a
bound is unmet. -/
partial def Program.snapTerms (P : Program) (image model read : Ty → KTm) (wanted : List String)
    (n : String) (types : List Ty) (indices : List KTm) (es : List Ev) :
    Option (List (String × KTm)) := do
  let (params, names) ← match P.structs.find? (·.name == n), P.enums.find? (·.name == n) with
    | some d, _ => some (d.typeParams, d.indices.map (·.1))
    | none, some d => some (d.typeParams, [])
    | none, none => none
  let ι := names.zip indices
  guard (types.length == params.length && indices.length == names.length &&
    boundsMetBy P params types es ι)
  let terms (v : String) (T : Ty) : List (String × KTm) :=
    ((v, fun (_ : Unit) => image T) :: (modelName v, fun _ => model T) ::
      (modelFnName v, fun _ => read T) :: (layoutName v, fun _ => layoutTerm P T) ::
      exactTerms P v T).filterMap fun (x, t) =>
      if wanted.contains x then some (x, t ()) else none
  -- a bound's associated types and dictionaries, only where one is wanted
  let own := params.flatMap fun a =>
    [a.name, modelName a.name, modelFnName a.name, layoutName a.name, fitsVar a.name] ++ exactNames a.name ++ names
  let bounded := if wanted.all own.contains then [] else params
  some (typeTermsWith P terms (varTerms P image model read) ((params.map (·.name)).zip types)
    bounded (evidenceFor params es) ++ ι)

/-- The variants of an enum at type arguments; none where the number of
type arguments differs or one does not meet its bounds. -/
partial def EnumDecl.variantsAt (P : Program) (image model read : Ty → KTm) (d : EnumDecl)
    (types : List Ty) (es : List Ev := []) : Option (List (String × List Ty)) :=
  if types.length == d.typeParams.length && boundsMetBy P d.typeParams types es then
    let evs := evidenceFor d.typeParams es
    let types := (d.typeParams.map TyParam.name).zip types
    let σ := typeTerms P image model read types d.typeParams evs
    some (d.variants.map fun v => (v.1, v.2.map (P.declTyAt d.typeParams types evs σ)))
  else none

/-- The model function of a struct, enum or tuple that holds a value whose
model is not read from its snapshot alone, such as one of a struct with its
own model (`Program.holdsOwn`): its model's constructor at the model of each
field, proofs left out (`types.logical.model.structural`). A snapshot's shape
does not say what a type argument of its parts was, so the conversion is
built while the types are at hand. The terms still go through the kernel's
check. Explicit arguments avoid restarting shape construction at full fuel. -/
partial def composedModel (P : Program) (shape : Ty → Option Shape) (model : Ty → Option KTm) (convert : Ty → KTm) (T : Ty) : Option KTm := do
  guard (P.holdsOwn T)
  let s ← shape T
  let dom := KTm.shapeTy s
  -- the model of `x`, a snapshot of a value of the type `U`
  let modelAt (U : Ty) (x : KTm) : KTm :=
    match U with
    | .named .. => if P.holdsOwn U then .app (convert U) x else
      match model U with
      | some M => .model x M
      | none => x
    | _ => .app (convert U) x
  -- the models of the fields `fs` of the value, the binder here
  let parts (fs : List (String × Ty)) (isProof : String → Bool) : List KTm :=
    (fs.mapIdx fun j (f, U) => (j, f, U)).filterMap fun (j, f, U) =>
      if isProof f then none else
        -- a field before it, which its type names by its binder, is that
        -- field of the value
        let place (i lvl : Nat) : KTm :=
          if i < j then .field (.bound lvl) ((fs.map (·.1)).getD (j - 1 - i) "")
          else .bound (i - j + 1 + lvl)
        some (modelAt (mapFreeTy place U) (.field (.bound 0) f))
  match T with
  | .tuple Us ps =>
    -- none where the tuple is seen by its snapshot
    let some (.shapeTy r) := model T | none
    let fs := Us.mapIdx fun i U => (toString i, U)
    return .lam dom (.record (r.lift 1 0) (.ofList (parts fs (ps.map toString).contains)))
  | .named n ts is es =>
    if let some e := P.enums.find? (·.name == n) then
      let M ← modelAtArgs P shape model e.typeParams (← e.model) ts
      let vs ← e.variantsAt P (imageWith P shape) (modelWith P shape model) convert ts es
      let arms := vs.map fun (v, us) =>
        let under (k : Nat) := mapFreeTy fun i lvl => .bound (i + k + lvl)
        let k := us.length
        let fields := us.mapIdx fun i u => modelAt (under (k + 1) u) (.bound (k - 1 - i))
        let body := apps (ctorOf v (M.lift (k + 1) 0)) fields
        (us.mapIdx fun i u => imageWith P shape (under (i + 1) u)).foldr .lam body
      let r := KTm.lam (dom.lift 1 0) (M.lift 2 0)
      return .lam dom (.cases (s.lift 1 0) (.bound 0) r (P.typeLevel M) (.ofList arms))
    let d ← P.structs.find? (·.name == n)
    let M ← modelAtArgs P shape model d.typeParams (← d.model) ts
    let fields ← d.fieldsBound.fieldsAt P (imageWith P shape) (modelWith P shape model) convert ts is es
      (bound := true)
    return .lam dom (apps (ctorOf "mk" (M.lift 1 0)) (parts fields d.proofs.contains))
  | _ => none

/-- The function from a type argument's snapshots to its models, as a
term: a type variable's is its model function variable, a type with a
model `fun x => model x : M`, and any other the identity. The model of a
type met in its own fields, those of `inside`, is not composed. -/
partial def modelFnWith (P : Program) (shape : Ty → Option Shape) (model : Ty → Option KTm) (inside : List Ty) : Nat → Ty → KTm
  | k, T =>
  -- an array's or a slice's: its list, each element mapped to its model,
  -- or the list itself where an element is its own model (RFC 0031)
  let seq (U : Ty) (xs : KTm) : KTm :=
    match k, model U with
    | k + 1, some M => .lam (imageWith P shape T) (listMap (P.typeLevel (imageWith P shape U)) (P.typeLevel M) (imageWith P shape U) M (modelFnWith P shape model inside k U) xs)
    | _, _ => .lam (imageWith P shape T) xs
  match normTy P T with
  | .char => .lam charTy (charModel (.bound 0))
  | .float w => .lam (intTy w false) (floatModel w (.bound 0))
  | .param a => .var (modelFnName a)
  | .assoc I N (.param a :: args) is _ => apps (.var (modelFnName (assocName a (boundKey P a I args) N))) is
  | .array U n =>
    let E := imageWith P shape U
    seq U (arrayList (P.typeLevel E) E (lenTm n) (.bound 0))
  | .str =>
    let E := intTy 8 false
    seq (.int 8 false false) (seqList 1 E (textRange P.usize) (.bound 0))
  | .slice U =>
    let E := imageWith P shape U
    let u := P.typeLevel E
    seq U (seqList u E (sliceRange P.usize u E) (.bound 0))
  | .static U => modelFnWith P shape model inside k U
  | T'@(.named n ts _ es) =>
    match k, P.structs.find? (·.name == n) with
    -- a struct's own model: its definition at the type arguments' logical
    -- variables and what their bounds bring, by the instance's evidence,
    -- applied to the snapshot (`types.logical.model.replace`)
    | k + 1, some d@{ own := some o, .. } =>
      let args := (d.typeParams.zip ts).flatMap fun (_, U) =>
        if let .const n := U then (constVarTerms P "" n).map (·.2) else
        [imageWith P shape U, modelWith P shape model U, modelFnWith P shape model inside k U, layoutTerm P U] ++
          (exactTerms P "" U).map (·.2 ())
      let brought := if o.bounds.isEmpty then [] else
        let vars := varTerms P (imageWith P shape) (modelWith P shape model) (modelFnWith P shape model inside k)
        let σ := typeTermsWith P vars vars ((d.typeParams.map (·.name)).zip ts) d.typeParams
          (evidenceFor d.typeParams es)
        o.bounds.map fun x => (σ.lookup x).getD (.unrepresented "a bound of a type with its own model")
      let dom := match shape T' with
        | some s => .shapeTy s
        | none => imageWith P shape T'
      .lam dom (apps (c o.fn) (args ++ brought ++ [.bound 0]))
    | k + 1, _ =>
      if P.within inside T' then structural T' else
      (composedModel P shape model (modelFnWith P shape model (T' :: inside) k) T').getD (structural T')
    | _, _ => structural T'
  | T'@(.tuple ..) =>
    match k with
    | k + 1 => (composedModel P shape model (modelFnWith P shape model inside k) T').getD (structural T')
    | 0 => structural T'
  | T' => structural T'
  where
  structural (T : Ty) : KTm :=
    -- the binder's domain is the snapshot type as a shape, so that the
    -- model reads it (`KTm.shape?`)
    let dom := match shape T with
      | some s => .shapeTy s
      | none => imageWith P shape T
    match model T with
    | some R => .lam dom (.model (.bound 0) R)
    | none => .lam dom (.bound 0)

/-- The snapshot type of a runtime type, where it is represented. A struct's
or enum's is its declaration's (`SnapDecl`) at the arguments for its
parameters, so its fields are not walked. The fuel bounds the nesting of the
type as it is written. -/
partial def shapeWithin (P : Program) : Nat → Ty → Option Shape
  | _, .bool => some (.scalar boolTy)
  | _, .char => some (.scalar charTy)
  | _, .tuple [] .. => some (.scalar unitTy)
  | _, .int w s _ => some (.scalar (intTy w s))
  -- A float snapshot observes its exact bits, including NaN payloads.
  | _, .float w => some (.scalar (intTy w false))
  | _, .logical (.ty A) _ => some (.scalar A)
  | _, .param a => some (.scalar (.var a))
  -- one type of pointers, whatever the target (`core.check.snapshot.ptr`)
  | _, .ptr _ => some (.scalar (.const "Ptr" []))
  -- the address is no part of it (`types.static`)
  | fuel + 1, .static T => shapeWithin P fuel T
  -- the telescope of its elements: element `i`, already under the binders
  -- of the elements before it, is not moved; a proof's snapshot is the
  -- proof (`types.tuple.dependent`)
  | fuel + 1, .tuple Us ps => do
    let shapes ← Us.mapM (shapeWithin P fuel)
    let proofAt (i : Nat) : Shape → Shape
      | .scalar A => if ps.contains i then .proof A else .scalar A
      | s => s
    some (.record "()" (.ofList (shapes.mapIdx fun i s => (toString i, proofAt i s))))
  | fuel + 1, .named n ts is es => do
    let d ← P.snaps.find? (·.name == n)
    let shape := shapeWithin P fuel
    let model := modelWithin P fuel
    let σ ← P.snapTerms (imageWith P shape) (modelWith P shape model)
      (modelFnWith P shape model [] Kernel.fuel) (d.params.map (·.1)) n ts is es
    let args ← d.params.mapM fun (x, _) => do
      match ← σ.lookup x with
      | .unrepresented _ => none
      | t => some t
    return .named n (.ofList args)
  | fuel + 1, .assoc I N ts is es =>
    match normTy P (.assoc I N ts is es) with
    | .assoc I N (.param a :: args) is _ =>
      if implementsTy P (.param a) I args then some (.scalar (apps (.var (assocName a (boundKey P a I args) N)) is)) else none
    | .assoc .. => none
    | T => shapeWithin P fuel T
  -- RFC 0031: a slice's contents are a list of its elements' snapshots with
  -- the proof that its length fits `usize`, an array's that list with the
  -- proof of its length
  -- Text has the same byte snapshot as a shared [u8]. Its type
  -- stays distinct so this cannot confer mutable slice operations.
  | _ + 1, .str => some (.scalar (seqTy 1 (intTy 8 false) (textRange P.usize)))
  | fuel + 1, .slice T => do
    let s ← shapeWithin P fuel T
    some (.scalar (sliceTy P.usize (P.shapeLevel s) s.asType))
  | fuel + 1, .array T n => do
    let s ← shapeWithin P fuel T
    some (.scalar (arrayTy (P.shapeLevel s) s.asType (lenTm n)))
  -- a logical trait value is a Phantom value: its snapshot is `()`.
  | _, .any _ _ (.logical ..) => some (.scalar unitTy)
  -- `core.any.kernel`: the opaque constant of the skeleton, applied to the
  -- snapshot types of the parts it abstracts.
  | fuel + 1, T@(.any ..) => do
    let (skeleton, holes) ← anySkeleton (normTy P T)
    let args := holes.map fun H => imageWith P (shapeWithin P fuel) H
    let us := args.map P.typeLevel
    some (.scalar (apps (c (anyConst skeleton) us) args))
  | _, _ => none

/-- The model type of a runtime type (`types.logical.model.structural`),
where it is represented: an integer's is `Nat` or `Int`, any other scalar
and a logical type are their own, a permission's is `()`, a struct or enum's is the inductive type
its declaration names as its model at each type argument's snapshot type
and model type. A type
parameter's, and an associated type's of one, is its model variable. -/
partial def modelWithin (P : Program) : Nat → Ty → Option KTm
  | _, .char => some (c "Nat")
  | _, .float w => some (intTy w false)
  | _, .bool => some boolTy
  | _, .tuple [] .. => some unitTy
  | _, .int _ s _ => some (c (if s then "Int" else "Nat"))
  | _, .logical (.ty A) _ => some A
  | _, .param a => some (.var (modelName a))
  | fuel + 1, .named n ts _ _ => do
    -- a struct's own model, at its type arguments' snapshot and model
    -- types (`types.logical.model.replace`)
    if let some o := (P.structs.find? (·.name == n)).bind (·.own) then
      let d ← P.structs.find? (·.name == n)
      let σ ← (d.typeParams.zip ts).flatMapM fun (a, T) => do
        if let .const n := T then return constVarTerms P a.name n
        let I := imageWith P (shapeWithin P fuel) T
        pure [(a.name, I), (modelName a.name, (modelWithin P fuel T).getD I)]
      return o.ty.subst σ
    -- a struct's or enum's model, at each type argument's snapshot type
    -- and model type (`types.logical.model.structural`)
    let (ps, M) ← ((P.structs.find? (·.name == n)).bind fun d => d.model.map (d.typeParams, ·)) <|>
      ((P.enums.find? (·.name == n)).bind fun d => d.model.map (d.typeParams, ·))
    modelAtArgs P (shapeWithin P fuel) (modelWithin P fuel) ps M ts
  | fuel + 1, .assoc I N ts is es =>
    match normTy P (.assoc I N ts is es) with
    | .assoc I N (.param a :: args) is _ =>
      if implementsTy P (.param a) I args then some (apps (.var (modelName (assocName a (boundKey P a I args) N))) is) else none
    | .assoc .. => none
    | T => modelWithin P fuel T
  -- a tuple's is the tuple of its components' models, each a component's
  -- snapshot type where it has no model of its own, its proofs left out,
  -- each component named by its position; none where no component has
  -- one, or where one mentions a component before it, the tuple then
  -- being seen by its snapshot type (`types.tuple.dependent`)
  | fuel + 1, .tuple Us ps => do
    let kept := (List.range Us.length).filter (!ps.contains ·)
    let ms := kept.map fun i => modelWithin P fuel (Us.getD i .never)
    if ms.all Option.isNone then none
    let parts ← (kept.zip ms).mapM fun (i, m) => do
      let U := Us.getD i .never
      let s := shapeWithin P fuel U
      if s.any (·.boundBelow i 0) then none
      -- a component with neither leaves the tuple with no model
      let r ← m <|> s.map Shape.asType
      if r.boundBelow i 0 then none
      pure (toString i, r.drop i 0)
    some (.shapeTy (.record "()" (.ofList (parts.mapIdx fun j (f, r) => (f, .scalar (r.lift j 0))))))
  -- an array's or a slice's is the list of its elements' models
  -- (`types.logical.model.structural`)
  | _ + 1, .str => some (listTy 1 (c "Nat"))
  | fuel + 1, .static T => modelWithin P fuel T
  | fuel + 1, .array T _ | fuel + 1, .slice T => do
    let M ← (modelWithin P fuel T) <|> ((shapeWithin P fuel T).map Shape.asType)
    some (listTy (P.typeLevel M) M)
  | _, _ => none
end

/-- Place the fields before `field` without tail padding. Keep the
enclosing record in the term, since a later field can exceed the limit.
The result has the same bound and snapshot as a size query. -/
def offsetTerm (P : Program) (T : Ty) (field : String) : Option KTm := do
  let .named n args _ es := normTy P T | none
  let d ← P.structs.find? (·.name == n)
  let max : KTm := .nat P.maxSize
  let mut p := apps (c "Layout.placed") [.nat 0, .nat 0, .nat 0, c "Layout.nothing"]
  for (f, t) in d.fields do
    if t matches .logical .. then continue
    let l := layoutTerm P (P.partTyAt d.typeParams args es t)
    if f == field then
      let off := apps (c "Layout.offset") [max, p, l, layoutTerm P T]
      let size ← primValue (.mem .sizeOf) ["T"] [] (.int P.usize false true) []
      return size.subst [(layoutName "T", off)]
    p := apps (c "Layout.field") [max, p, l]
  none

/-- The snapshot type of a runtime type, from outside it. -/
def shapeOfTy (P : Program) : Nat → Ty → Option Shape := shapeWithin P

/-- The model type of a runtime type, from outside it. -/
def modelOfTy (P : Program) : Nat → Ty → Option KTm := modelWithin P

/-- The snapshot type of a type argument, as a term. -/
def image (P : Program) (T : Ty) : KTm := imageWith P (shapeOfTy P fuel) T

/-- The model type of a type argument, as a term; a type whose
declaration names no model, or that holds one, is seen by its snapshot
type. One that has neither, as a function has, gives a term that the kernel
refuses: no type may stand in for it, since a law about the other type would
count for this one. -/
def modelImage (P : Program) (T : Ty) : KTm :=
  modelWith P (shapeOfTy P fuel) (modelOfTy P fuel) T

def modelFnF (P : Program) := modelFnWith P (shapeOfTy P fuel) (modelOfTy P fuel) []

def modelFn (P : Program) (T : Ty) : KTm := modelFnF P fuel T

/-- A type variable's snapshot type, model type and model function, each a
type in `Type` but the function, and its layout and its exact type. -/
def typeVarContext (maxSize : Nat) (v : String) (u vLevel : ProofKernel.Univ := 1) : List (String × KTy) :=
  [(v, .ty (.sort u)), (modelName v, .ty (.sort vLevel)),
   (modelFnName v, .ty (.pi (.var v) (.var (modelName v)))), (layoutName v, .ty (layoutType maxSize))] ++
    (exactNames v).map (·, .ty exactVarType)

/-- The variables of an associated type of a type variable that takes
logical parameters of types `As` (`gen.assoc`): each a function of the
indices, the model function taking them before the snapshot. -/
def indexedVarContext (maxSize : Nat) (v : String) (As : List KTm) (u vLevel : ProofKernel.Univ := 1) : List (String × KTy) :=
  let pis (body : KTm) : KTm := As.foldr (fun A b => .pi A b) body
  let args (lift : Nat) : List KTm := (List.range As.length).reverse.map (.bound <| · + lift)
  [(v, .ty (pis (.sort u))), (modelName v, .ty (pis (.sort vLevel))),
   (modelFnName v, .ty (pis (.pi (apps (.var v) (args 0)) (apps (.var (modelName v)) (args 1))))),
   (layoutName v, .ty (pis (layoutType maxSize)))] ++ (exactNames v).map (·, .ty (pis exactVarType))

/-- What a type variable `v` instantiated at `T` replaces, from outside
`T` (`varTerms`). -/
def typeVarTerms (P : Program) (image : Ty → KTm) (v : String) (T : Ty) : List (String × KTm) :=
  varTerms P image (modelImage P) (modelFn P) v T

/-- The observation belongs to the source type. Unrelated types can
have the same snapshot type or the same layout. -/
def storageName (a : String) := a ++ "::common_storage"

def storageType (A : KTm) : KTm :=
  let bytes := listTy 1 (intTy 8 false)
  .pi bytes (.pi A (.pi (c "Nat") (.pi (c "Nat") bytes)))

def storageTerm (P : Program) (image : Ty → KTm) (T : Ty) : KTm := Id.run do
  if let .param a := T then return .var (storageName a)
  if let .named n ts _ es := T then
    if let some d := P.enums.find? (·.name == n) then
      if let some body := d.storage then
        let vars := typeVarTerms P image
        let σ := typeTermsWith P vars vars ((d.typeParams.map (·.name)).zip ts)
          d.typeParams (evidenceFor d.typeParams es)
        return body.subst σ
  -- Keep the opaque bytes supplied by the caller whenever the
  -- declaration has no equation. In particular they are not zeroes.
  return .lam (listTy 1 (intTy 8 false)) (.lam (image T) (.lam (c "Nat") (.lam (c "Nat") (.bound 3))))

/-- An accessor reborrows the contents of a slice, never its descriptor.
Only the type parameters of a byte view carry these two variables. -/
def extentContext (q : TyParam) : List (String × KTy) :=
  if !q.byteExtent then [] else
  [(q.name ++ "::value_size", .ty (.pi (.var q.name) (c "Nat"))),
   (q.name ++ "::fits_bytes", .ty (.pi (c "Nat") (.sort 0))),
   (q.name ++ "::place_align", .ty (c "Nat"))]

def extentTerms (P : Program) (image : Ty → KTm) (types : List (String × Ty))
    (params : List TyParam) : List (String × KTm) := Id.run do
  let mut out := []
  for q in params do
    if !q.byteExtent then continue
    let some t := types.lookup q.name | continue
    let size (a : Ty) := apps (c "Layout.size") [.nat P.maxSize, layoutTerm P a]
    let n := KTm.bound 0
    let count (e : KTm) :=
      let u := P.typeLevel e
      listLen u e (seqList u e (sliceRange P.usize u e) n)
    let bind (s f : KTm) := (KTm.lam (image t) s, KTm.lam (c "Nat") f)
    let (s, f) := match t with
      | .param x => if P.scope.any (fun p => p.name == x && p.byteExtent) then
          (KTm.var (x ++ "::value_size"), KTm.var (x ++ "::fits_bytes"))
        else bind (size t) (eq (c "Nat") n (size t))
      | .str =>
        let byte := intTy 8 false
        bind (listLen 1 byte (seqList 1 byte (textRange P.usize) n)) (natLe n (.nat P.usizeMax))
      | .slice e =>
        let step := size e
        let op (k : String) := apps (c k) [n, step]
        bind (apps (c "Nat.mul") [count (image e), step])
          (andProp (natLt (.nat 0) step) (andProp (eq (c "Nat") (op "Nat.mod") (.nat 0))
            (natLe (op "Nat.div") (.nat P.usizeMax))))
      | _ => bind (size t) (eq (c "Nat") n (size t))
    let align (a : Ty) := apps (c "Layout.align") [.nat P.maxSize, layoutTerm P a]
    let place := match t with
      | .slice e => align e
      | .str => KTm.nat 1
      | .param x => if P.scope.any (fun p => p.name == x && p.byteExtent) then
          KTm.var (x ++ "::place_align") else align t
      | _ => align t
    out := (q.name ++ "::place_align", place) :: (q.name ++ "::value_size", s) ::
      (q.name ++ "::fits_bytes", f) :: out
  return out

/-- Type arguments as terms for every logical variable of the type
parameters `params`: snapshot types, model types, model functions,
layouts and dictionaries. -/
def typeModelTerms (P : Program) (image : Ty → KTm) (types : List (String × Ty))
    (params : List TyParam) (evs : List (String × List Ev) := []) : List (String × KTm) :=
  typeTermsWith P (typeVarTerms P image) (typeVarTerms P image) types params evs ++
    extentTerms P image types params ++
    types.filterMap fun (a, T) =>
      if T matches .const _ then none else some (storageName a, storageTerm P image T)

/-- The fields of a struct type. -/
def fieldsOf (P : Program) : Ty → Option (List (String × Ty))
  | .tuple Us .. => some ((List.range Us.length).map fun i => (toString i, tupleElement Us i))
  | .named n ts is es => do
    let d ← P.structs.find? (·.name == n)
    -- nothing builds a foreign object or the content of a cell, takes it
    -- apart or reaches a part
    guard (!d.foreign && d.cell.isNone)
    d.fieldsNamed.fieldsAt P (image P) (modelImage P) (modelFn P) ts is es
  | _ => none

/-- `T`, if `S` is the content of a cell that holds a `T` (`cell.primitive`). -/
def cellOf (P : Program) (S : Ty) : Option Ty := do
  let .named n [T] _ _ := S | none
  let d ← P.structs.find? (·.name == n)
  guard d.cell.isSome
  pure T

/-- The fields of a struct type at run time: those of `fieldsOf`, and what a
cell hides. -/
def storedOf (P : Program) (T : Ty) : Option (List (String × Ty)) :=
  match cellOf P T with
  | some content => some [(cellContent, content)]
  | none => fieldsOf P T

/-- `T`, if `S` is the union `Slot<T>` (`mem.slot`): a variant without a
payload, then one with a `T`. -/
def slotOf (P : Program) (S : Ty) : Option Ty := do
  let .named n ts _ es := S | none
  let d ← P.enums.find? fun d => d.name == n && d.union
  let [(_, []), (_, [T])] ← d.variantsAt P (image P) (modelImage P) (modelFn P) ts es | none
  return T

/-- `T`, if `S` is a `StaticMut<T>` (`static.mut.handle`): a struct of the
static's key, a logical number, its storage, a `Slot<T>`, and the mark that
says whether the storage is held, a `Slot<bool>`. -/
def staticMutOf (P : Program) (S : Ty) : Option Ty := do
  -- the declaration tells most structs apart, before the fields are read at
  -- the type's arguments
  let .named n .. := S | none
  let [(_, .logical (.ty key) _), _, _] := (← P.structs.find? (·.name == n)).fields | none
  guard (key == c "Nat")
  let [_, (_, storage), (_, mark)] ← fieldsOf P S | none
  guard (slotOf P mark == some .bool)
  slotOf P storage

/-- The first variant of `S`, if it is a union. -/
def firstOfUnion (P : Program) (S : Ty) : Option String := do
  let .named n .. := S | none
  let d ← P.enums.find? fun d => d.name == n && d.union
  return (← d.variants.head?).1

/-- The value of a `static mut`: its key, a storage and a mark of which the
value says that they are unwritten. Any bytes are such a union, so the
value stays true whatever is written there, and no read of the place gives
what they are (`core.check.select`). -/
def staticMutValue (P : Program) (d : StaticDecl) : KTm :=
  let value : Option KTm := do
    let values ← (← fieldsOf P d.ty).mapM fun (_, U) =>
      match firstOfUnion P U with
      | some v => return .variant (← shapeOfTy P fuel U) v .nil
      | none => some (c (staticKey d.name))
    return .record (← shapeOfTy P fuel d.ty) (.ofList values)
  value.getD (.unrepresented "a static mut")

/-- The field `f` of `T` is mentioned by the type of a sibling, which
names it (`values.open.dependent`): a write to it alone would leave that
sibling's type about another value. -/
def dependedOnTy (P : Program) (T : Ty) (f : String) : Bool :=
  match fieldsOf P T with
  | some fs =>
    let f := fieldName f
    fs.any fun (_, U) => U.mentions f (·.anyVar (· == f)) (·.anyVar (· == f))
  | none => false

/-- The body `t` of a binder with its variable replaced by `v`. -/
def KTm.instantiate (t v : KTm) : KTm :=
  t.mapFree (fun j d => if j == 0 then v.lift d 0 else .bound (j - 1 + d)) 0

/-- Whether a binder of the type `t` is for a type, or for one at each value of
its indices, and not for a term, as a predicate is. -/
def KTm.isTypeFamily : KTm → Bool
  | .sort _ => true
  | t =>
    let rec ends : KTm → Bool
      | .pi _ B => ends B
      | .sort u => u != 0
      | _ => false
    ends t

/-- The type of what the interface of `t` takes for the associated type `n`,
where that is a term, such as the layout of the receiver, and not a type. It
is under the binders before it: those of the receiver, the parameters and the
associated types before `n`. -/
def TraitDecl.termBinder (P : Program) (t : TraitDecl) (n : String) : Option KTm :=
  let rec binder : Nat → KTerm → Option KTm
    | 0, .pi A _ => if (embed A).isTypeFamily then none else some (embed A)
    | i + 1, .pi _ B => binder i B
    | _, _ => none
  let rec interface : Nat → KTm → Option KTm
    | 0, .lam A _ => if A.isTypeFamily then none else some A
    | i + 1, .lam _ b => interface i b
    | i, .const name _ => do
      let type ← (P.inductives.find? (·.name == name)).map (·.type) <|>
        (P.definitions.find? (·.name == name)).map (·.type)
      binder i type
    | _, _ => none
  if t.assocs.contains n then
    interface (1 + t.params.length + t.assocs.idxOf n) t.interface
  else none

/-- The logical variables of the type and const parameters in scope: the const
ones first, since a bound may name one, in a type or an index; then those of
every type parameter and its bounds' associated types; and then the bounds'
dictionaries, whose types may name any of them. A bound's interface is at its
associated types: the variables of each, or, where the bound binds it
(`N = U`), `U`'s model type. `ps` are the parameters whose variables are
asked for, all of them in scope: what their bounds say is read where the
whole scope is known, so a bound may name the other parameters. -/
def scopeContextOf (P : Program) (ps : List TyParam) : List (String × KTy) :=
  let vars := P.levelVars
  let sortOf (x : String) : ProofKernel.Univ :=
    if vars.contains x then .param (vars.idxOf x) else 1
  let context (x : String) := typeVarContext P.maxSize x (sortOf x) (sortOf (modelName x))
  let consts := (ps.filter (·.const)).flatMap (constVarContext P ·.name)
  let scope := (ps.filter (!·.const)).map fun a => (a, boundSlots P a)
  let indexTys (a : TyParam) (t : TraitDecl) (b : Bound) (N : String) : List Ty :=
    P.assocIndexTys t N (.param a.name) b.args
      (P.broughtEv a (boundsEv [a]) (Bound.isAt b.trait b.args))
  -- what a bound's interface takes for an associated type: its variables, or,
  -- where the bound binds it, the model type of the type it is bound to
  let assocModel (a : TyParam) (key : String) (t : TraitDecl) (b : Bound) (n : String) : KTm :=
    match b.bindings.lookup n with
    -- an indexed one's is a function of its indices, constant at
    -- the bound's type
    | some u => ((indexTys a t b n).map (modelImage P)).foldr (fun A body => .lam A body) (modelImage P u)
    | none => .var (modelName (assocName a.name key n))
  let types := scope.flatMap fun (a, slots) =>
    context a.name ++ extentContext a ++
    [(storageName a.name, .ty (storageType (.var a.name)))] ++ (slotOrder P slots).flatMap fun (key, b) =>
      match P.traits.find? (·.name == b.trait) with
      | some t => t.assocs.zipIdx.flatMap fun (N, k) =>
          -- one that the interface takes a term for is a variable of that
          -- term's type, not a type
          if let some A := t.termBinder P N then
            let before := .var (modelName a.name) :: b.args.map (modelImage P) ++
              (t.assocs.take k).map (assocModel a key t b)
            let A := .ty (before.reverse.foldl KTm.instantiate A)
            let x := assocName a.name key N
            [(x, A), (modelName x, A)]
          else match indexTys a t b N with
          | [] => context (assocName a.name key N)
          -- its indices are logical values, of their types' models, as
          -- the trait's interface takes them
          | As =>
            let x := assocName a.name key N
            indexedVarContext P.maxSize x (As.map (modelImage P)) (sortOf x) (sortOf (modelName x))
      | none => []
  let dicts := scope.flatMap fun (a, slots) =>
    (slotOrder P slots).flatMap fun (key, b) =>
      match P.traits.find? (·.name == b.trait) with
      | some t =>
        let models := t.assocs.map (assocModel a key t b)
        -- a supertrait's dictionary is the slot of that application
        let supers := (t.superDictsAt (.param a.name) b.args).map fun S =>
          let slot := match slots.find? (fun (_, o) => o.trait == S.trait && o.args == S.args) with
            | some (k, _) => k
            | none => S.trait
          KTm.var (dictName a.name slot)
        [(dictName a.name key,
          .ty (P.interfaceAt t (.var (modelName a.name)) (b.args.map (modelImage P)) models supers))]
      | none => []
  consts ++ types ++ dicts

/-- The logical variables of the whole scope (`scopeContextOf`). -/
def scopeContext (P : Program) : List (String × KTy) := scopeContextOf P P.scope

/-! ## Lowering to the kernel -/

/-- The snapshot shape a binder's domain names, if it is one. -/
def KTm.shape? : KTm → Option Shape
  | .shapeTy s => some s
  | _ => none

/-- The type declarations of a program: what lowering reads of it. -/
structure TypeDecls where
  inductives : List ProofKernel.Inductive := []
  structs : List StructDecl := []
  enums : List EnumDecl := []
  snaps : List SnapDecl := []

/-- The declaration of a named shape, with its variants' fields at its
arguments. -/
def TypeDecls.snapAt (D : TypeDecls) (n : String) (args : KTms) :
    Except String (SnapDecl × List (String × Fields)) := do
  let some d := D.snaps.find? (·.name == n) | throw s!"{n} has no snapshot type"
  unless d.params.length == args.toList.length do
    throw s!"the snapshot type of {n} at another number of arguments"
  return (d, d.variantsAt args.toList)

/-- The fields of a struct's or tuple's shape. -/
def TypeDecls.fieldsOf (D : TypeDecls) (s : Shape) (what : String) : Except String (List (String × Shape)) :=
  match s with
  | .record _ fs => pure fs.toList
  | .named n args => do
    let (d, [(_, fs)]) ← D.snapAt n args | throw what
    unless d.isStruct do throw what
    return fs.toList
  | _ => throw what

/-- The variants of an enum's shape, each with its payload's fields. -/
def TypeDecls.variantsOf (D : TypeDecls) (s : Shape) (what : String) : Except String (SnapDecl × List (String × Fields)) := do
  let .named n args := s | throw what
  let (d, vs) ← D.snapAt n args
  if d.isStruct then throw what
  return (d, vs)

def Program.types (P : Program) : TypeDecls := { P with }

/-- The shape of a term that names a struct or enum value, read from the
context, or for a variable the term binds, from the binder's domain
(`bound`, innermost last). A binder's domain was written under the binders
outside it, so its shape is read under the `i + 1` binders since. -/
partial def shapeOf (D : TypeDecls) (L : List (String × KTy)) (bound : List (Option Shape) := []) : KTm → Except String Shape
  -- the binder's shape, which may name binders outside it, moved to
  -- where the variable stands
  | .bound i =>
    match bound.reverse[i]? with
    | some (some s) => pure (s.lift (i + 1) 0)
    | _ => throw "a bound variable that is not a described runtime value"
  -- a variable of a snapshot type, written as the type or as the term
  -- `shapeTy s` naming it (`types.logical.snapshot`)
  | .var x =>
    match L.lookup x with
    | some (.snap s) | some (.defined (.snap s) _) => pure s
    | some (.ty (.shapeTy s)) | some (.defined (.ty (.shapeTy s)) _) => pure s
    | _ => throw s!"{x} is not a described runtime value"
  -- a field read as a struct or enum; one whose snapshot names the
  -- fields before it is read at those fields of the value
  -- (`types.tuple.dependent`)
  | .field t f => do
    let fs ← D.fieldsOf (← shapeOf D L bound t) s!"a field {f} of a value that is not a struct"
    let some i := fs.findIdx? (·.1 == f) | throw s!"no field {f}"
    let s := fs[i]!.2
    -- outside the binders of the fields before it: field `j` before it,
    -- `i - 1 - j` binders out, is that field of `t`
    let s := if s.boundBelow i 0 then
        s.mapFree (fun j d =>
          if j < i then (KTm.field t (fs[i - 1 - j]!).1).lift d 0
          else .bound (j - i + d)) 0
      else s.drop i 0
    match s with
    | .scalar (.shapeTy inner) => pure inner
    | s => pure s
  -- An indexed record has the element shape carried by the checked read.
  | .app (.app (.app (.app (.const "List.get" _) (.shapeTy s)) _) _) _ => pure s
  | .setField t _ _ => shapeOf D L bound t
  | .record s _ | .variant s _ _ => pure s
  -- a tuple's model, whose type is the snapshot type of its components'
  -- models (`modelOfTy`)
  | .model _ (.shapeTy s) => pure s
  -- a case into a snapshot type, as a payload write states it
  | .cases _ _ (.lam _ (.shapeTy s)) _ _ => pure s
  | _ => throw "the type of this term is not a struct's snapshot type"

/-- A value of this shape is modeled through a struct with its own model
(`types.logical.model.replace`): it is one, or a part that its model reads
is. `KTm.model` is the structural model, so it is not the model of such a
value. A struct whose declaration names no model is seen by its snapshot,
whatever it holds. A type that contains itself has no structural model
either. -/
partial def Shape.holdsOwnModel (D : TypeDecls) : Shape → Bool
  | .proof _ => false
  | .scalar (.shapeTy s) => s.holdsOwnModel D
  -- an array's or a slice's snapshot (`seqTy`)
  | .scalar (.app (.app (.const "PSigma" _) (.app (.const "List" _) (.shapeTy s))) _) =>
    s.holdsOwnModel D
  | .scalar _ => false
  | .record _ fs => fs.toList.any (·.2.holdsOwnModel D)
  | .named n args =>
    let modeled := match D.structs.find? (·.name == n) with
      | some { own := some _, .. } => some true
      | some d => if d.model.isNone then some false else none
      | none => if D.enums.any (fun d => d.name == n && d.model.isSome) then none else some false
    modeled.getD <| match D.snapAt n args with
      | .ok (d, vs) => d.recursive || vs.any fun (_, fs) => fs.toList.any (·.2.holdsOwnModel D)
      | .error _ => false

private def ownModelHeld : String :=
  "the structural model of a value that holds one with its own model or contains itself"

/-- The index of the variable among the binders: the names of `L` outermost
first, then `depth` binders of the term itself. -/
private def varIndex (names : List String) (depth : Nat) (x : String) : Except String Nat :=
  match names.reverse.findIdx? (· == x) with
  | some i => pure (i + depth)
  | none => throw s!"no logical variable {x} in scope"

private def TypeDecls.fieldLevel (D : TypeDecls) : KTerm → ProofKernel.Univ
  | .app f _ => D.fieldLevel f
  | .constant "PSigma" [u, v] => (u.join v).join 1
  | .constant n us =>
    if let some i := D.inductives.find? (·.name == n) then putLevel us (resultSort i.type)
    else match D.snaps.find? (·.type == n) with
      | some d => us.foldl ProofKernel.Univ.max d.level
      | none => 1
  | _ => 1

/-- Keep a type binder's sort as well as the shapes of value binders.
A tuple or a named snapshot under the binder can mention this type. -/
private def binderInfo : KTm → Option Shape
  | .sort u => some (.scalar (.sort u))
  | t => t.shape?

private partial def TypeDecls.levelIn (D : TypeDecls) (L : List (String × KTy)) (bound : List (Option Shape))
    (t : KTerm) : ProofKernel.Univ := Id.run do
  if let .sort u := t then return .succ u
  if let .pi a b := t then
    let extra := match a with | .sort u => some (Shape.scalar (.sort u)) | _ => none
    let v := D.levelIn L (bound ++ [extra]) b
    if v == .num 0 then return 0
    return .max (D.levelIn L bound a) v
  if let .bound i := t then
    let depth := bound.length
    if i < depth then
      if let some (some (.scalar (.sort u))) := bound.reverse[i]? then return u
    else
      if let some (_, .ty (.sort u)) := L.reverse[i - depth]? then return u
  return D.fieldLevel t

private def TypeDecls.snapLevels (D : TypeDecls) (L : List (String × KTy)) (bound : List (Option Shape))
    (d : SnapDecl) (args : List KTerm) : List ProofKernel.Univ :=
  d.levelSlots.foldl (fun us (i,j) =>
    match args[i]? with
    | some a => us.set j (D.levelIn L bound a)
    | none => us) (List.replicate d.levels.length 1)

/-- The bound variable `k` is nowhere in `t`, but for the places where
`idle J j` says that the `j`-th parameter of the inductive type `J` stands. -/
private partial def absent (idle : String → Nat → Bool) (k : Nat) (t : KTerm) : Bool :=
  let rec spine : KTerm → List KTerm → KTerm × List KTerm
    | .app f a, args => spine f (a :: args)
    | f, args => (f, args)
  match t with
  | .bound i => i != k
  | .app .. => match spine t [] with
    | (.constant J _, args) => args.zipIdx.all fun (a, j) => a == .bound k && idle J j || absent idle k a
    | (f, args) => (f :: args).all (absent idle k)
  | .lam A b | .pi A b => absent idle k A && absent idle (k + 1) b
  | .letE A v b => absent idle k A && absent idle k v && absent idle (k + 1) b
  | .sort _ | .constant .. | .nat _ => true

/-- The declaration of the inductive type `I` says nothing about its `i`-th
parameter: it is nowhere in the types of `I` and of its constructors, but as
such a parameter of an inductive type. `I` is then the same type whatever
stands there. A trait's interface is one for a receiver that no law of the
trait speaks about. `seen` holds the parameters on the way. -/
partial def idleParam (D : TypeDecls) (seen : List (String × Nat)) (I : String) (i : Nat) : Bool :=
  seen.contains (I, i) || match D.inductives.find? (·.name == I) with
  | none => false
  | some d =>
    let rec silent : Nat → KTerm → Bool
      | 0, .pi _ b => absent (idleParam D ((I, i) :: seen)) 0 b
      | n + 1, .pi _ b => silent n b
      | _, _ => false
    i < d.params && (d.type :: d.ctors.map (·.type)).all (silent i)

/-- The inductive type whose parameters are the first arguments of the
constant `n`: `n` is the type, one of its constructors or its recursor. -/
def TypeDecls.paramsOf (D : TypeDecls) (n : String) : Option String :=
  (D.inductives.find? fun d => n == d.name || n == d.name ++ ".rec" || d.ctors.any (·.name == n)).map (·.name)

/-- An application whose arguments that proofs can't describe, as a
function's model type, are `Nat` where the declaration of an inductive type
says nothing about them (`idleParam`), since any type may stand there. -/
def fillIdle (D : TypeDecls) (t : KTm) : KTm :=
  let rec spine : KTm → List KTm → KTm × List KTm
    | .app f a, args => spine f (a :: args)
    | f, args => (f, args)
  match spine t [] with
  | (f@(.const n _), args) => match D.paramsOf n with
    | some I => apps f (args.zipIdx.map fun (a, i) =>
        if a matches .unrepresented _ && idleParam D [] I i then c "Nat" else a)
    | none => t
  | _ => t

mutual
partial def lower (D : TypeDecls) (L : List (String × KTy)) (names : List String) (bound : List (Option Shape)) :
    KTm → Except String KTerm
  | .var x => return .bound (← varIndex names bound.length x)
  | .bound i => pure (.bound i)
  | .sort u => pure (.sort u)
  | .const n us => pure (.constant n us)
  | .app f a@(.unrepresented _) =>
    match fillIdle D (.app f a) with
    | .app _ (.unrepresented what) => throw s!"{what} is not represented in the kernel logic"
    | t => lower D L names bound t
  | .app f a => return .app (← lower D L names bound f) (← lower D L names bound a)
  | .lam d b => return .lam (← lower D L names bound d) (← lower D L names (bound ++ [binderInfo d]) b)
  | .pi d b => return .pi (← lower D L names bound d) (← lower D L names (bound ++ [binderInfo d]) b)
  | .letE A v b =>
    return .letE (← lower D L names bound A) (← lower D L names bound v) (← lower D L names (bound ++ [binderInfo A]) b)
  | .nat n => pure (.nat (toString n))
  | .field t f => do
    let what := s!"a field {f} of a value that is not a struct"
    let s ← shapeOf D L bound t
    let some i := (← D.fieldsOf s what).findIdx? (·.1 == f) | throw s!"no field {f}"
    readField D L names bound s i (← lower D L names bound t)
  | .setField t f v => do
    let s ← shapeOf D L bound t
    let fs ← D.fieldsOf s s!"a field {f} of a value that is not a struct"
    unless fs.any (·.1 == f) do throw s!"no field {f}"
    let values := fs.map fun e => if e.1 == f then v else .field t e.1
    lower D L names bound (.record s (.ofList values))
  | .record s vs => do
    let values ← vs.toList.mapM (lower D L names bound)
    match s with
    | .record n fs =>
      let types ← fieldTypes D L names bound fs.toList
      let (tail, unit) := RuntimeModel.marker { name := n }
      RuntimeModel.telescopeValue types tail values unit
    | .named n args =>
      let what := "a struct value of a type that is not a struct"
      unless (← D.fieldsOf s what).length == values.length do throw s!"a value of {n} with another number of fields"
      let (d, _) ← D.snapAt n args
      let ps ← args.toList.mapM (lower D L names bound)
      return kapps (kc (d.ctor "mk") (D.snapLevels L bound d ps)) (ps ++ values)
    | _ => throw "a struct value of a type that is not a struct"
  | .variant s v vs => do
    let (d, variants) ← D.variantsOf s "an enum value of a type that is not an enum"
    let some fs := variants.lookup v | throw s!"no variant {v}"
    unless fs.toList.length == vs.toList.length do throw s!"the variant {v} with another number of components"
    let .named _ args := s | throw "an enum value of a type that is not an enum"
    let ps ← args.toList.mapM (lower D L names bound)
    return kapps (kc (d.ctor v) (D.snapLevels L bound d ps)) (ps ++ (← vs.toList.mapM (lower D L names bound)))
  | .isBool t b =>
    return kapps (kc "Eq" [1])
      [kc "Bool", ← lower D L names bound t, kc (if b then "Bool.true" else "Bool.false")]
  | .shapeTy s => lowerShape D L names bound s
  | .cases s t R u arms => do
    let (d, variants) ← D.variantsOf s "a case analysis of a value that is not an enum"
    unless variants.length == arms.toList.length do throw "the arms and the variants differ in number"
    let .named _ args := s | throw "a case analysis of a value that is not an enum"
    let ps ← args.toList.mapM (lower D L names bound)
    return kapps (d.casesFn u (D.snapLevels L bound d ps)) (ps ++ [← lower D L names bound R]
      ++ (← arms.toList.mapM (lower D L names bound)) ++ [← lower D L names bound t])
  | .model t R => do
    let s ← shapeOf D L bound t
    if s.holdsOwnModel D then throw ownModelHeld
    modelOfShape D L names bound [] 0 s (← lower D L names bound t) (← lower D L names bound R)
  | .unrepresented what => throw s!"{what} is not represented in the kernel logic"
  | .hole _ => throw "a proof is left to find"
  | .now _ x => throw s!"the value of {x} here is left to fill in"
/-- Field `i` of `value`, a term of the struct or tuple shape `s`. -/
partial def readField (D : TypeDecls) (L : List (String × KTy)) (names : List String) (bound : List (Option Shape))
    (s : Shape) (i : Nat) (value : KTerm) : Except String KTerm := do
  match s with
  | .record n fs =>
    RuntimeModel.telescopeProject (← fieldTypes D L names bound fs.toList) (RuntimeModel.marker { name := n }).1 value i
  | .named n args =>
    let (d, vs) ← D.snapAt n args
    let some (f, _) := (vs.flatMap (·.2.toList))[i]? | throw s!"no field {i}"
    let ps ← args.toList.mapM (lower D L names bound)
    return kapps (kc (d.get f) (D.snapLevels L bound d ps)) (ps ++ [value])
  | _ => throw "a field of a value that is not a struct"
/-- The model of `value`, a snapshot of shape `s`, at the kernel type `r`
(`types.logical.model.structural`): `value` itself where `r` is its own type,
as of a snapshot a struct keeps; an integer's value; any other scalar itself;
and of a struct or enum value the constructor of `r` for its variant applied
to `r`'s arguments and the models of its fields. A proof field has no model.

`s` was written under the binders of the fields before it, whose values
`inst` gives, the nearest first, and stands `out` binders further in than
where those fields' struct was written. `value`, `r` and `inst` are terms
here. -/
partial def modelOfShape (D : TypeDecls) (L : List (String × KTy)) (names : List String) (bound : List (Option Shape))
    (inst : List KTerm) (out : Nat) (s : Shape) (value r : KTerm) : Except String KTerm := do
  let s := match s with | .scalar (.shapeTy inner) => inner | s => s
  let k := inst.length
  let under := bound ++ List.replicate k none
  -- a term written where `s` was, `d` binders further in, as one here
  let here (d : Nat) (t : KTerm) : KTerm := RuntimeModel.mapBound d (fun j d =>
    match inst[j]? with
    | some v => RuntimeModel.shift d v
    | none => .bound (j - k + out + d)) t
  let type := here 0 (← lowerShape D L names under s)
  if type == r then return value
  -- the model at `r` of a part of `value`, `n` binders further in
  let part (n : Nat) := modelOfShape D L names bound (inst.map (RuntimeModel.shift n)) (out + n)
  match s with
  | .proof _ => pure value
  | .scalar A => do
    -- a value of a type variable `a` at `a`'s model type is `a::model_of` of it
    if let .var x := A then
      if names.contains (modelFnName x) then
        return .app (here 0 (← lower D L names under (.var (modelFnName x)))) value
    let (.constant "PSigma" [w, 0], [a, b]) := EnumModel.spine type | return value
    let fst := kapps (kc "PSigma.fst" [w, 0]) [a, b, value]
    if a == r then return fst
    -- an array's or a slice's list of its elements' models (`seqTy`), each
    -- element mapped to its model by the list's recursor
    match A, EnumModel.spine a, EnumModel.spine r with
    | .app (.app (.const "PSigma" _) (.app (.const "List" _) elem)) _,
      (.constant "List" [u], [E]), (.constant "List" [v], [M]) => do
      let list (u : ProofKernel.Univ) (t : KTerm) : KTerm := .app (kc "List" [u]) t
      let model ← part 3 (.scalar elem) (.bound 2) (RuntimeModel.shift 3 M)
      return kapps (kc "List.rec" [u, v])
        [E, .lam (list u E) (list v (RuntimeModel.shift 1 M)), .app (kc "List.Nil" [v]) M,
         .lam E (.lam (list u (RuntimeModel.shift 1 E)) (.lam (list v (RuntimeModel.shift 2 M))
           (kapps (kc "List.Cons" [v]) [RuntimeModel.shift 3 M, model, .bound 0]))),
         fst]
    | _, _, _ => return value
  | .record n fs =>
    let types := (← fieldTypes D L names under fs.toList).mapIdx fun j (t, u) => (here j t, u)
    struct n fs.toList fun i => RuntimeModel.telescopeProject types (RuntimeModel.marker { name := n }).1 value i
  | .named n args =>
    let args := (← args.toList.mapM (lower D L names under)).map (here 0)
    let .named _ written := s | throw "unreachable"
    let (d, variants) ← D.snapAt n written
    if d.isStruct then
      let fs := (variants.flatMap (·.2.toList))
      return ← struct n fs fun i => do
        let some (f, _) := fs[i]? | throw s!"no field {i}"
        return kapps (kc (d.get f) (D.snapLevels L bound d args)) (args ++ [value])
    let (.constant _ us, _) := EnumModel.spine r | throw "invalid enum model"
    let (ctors, params) ← EnumModel.ctorsAt D.inductives r
    unless ctors.length == variants.length do throw "the model of an enum at a type with other constructors"
    let arms ← (ctors.zip variants).mapM fun ((ctor, rs), (_, payload)) => do
      let fs := payload.toList
      let n := fs.length
      let runtime := fs.zipIdx.filter fun (e, _) => !(e.2 matches .proof _)
      unless rs.length == runtime.length do throw s!"the model {ctor} has a different number of fields"
      let types := (← fieldTypes D L names under fs).mapIdx fun j (t, _) => here j t
      -- `fun c0 .. cn => ctor params (model c0) .. (model cn)`; component
      -- `j` is written under the `j` before it, the binders here
      let models ← (runtime.zip rs).mapM fun ((f, j), r) =>
        modelOfShape D L names bound ((List.range j).map (.bound <| n - j + ·) ++ inst.map (RuntimeModel.shift n))
          (out + n) f.2 (.bound (n - 1 - j)) (RuntimeModel.shift n r)
      let arm := kapps (kc ctor us) (params.map (RuntimeModel.shift n) ++ models)
      return types.foldr .lam arm
    let cases := d.casesFn (D.levelIn L bound r) (D.snapLevels L bound d args)
    return kapps cases (args ++ [.lam type (RuntimeModel.shift 1 r)] ++ arms ++ [value])
  where
  struct (n : String) (fs : List (String × Shape)) (read : Nat → Except String KTerm) : Except String KTerm := do
    let values ← (List.range fs.length).mapM read
    let runtime := fs.zipIdx.filter fun (e, _) => !(e.2 matches .proof _)
    let models (rs : List KTerm) : Except String (List KTerm) := do
      unless rs.length == runtime.length do throw s!"the model of {n} has a different number of fields"
      (runtime.zip rs).mapM fun ((f, i), r) =>
        modelOfShape D L names bound ((values.take i).reverse ++ inst) out f.2 values[i]! r
    -- a tuple of models (`modelOfTy`): the product of its components' models
    if let some (rs, tail) := EnumModel.tupleParts r then
      let types := rs.mapIdx fun i (t, u) => (RuntimeModel.shift i t, u)
      return ← RuntimeModel.telescopeValue types tail (← models (rs.map (·.1))) (← EnumModel.markerValue tail)
    let (.constant _ us, _) := EnumModel.spine r | throw "invalid struct model"
    let ([(ctor, rs)], args) ← EnumModel.ctorsAt D.inductives r
      | throw "the model of a struct at a type with other than one constructor"
    return kapps (kc ctor us) (args ++ (← models rs))
partial def lowerShape (D : TypeDecls) (L : List (String × KTy)) (names : List String) (bound : List (Option Shape)) :
    Shape → Except String KTerm
  | .scalar A | .proof A => lower D L names bound A
  | .record n fs => do
    let types ← fieldTypes D L names bound fs.toList
    pure (RuntimeModel.telescopeType types (RuntimeModel.marker { name := n }).1)
  | .named n args => do
    let (d, _) ← D.snapAt n args
    let ps ← args.toList.mapM (lower D L names bound)
    return kapps (kc d.type (D.snapLevels L bound d ps)) ps
/-- The types of a record's fields: each under the binders of the fields
before it, which it mentions as bound variables, and in `Sort 0` for a
proof, else in `Type` (`types.logical.snapshot`). -/
partial def fieldTypes (D : TypeDecls) (L : List (String × KTy)) (names : List String) (bound : List (Option Shape))
    (fs : List (String × Shape)) : Except String (List (KTerm × ProofKernel.Univ)) := do
  let mut out := []
  let mut before : List (String × Shape) := []
  for (f, s) in fs do
    -- the nearest field before is the innermost binder
    let T ← lowerShape D L names (bound ++ before.map (some ·.2)) s
    out := out ++ [(T, match s with | .proof _ => 0 | _ => D.levelIn L (bound ++ before.map (some ·.2)) T)]
    before := before ++ [(f, s)]
  return out
end

def lowerTy (D : TypeDecls) (L : List (String × KTy)) (names : List String) (bound : List (Option Shape)) :
    KTy → Except String KTerm
  | .ty A => lower D L names bound A
  | .snap s => lowerShape D L names bound s
  | .none => throw "a type that is not represented in the kernel logic"
  | .defined A _ => lowerTy D L names bound A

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
def telescope (D : TypeDecls) (L : List (String × KTy)) : List String × List Entry :=
  L.foldl (fun (names, types) (x, A) =>
    let value : Option KTerm := match A with
      | .defined _ v => (lower D L names [] v).toOption
      | _ => none
    match lowerTy D L names [] A, A, value with
    | .ok T, .defined _ _, some v => (names ++ [x], types ++ [(T, some v)])
    | .ok T, _, _ => (names ++ [x], types ++ [(T, none)])
    | .error _, _, _ => (names, types)) ([], [])

/-! ## The snapshot types of a program's structs, enums and unions

Each is an inductive declaration (`core.check.snapshot.inductive`), derived
from the declaration's fields and checked by the kernel before anything uses
it. One the kernel refuses, because it stands in itself where an inductive
type may not, has no snapshot type (`types.snapshot.recursive`). -/

/-- The logical variables of a declaration, with their types: those of its
type and const parameters and their bounds, then its logical parameters. -/
def declContext (P : Program) (params : List TyParam) (indices : List (String × KTy)) :
    List (String × KTy) :=
  scopeContext { P with scope := params } ++ indices

/-- The variables of `L` that `used` names, themselves or through the types
of others it names, in the order of `L`. -/
def neededVars (L : List (String × KTy)) (used : List String) : List (String × KTy) :=
  (L.foldr (fun (x, A) (need, out) =>
    if need.contains x then (A.vars ++ need, (x, A) :: out) else (need, out)) (used, [])).2

/-- The declaration of `n`'s snapshot type, its fields read with the
declarations that `P` has so far; none where a field's type has none. -/
def Program.snapTemplate (P : Program) (n : String) : Option SnapDecl := do
  let decl (params : List TyParam) (indices : List (String × KTy)) (isStruct : Bool)
      (variants : List (String × Fields)) : SnapDecl :=
    { name := n, isStruct, variants
      level := (variants.map fun (_, fs) =>
        ({ P with scope := params }.fieldsLevel fs).atOrdinary).foldl max 1
      params := neededVars (declContext P params indices) (variants.flatMap (·.2.vars)) }
  let known : Shape → Option Shape
    | .scalar (.unrepresented _) => none
    | s => some s
  if let some d := P.structs.find? (·.name == n) then
    let P := { P with scope := d.typeParams }
    let fields ← d.fieldsBound.fieldsAt P (image P) (modelImage P) (modelFn P)
      (d.typeParams.map (·.arg)) (d.indices.map (.var ·.1)) (boundsEv d.typeParams) (bound := true)
    let shapes ← fields.mapM fun (f, T) => do
      let s ← known (← shapeOfTy P fuel T)
      pure (f, match s with
        | .scalar A => if d.proofs.contains f then .proof A else s
        | s => s)
    return decl d.typeParams d.indices true [("mk", .ofList shapes)]
  let d ← P.enums.find? (·.name == n)
  let P := { P with scope := d.typeParams }
  let variants ← d.variantsAt P (image P) (modelImage P) (modelFn P)
    (d.typeParams.map (·.arg)) (boundsEv d.typeParams)
  let variants ← variants.mapM fun (v, Ts) => do
    let shapes ← Ts.mapM fun T => do known (← shapeOfTy P fuel T)
    pure (v, match positional v shapes with
      | .record _ fs => fs
      | _ => .nil)
  return decl d.typeParams [] false variants

/-- Every declaration's snapshot type but those of `banned`. A declaration's
parameters are what its fields mention, which are arguments for the
parameters of the fields' own declarations: so the parameters start as none,
and its level as an ordinary type's, and they grow until nothing changes. -/
partial def Program.snapDecls (P : Program) (banned : List String) : List SnapDecl :=
  let names := (P.structs.map (·.name) ++ P.enums.map (·.name)).filter (!banned.contains ·)
  let rec go (snaps : List SnapDecl) : List SnapDecl :=
    let next := snaps.filterMap fun d => { P with snaps }.snapTemplate d.name
    if next == snaps then snaps else go next
  grouped (go (names.map fun n => { name := n, isStruct := P.structs.any (·.name == n) }))
where
  /-- Each declaration with its group (`types.group`): those that it reaches
  through the fields' types and that reach it. -/
  grouped (snaps : List SnapDecl) : List SnapDecl :=
    let named := snaps.map fun d => (d.name, (d.variants.flatMap (·.2.snapNames)).eraseDups)
    let step (reached : List String) : List String :=
      (reached ++ reached.flatMap fun n => (named.lookup n).getD []).eraseDups
    let rec close (reached : List String) : List String :=
      let next := step reached
      if next.length == reached.length then reached else close next
    let reach := named.map fun (n, first) => (n, close first)
    let reaches (a b : String) : Bool := ((reach.lookup a).getD []).contains b
    let names := (snaps.map (·.name)).eraseDups
    snaps.map fun d =>
      let group := names.filter fun n => n == d.name || (reaches d.name n && reaches n d.name)
      if group.length > 1 then { d with group := group.mergeSort (· ≤ ·) } else d

/-- The constants a kernel term names. -/
def constantsOf : KTerm → List String
  | .constant n _ => [n]
  | .app f a => constantsOf f ++ constantsOf a
  | .lam d b | .pi d b => constantsOf d ++ constantsOf b
  | .letE A v b => constantsOf A ++ constantsOf v ++ constantsOf b
  | _ => []

/-- Moves the free variables of `t`, those at or above `cutoff`, `n` further
out. -/
private def raise (n cutoff : Nat) (t : KTerm) : KTerm :=
  RuntimeModel.mapBound cutoff (fun j d => .bound (j + n + d)) t

/-- The inductive type of a declaration, and the types of its fields, each
under the binders of the parameters and of the fields before it, with the
universe each is in. -/
def SnapDecl.inductiveOf (D : TypeDecls) (d : SnapDecl) :
    Except String (ProofKernel.Inductive × List Entry × List (List (KTerm × ProofKernel.Univ))) := do
  let (names, es) := telescope D d.params
  unless names.length == d.params.length do
    throw s!"a parameter of the snapshot type of {d.name} has no type in the logic"
  let n := names.length
  let variants ← d.variants.mapM fun (v, fs) => return (v, ← fieldTypes D d.params names [] fs.toList)
  let self (k : Nat) : KTerm := kapps (kc d.type d.levels) ((List.range n).reverse.map (.bound <| · + k))
  let ctors := variants.map fun (v, ts) =>
    { name := d.ctor v, type := closePi es (ts.foldr (fun (t, _) b => .pi t b) (self ts.length)) : ProofKernel.Ctor }
  let fieldsLevel := RuntimeModel.productLevel (variants.flatMap Prod.snd)
  let level := d.levels.foldl ProofKernel.Univ.max fieldsLevel
  return ({ levelParams? := d.arity, name := d.type, params := n, type := closePi es (.sort level), ctors
            group := d.group.map (· ++ ".snap") }, es, variants.map (·.2))

/-- Whether a field's type of a snapshot type's declaration mentions the
type itself or one of its group. -/
def mentionsGroup (i : ProofKernel.Inductive) : Bool :=
  let rec inField : KTerm → Bool
    | .pi t b => (constantsOf t).any (fun c => c == i.name || i.group.contains c) || inField b
    | _ => false
  i.ctors.any (inField ·.type)

/-- What an application applies. -/
def headOf : KTerm → KTerm
  | .app f _ => headOf f
  | t => t

/-- Case analysis of a type that mentions itself or one of its group, into
`Prop` or, where `u` is the level parameter after the type's own, into any
`Sort u` above it, from the type `rec` of its recursor there. The recursor
has a motive for each type of the group and one for each type their fields
nest them in, then a case for each constructor of those, which also takes
what the motives give for the parts. Here the motives of other types are
trivial and what is known of a part is not used. -/
def SnapDecl.casesDef (d : SnapDecl) (es : List Entry) (fields : List (List (KTerm × ProofKernel.Univ))) (u : ProofKernel.Univ)
    (recTy : KTerm) : Except String ProofKernel.Definition := do
  let n := es.length
  let arms := fields.length
  let ps (k : Nat) : List KTerm := (List.range n).reverse.map (.bound <| · + k)
  let self (k : Nat) : KTerm := kapps (kc d.type d.levels) (ps k)
  let .constant name levels := d.casesFn u d.levels | throw "case analysis that is no constant"
  -- the parameters, the motive, the arms, the value
  let motive : KTerm := .pi (self 0) (.sort u)
  let armTys := (fields.zip d.variants).mapIdx fun i (ts, v, _) =>
    let m := ts.length
    -- under the parameters, the motive and the arms before this one
    let ts := ts.mapIdx fun j (t, _) => raise (i + 1) j t
    ts.foldr .pi (.app (.bound (i + m))
      (kapps (kc (d.ctor v) d.levels) (ps (i + 1 + m) ++ (List.range m).reverse.map .bound)))
  let close (mk : KTerm → KTerm → KTerm) (b : KTerm) : KTerm :=
    mk motive (armTys.foldr mk (mk (self (arms + 1)) b))
  let depth := arms + 2
  let (triv, star) : KTerm × KTerm := if u.isProp then (kc "True", kc "True.intro")
    else (kc "PUnit" [u], kc "PUnit.unit" [u])
  let mut ty := recTy
  -- how many of the type's own cases have come
  let mut own := 0
  for p in ps depth do
    let .pi _ b := ty | throw "the recursor has too few parameters"
    ty := EnumModel.instantiate p b
  let mut args := []
  let rec sortOf : KTerm → Bool
    | .pi _ b => sortOf b
    | .sort _ => true
    | _ => false
  for _ in [:1000] do
    let .pi A b := ty | break
    -- past the cases comes the value
    if A == self depth then break
    if sortOf A then
      let .pi T _ := A | throw "a motive that takes nothing"
      args := args ++ [if T == self depth then .bound (arms + 1) else .lam T triv]
    else
      let rec doms : KTerm → List KTerm × KTerm
        | .pi T b => let (Ts, e) := doms b; (T :: Ts, e)
        | e => ([], e)
      let (Ts, to) := doms A
      let k := Ts.length
      -- a case that gives the motive of the type is one of its own
      if headOf to == .bound (arms + 1 + k) then
        let m := (fields.getD own []).length
        args := args ++ [Ts.foldr .lam
          (kapps (.bound (arms - own + k)) ((List.range m).map fun j => .bound (k - 1 - j)))]
        own := own + 1
      else args := args ++ [Ts.foldr .lam star]
    ty := EnumModel.instantiate (args.getLastD triv) b
  return { name, levelParams? := if levels.isEmpty then none else some levels.length
           type := closePi es (close .pi (.app (.bound (arms + 1)) (.bound 0)))
           value := closeLam es (close .lam
             (kapps (.constant (d.type ++ ".rec") (d.levels ++ [u])) (ps depth ++ args ++ [.bound 0]))) }

/-- The definitions that read a struct's fields. The type of a field that
names those before it is read at those fields of the value. -/
def SnapDecl.getDefs (d : SnapDecl) (es : List Entry) (fields : List (List (KTerm × ProofKernel.Univ))) :
    List ProofKernel.Definition :=
  if !d.isStruct then [] else
  let n := es.length
  let ps (k : Nat) : List KTerm := (List.range n).reverse.map (.bound <| · + k)
  let self (k : Nat) : KTerm := kapps (kc d.type d.levels) (ps k)
  let fs := d.variants.flatMap (·.2.toList)
  let ts := fields.flatten
  let m := ts.length
  ts.zipIdx.map fun ((t, u), i) =>
    -- the field's type at the value that is `k` binders out, the
    -- parameters `k + 1` out
    let at_ (k : Nat) : KTerm := RuntimeModel.mapBound 0 (fun j depth =>
      if j < i then
        kapps (kc (d.get ((fs.map (·.1)).getD (i - 1 - j) "")) d.levels) (ps (k + 1 + depth) ++ [.bound (k + depth)])
      else .bound (j - i + k + 1 + depth)) t
    let arm := (ts.mapIdx fun j (t, _) => raise 1 j t).foldr .lam (.bound (m - 1 - i))
    { levelParams? := d.arity, name := d.get ((fs.map (·.1)).getD i "")
      type := closePi es (.pi (self 0) (at_ 0))
      value := closeLam es (.lam (self 0) (kapps (d.casesFn u d.levels)
        (ps 1 ++ [.lam (self 1) (RuntimeModel.mapBound 0 (fun j depth =>
            -- the parameters are one further out than in `at_ 0`
            .bound (if j == 0 then depth else j + 1 + depth)) (at_ 0)), arm, .bound 0]))) }

/-- What is admitted so far, in order. -/
private structure Sequence where
  inductives : List ProofKernel.Inductive := []
  definitions : List ProofKernel.Definition := []
  done : List String := []
  /-- The snapshot types with no place in the order: a cycle of them, or one
  the kernel refuses. -/
  banned : List String := []
  snaps : List SnapDecl := []

/-- `s` and then the inductive declaration `i`. -/
private def Sequence.push (s : Sequence) (i : ProofKernel.Inductive) : Sequence :=
  { s with inductives := s.inductives ++ [{ i with after := s.definitions.getLast?.map (·.name) }]
           done := i.name :: s.done }

/-- The snapshot type that the constant `c` is of or belongs to. -/
private def Program.snapOwner (P : Program) (c : String) : Option SnapDecl :=
  match c.splitOn ".snap" with
  | n :: _ :: _ => P.snaps.find? (·.name == n)
  | _ => none
mutual
/-- `s` with the declarations that `names` need, by `path`. -/
private partial def want (P : Program) (path : List String) (names : List String) (s : Sequence) : Sequence :=
  names.eraseDups.foldl (init := s) fun s c =>
    if let some d := P.snapOwner c then snap P path d s
    else match P.inductives.find? (·.name == c) with
      | some i => if i.after.all s.done.contains && !s.done.contains i.name then ind P path i s else s
      | none => s
private partial def ind (P : Program) (path : List String) (i : ProofKernel.Inductive) (s : Sequence) : Sequence :=
  if path.contains i.name || s.done.contains i.name then s else
  -- its group stands side by side
  let group := if i.group.isEmpty then [i]
    else i.group.filterMap fun n => P.inductives.find? (·.name == n)
  let types := group.map (·.name)
  let names := group.flatMap fun m => constantsOf m.type ++ m.ctors.flatMap (constantsOf ·.type)
  let s := want P (types ++ path) (names.filter (!types.contains ·)) s
  if types.any s.done.contains then s else group.foldl (·.push ·) s
private partial def snap (P : Program) (path : List String) (d : SnapDecl) (s : Sequence) : Sequence :=
  if s.done.contains d.type || s.banned.contains d.name then s else
  let refused (s : Sequence) : Sequence := { s with banned := s.banned ++ d.members }
  -- a cycle through a logical type
  if path.contains d.type then
    refused { s with banned := s.banned ++ (path.takeWhile (· != d.type)).filterMap fun c =>
        (P.snapOwner c).map (·.name) }
  else
  let group := d.members.filterMap fun n => P.snaps.find? (·.name == n)
  let types := group.map (·.type)
  match group.mapM (·.inductiveOf P.types) with
  | .error _ => refused s
  | .ok first =>
    let names := first.flatMap fun (i, _, _) => constantsOf i.type ++ i.ctors.flatMap (constantsOf ·.type)
    let names := names.filter fun c => !group.any fun e => c == e.type || c.startsWith (e.type ++ ".")
    let s := want P (types ++ path) names s
    if s.banned.contains d.name then s else
    let group := (group.zip first).map fun (e, i, _, _) => { e with recursive := mentionsGroup i }
    -- again, now that the types it names are known to mention themselves
    -- or not (`SnapDecl.casesFn`)
    let snaps := P.snaps.map fun e => ((s.snaps ++ group).find? (·.name == e.name)).getD e
    match group.mapM (·.inductiveOf { P.types with snaps }) with
    | .error _ => refused s
    | .ok made =>
    let before := s.definitions
    let s := made.foldl (fun s (i, _, _) => s.push i) s
    let definitionsOf (e : SnapDecl) (es : List Entry) (fields : List (List (KTerm × ProofKernel.Univ))) :
        Except String (List ProofKernel.Definition) := do
      let cases ← if !e.recursive then pure [] else [0, .param e.levels.length].mapM fun (u : ProofKernel.Univ) => do
        let ty ← ProofKernel.infer P.env before (.constant (e.type ++ ".rec") (e.levels ++ [u])) s.inductives P.reserved (e.levels.length + 1)
        e.casesDef es fields u ty
      return cases ++ e.getDefs es fields
    match (group.zip made).mapM fun (e, _, es, fields) => definitionsOf e es fields with
    | .error _ => refused s
    | .ok defs =>
      let defs := defs.flatten
      { s with definitions := s.definitions ++ defs, snaps := s.snaps ++ group
               done := defs.map (·.name) ++ s.done }
end

/-- The program with a snapshot type for each struct, enum and union that has
one. An inductive declaration goes after the definitions it names, and a
definition that names a snapshot type after that type. -/
partial def Program.withSnapshots (P : Program) : Program := Id.run do
  let mut banned : List String := []
  for _ in [:P.structs.length + P.enums.length + 1] do
    let P' := { P with snaps := P.snapDecls banned }
    let out := order P'
    if out.banned.isEmpty then
      return { P' with inductives := out.inductives, definitions := out.definitions, snaps := out.snaps }
    banned := banned ++ out.banned
  return P
where
  order (P : Program) : Sequence := Id.run do
    let after (name : Option String) (s : Sequence) : Sequence :=
      P.inductives.foldl (init := s) fun s i =>
        if i.after == name && !s.done.contains i.name then ind P [] i s else s
    let mut s := after none {}
    for d in P.definitions do
      s := want P [] (constantsOf d.type ++ constantsOf d.value) s
      s := { s with definitions := s.definitions ++ [d], done := d.name :: s.done }
      s := after (some d.name) s
    s := P.snaps.foldl (fun s d => snap P [] d s) s
    -- a declaration after a definition that is not there stays so, and the
    -- kernel refuses it (`core.syntax.decls`)
    return { s with inductives := s.inductives ++ P.inductives.filter (!s.done.contains ·.name) }

def Program.checkTerm (P : Program) (term type : KTerm) : Except String Unit :=
  match P.proofContext with
  | some A => A.check term type P.levelVars.length
  | none => ProofKernel.check P.env { levelParams? := some P.levelVars.length, inductives := P.inductives, definitions := P.definitions, reserved := P.reserved, term, type }

/-- `L |- t : A`, by the kernel. -/
def check (P : Program) (L : List (String × KTy)) (t : KTm) (A : KTy) : Except String Unit := do
  let L := scopeContext P ++ L
  let (names, types) := telescope P.types L
  let term ← lower P.types L names [] t
  let type ← lowerTy P.types L names [] A
  P.checkTerm (closeLam types term) (closePi types type)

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
  let term := closeLam types t
  let mut type ← match P.proofContext with
    | some A => A.infer term P.levelVars.length
    | none => ProofKernel.infer P.env P.definitions term P.inductives P.reserved P.levelVars.length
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

/-- Check both images even for unused arguments. A proof type (Sort 0)
counts as ordinary. Lowering and inference must succeed at either mark. -/
partial def levelsOk (P : Program) (L : List (String × KTy)) (ps : List TyParam) (ts : List Ty) : Bool :=
  Id.run do
    let written := L
    let L := scopeContext P ++ L
    let (names, types) := telescope P.types L
    for (q, T) in ps.zip ts do
      if q.const then continue
      if let .param n := T then
        let some a := P.scope.find? (·.name == n) | return false
        if a.const || (a.anyLevel && !q.anyLevel) then return false
        continue
      -- A nested projection has no binder of its own. The associated
      -- type's declaration bounds its images when the bound is in scope.
      if let .assoc n a (receiver@(.assoc ..) :: args) _ _ := normTy P T then
        if let some tr := P.traits.find? (·.name == n) then
          if tr.assocs.contains a && !tr.markedAssocs.contains a &&
              implementsTy P receiver n args then continue
      -- A function pointer, and what holds one, has no snapshot type, so no
      -- term is given for it. The same goes for a model that would name one.
      -- A tuple, an array, a slice and a handle then answer for their parts. The
      -- arguments of a declared type are checked where it is written.
      -- Any image supplied must still lower and type-check.
      let snap := (shapeOfTy P fuel T).map Shape.asType
      let model := (modelOfTy P fuel T).filter fun M => snap.isSome || !M.anyUnrepresented
      if snap.isNone then
        let parts := fun (Ts : List Ty) => levelsOk P written (Ts.map fun _ => q) Ts
        let fits := match T with
          | .fnPtr .. | .externFn .. => true
          | .named n .. => P.structs.any (·.name == n) || P.enums.any (·.name == n)
          | .tuple Ts .. => parts Ts
          | .array U _ | .slice U | .static U => parts [U]
          | _ => false
        unless fits do return false
      for A in snap.toList ++ model.toList do
        let .ok a := lower P.types L names [] A | return false
        let .ok (.sort u) := inferUnder P types a | return false
        unless q.anyLevel do
          let .ok l := u.toLevel P.levelVars.length | return false
          unless l.normalize == .zero || l.normalize == .succ .zero do return false
    return true

/-- The level of what is given for the associated type `n` of `t`. Where the
interface takes a term, both images are terms of an ordinary type. That this
is the type the interface asks for is checked where the interface is applied
to them. -/
partial def assocLevelOk (P : Program) (L : List (String × KTy)) (t : TraitDecl) (n : String)
    (U : Ty) : Bool := Id.run do
  if (t.termBinder P n).isNone then
    return levelsOk P L [{ name := n, anyLevel := t.markedAssocs.contains n }] [U]
  let L := scopeContext P ++ L
  let (names, types) := telescope P.types L
  let U := normTy P U
  let snap := (shapeOfTy P fuel U).map Shape.asType
  if snap.isNone then return false
  for a in snap.toList ++ (modelOfTy P fuel U).toList do
    let .ok a := lower P.types L names [] a | return false
    let .ok A := inferUnder P types a | return false
    let .ok (.sort u) := inferUnder P types A | return false
    let .ok l := u.toLevel P.levelVars.length | return false
    unless l.normalize == .zero || l.normalize == .succ .zero do return false
  return true

/-- The types that evidence puts in for an implementation's parameters have
the levels these ask for, under `L`, the context of the use. -/
partial def evidenceLevelsOk (P : Program) (L : List (String × KTy)) : Ev → Bool
  | .bound .. => true
  | .impl n ts _ es =>
    ((P.implNamed n).all fun i => levelsOk P L i.typeParams ts) &&
      es.all (evidenceLevelsOk P L)

/-- Two terms under the telescope are equal for the kernel: `a` is given
its inferred type, and `Eq.refl a` is checked at `a = b`. -/
def sameTerm (P : Program) (types : List Entry) (a b : KTerm) : Except String Unit := do
  if a == b then return
  let A ← inferUnder P types a
  let .sort u ← inferUnder P types A | throw "the type of an index is not in a universe"
  P.checkTerm (closeLam types (kapps (kc "Eq.refl" [u]) [A, a]))
    (closePi types (kapps (kc "Eq" [u]) [A, a, b]))

/-- Two logical terms the kernel converts to each other, given `L`
(`core.check.join`). -/
def sameIn (P : Program) (L : List (String × KTy)) (a b : KTm) : Except String Unit := do
  if a == b then return
  let L := scopeContext P ++ L
  let (names, types) := telescope P.types L
  sameTerm P types (← lower P.types L names [] a) (← lower P.types L names [] b)

/-- A kernel term under the telescope `names` as a term of the logic: an
index past the binders it is under names the telescope's variable. -/
def embedUnder (names : List String) : KTerm → KTm :=
  go 0
where
  go (depth : Nat) : KTerm → KTm
    | .bound i =>
      if i < depth then .bound i
      else match names.reverse[i - depth]? with
        | some x => .var x
        | none => .bound i
    | .sort u => .sort u
    | .constant n us => .const n us
    | .app f a => .app (go depth f) (go depth a)
    | .lam d b => .lam (go depth d) (go (depth + 1) b)
    | .pi d b => .pi (go depth d) (go (depth + 1) b)
    | .letE A v b => .letE (go depth A) (go depth v) (go (depth + 1) b)
    | .nat n => .nat n.toNat!

/-- The type `A` of `a` under `L`, and the universe `A` is in
(`a : A : Sort w`). -/
def typeOfIn (P : Program) (L : List (String × KTy)) (a : KTm) : Except String (KTm × ProofKernel.Univ) := do
  let L := scopeContext P ++ L
  let (names, types) := telescope P.types L
  let A ← inferUnder P types (← lower P.types L names [] a)
  let .sort w ← inferUnder P types A | throw "the type of a logical argument is not in a universe"
  pure (embedUnder names A, w)

/-- A name not among `taken`, from `base`. -/
def freshAmong (taken : List String) (base : String) : String :=
  let rec go (n : Nat) (fuel : Nat) : String :=
    let x := s!"{base}{n}"
    match fuel with
    | 0 => x
    | f + 1 => if taken.contains x then go (n + 1) f else x
  go 0 (taken.length + 1)

/-- `w`, a value of `motive a`, cast along `h : a = b` to `motive b`, under
`L` (`logic.transport`): `Eq.rec.{u,w} A a (fun z hz => motive z) w b h`,
where `A : Sort w` is the type of `a` and `motive z : Sort u`. -/
def castIn (P : Program) (L : List (String × KTy)) (a b h : KTm) (motive : KTm → KTy) (w : KTm) :
    Except String KTm := do
  let (A, lw) ← typeOfIn P L a
  let L0 := scopeContext P ++ L
  let taken := L0.map Prod.fst
  let z := freshAmong taken "%z"
  let hz := freshAmong (z :: taken) "%hz"
  let (names, _) := telescope P.types L0
  -- the motive's body, lowered under `L`, then `z`, then `hz`: those two
  -- are the binders it goes under
  let L1 := L0 ++ [(z, .ty A), (hz, .ty (apps (c "Eq" [lw]) [A, a, .var z]))]
  let (names1, types1) := telescope P.types L1
  unless names1 == names ++ [z, hz] do throw "the motive's binders do not lower"
  let body ← lowerTy P.types L1 names1 [] (motive (.var z))
  let .sort u ← inferUnder P types1 body | throw "the motive is not a type"
  let low := lower P.types L0 names []
  let (A', a', b', h', w') := (← low A, ← low a, ← low b, ← low h, ← low w)
  let eqz := kapps (kc "Eq" [lw]) [shiftFrom 1 0 A', shiftFrom 1 0 a', .bound 0]
  let mot : KTerm := .lam A' (.lam eqz body)
  pure (embedUnder names (kapps (kc "Eq.rec" [u, lw]) [A', a', mot, w', b', h']))

/-- Two logical types are equal (`core.check.call`, `core.check.step`):
permission types of one name whose indices the kernel converts pairwise,
and other types where the kernel converts one to the other. An equality
that needs a proof is a `cast` step, not this. -/
def convertible (P : Program) (L : List (String × KTy)) (A B : KTy) : Except String Unit := do
  let L := scopeContext P ++ L
  let (names, types) := telescope P.types L
  match A, B with
  | _, _ =>
    let a ← lowerTy P.types L names [] A
    let b ← lowerTy P.types L names [] B
    P.checkTerm (closeLam types (.lam a (.bound 0)))
      (closePi types (.pi a (RuntimeModel.shift 1 b)))

def accepted : Except String Unit → Bool
  | .ok _ => true
  | .error _ => false

/-- The largest alignment that every target guarantees for a static, as the
exponent of a power of two (`static.align`): older program loaders align to a
page at most. -/
def staticAlignLog : Nat := 12

/-- A static whose place has the type `T` is aligned to no more than a target
guarantees (`static.align`). Text has the alignment of a byte. -/
def staticAligned (P : Program) (T : Ty) : Bool :=
  T == .str ||
    let log := apps (c "Layout.log") [.nat P.maxSize, layoutTerm P T]
    accepted (Kernel.check P [] (refl (c "Bool") (c "Bool.true"))
      (.ty (eq (c "Bool") (apps (c "Nat.ble") [log, .nat staticAlignLog]) (c "Bool.true"))))

/-- Whether `T`, a type argument under `L`, has an exact type
(`core.type.exact`). One that names records has none (`mach.type.records`):
the kernel refuses a value of a type outside `Type` in it. An associated type
of another has one, though no term is known for it, as none is for its
snapshot type. -/
def hasExact (P : Program) (L : List (String × KTy)) (T : Ty) : Bool :=
  accepted (check P L (exactTerm P T (unnamed := some (.app (c "ExactType.Name") (.nat 0)))) (.ty exactVarType))

/-- Two runtime types are equal up to conversion of the logical parts in
them, under `L` (`Logic.convTy`, `core.check.call`): the same shape, with
indices the same term. A logical component not written alike is compared
through the types' snapshots, which bind each dependent tuple's earlier
elements as the kernel does (`types.tuple.dependent`). Types already equal
after `normTy` are not walked.

As parts of another type, other than of a tuple type, they are equal only if
their exact types are (`core.type.exact`): the parts of two tuple types name
the same parts before them, and two types of the logic are one to the kernel,
where a snapshot need not show either. -/
partial def convTyIn (P : Program) (L : List (String × KTy)) (T U : Ty) : Bool :=
  let T := normTy P T
  let U := normTy P U
  T == U ||
    match skeleton false L T U with
    | none => false
    | some false => true
    | some true => accepted (convertible P L (snapOf T) (snapOf U))
where
  snapOf (T : Ty) : KTy :=
    match shapeOfTy P fuel T with
    | some s => .snap s
    | none => .none
  /-- `T` and `U` alike but for their logical components; `some true` when
  those differ. An index is the same term under `L`. `part`: they are parts
  of a type that is no tuple type. -/
  skeleton (part : Bool) (L : List (String × KTy)) : Ty → Ty → Option Bool
    | .ptr T, .ptr U | .static T, .static U | .slice T, .slice U => skeleton true L T U
    | .array T n, .array U m => if n == m then skeleton true L T U else none
    | .tuple Ts ps, .tuple Us qs =>
      if ps == qs && Ts.length == Us.length && (!part || partsNamed P 0 Ts ps == partsNamed P 0 Us qs)
      then elements part L.length Ts Us L 0 else none
    | .named n ts is _, .named m us js _ =>
      if n == m && ts.length == us.length && is.length == js.length &&
          (is.zip js).all (fun e => accepted (sameIn P L e.1 e.2))
      then all L (ts.zip us) else none
    | .logical A f, .logical B g =>
      if part then if accepted (convertible P L A B) && forms L f g then some false else none
      else some (A != B)
    | T, U => if T == U then some false else none
  /-- Two types of the logic, one to the kernel, have one form
  (`core.type.logical`). -/
  forms (L : List (String × KTy)) : Form KTm KTy → Form KTm KTy → Bool
    | .plain, .plain => true
    | .snap T, .snap U | .model T, .model U | .self T, .self U => skeleton true L T U == some false
    | .parts fs, .parts gs => fs.length == gs.length && (fs.zip gs).all fun e => forms L e.1 e.2
    | _, _ => false
  all (L : List (String × KTy)) : List (Ty × Ty) → Option Bool
    | [] => some false
    | (T, U) :: rest => do
      let a ← skeleton true L T U
      let b ← all L rest
      pure (a || b)
  /-- The elements of two tuples from `i` on. An element may name the
  earlier ones, which are variables of their snapshot types to it. The
  variables are numbered from `n`, so a tuple inside has others. -/
  elements (part : Bool) (n : Nat) (Ts Us : List Ty) (L : List (String × KTy)) (i : Nat) : Option Bool := do
    if i ≥ Ts.length then return false
    let name (k : Nat) := s!"({n + k})"
    let T := tupleElement Ts i name
    let a ← skeleton part L T (tupleElement Us i name)
    let b ← elements part n Ts Us (L ++ [(name i, snapOf T)]) (i + 1)
    pure (a || b)

/-! ## The logic, the declarations and their deciders -/

def isFinal (x : String) : Bool := x.startsWith (finalName "")

/-- An array's or a slice's snapshot parts: the elements' snapshot type
`E` and its level, what its proof states of its list `R`, the same as a predicate of the
list's length, and an array's length. -/
def seqParts (P : Program) : Ty → Option (ProofKernel.Univ × KTm × KTm × KTm × Option KTm)
  | .array U n =>
    let E := image P U
    let u := P.typeLevel E
    some (u, E, arrayRange u E (lenTm n), .lam (c "Nat") (eq (c "Nat") (.bound 0) (lenTm n)), some (lenTm n))
  | .str =>
    let E := intTy 8 false
    some (1, E, textRange P.usize, c (fitsName P.usize false), none)
  | .slice U =>
    let E := image P U
    let u := P.typeLevel E
    some (u, E, sliceRange P.usize u E, c (fitsName P.usize false), none)
  | _ => none

/-- The part of a value at a field or a payload (`Logic.part`): a field of
a struct value is that value's. -/
def partOf (D : TypeDecls) : KTm → RProj KTm → KTm
  | .record s vs, .field f =>
    match (((D.fieldsOf s "").toOption.getD []).zip vs.toList).find? (·.1.1 == f) with
    | some e => e.2
    | none => .unrepresented s!"no field {f}"
  -- a field of a value with a field replaced
  | .setField t g v, .field f => if g == f then v else partOf D t (.field f)
  | t, .field f => .field t f
  | _, .fixed _ _ | _, .elem _ | _, .range _ _ => .unrepresented "an element of a sequence, read by elem"
  | .variant s v ys, .payload w =>
    match (D.variantsOf s "").toOption.bind (·.2.lookup v) with
    | some fs => if v == w then .record (.record v fs) ys else .unrepresented "the payload of another variant"
    | none => .unrepresented "the payload of a variant"
  | _, .payload _ => .unrepresented "the payload of a value whose variant no case has bound"
  | _, .any => .unrepresented "the payload of a trait value"

/-- `t`, a value of the enum shape `s` at the universe `u`, with the payload
of its variant `v` replaced by `g` of it: a case on `t` whose arm for `v` rebuilds `v`
from the components of `g` of the payload its binders make, and whose
other arms rebuild their variant unchanged, as `List.modify` replaces an
element in its list (`core.check.call.part`). -/
def withPayload (D : TypeDecls) (u : ProofKernel.Univ) (s : Shape) (t : KTm) (v : String) (g : KTm → KTm) : KTm :=
  match D.variantsOf s "" with
  | .ok (_, variants) =>
    let arm := fun (w : String) (ps : Fields) =>
      let fs := ps.toList
      let n := fs.length
      let ys := (List.range n).map fun i => KTm.bound (n - 1 - i)
      let body :=
        if w == v then
          let x := g (.record (.record w ps) (.ofList ys))
          KTm.variant (s.lift n 0) w (.ofList (fs.map fun f => partOf D x (.field f.1)))
        else .variant (s.lift n 0) w (.ofList ys)
      fs.foldr (fun f b => .lam (.shapeTy f.2) b) body
    .cases s t (.lam (.shapeTy s) (.shapeTy (s.lift 1 0))) u (.ofList (variants.map fun e => arm e.1 e.2))
  | .error _ => .unrepresented "a payload of a value that is not an enum"

/-- The content of a const argument as a value (`core.check.const`): the
`usize` whose model is its number. -/
def constArg (P : Program) (n : Len) : KTm :=
  let (domain, range) := intParts P.usize false
  apps (c "PSigma.mk" [1, 0]) ([embed domain, embed range] ++ (constVarTerms P "" n).map (·.2))

/-- An index model as written: of a constant's, `PSigma.fst (PSigma.mk n _)`,
the numeral `n`. -/
def indexNumeral : KTm → KTm
  | .app (.app (.app (.const "PSigma.fst" _) _) _)
      (.app (.app (.app (.app (.const "PSigma.mk" _) _) _) n) _) => n
  | t => t

/-- `Logic.covers`: `lo` is the numeral 0 and `hi` is `n`, by their form. -/
def rangeCovers (lo hi n : KTm) : Bool :=
  indexNumeral lo == .nat 0 && indexNumeral hi == indexNumeral n

def baseLogic (P : Program) : Logic KTm KTy where
  var := .var
  hasType L t A := accepted (check P L t A) = true
  snap T :=
    match shapeOfTy P fuel T with
    | some s => .snap s
    | none => .none
  subst σ A := substLogical P σ.params (typeModelTerms P (image P) σ.types σ.params σ.evidence ++ σ.terms) A
  substTm σ t := t.subst (typeModelTerms P (image P) σ.types σ.params σ.evidence ++ σ.terms)
  annotateEv σ T := P.annotateEv σ.params σ.evidence T
  substEv σ e := (P.substEv σ.types σ.terms σ.evidence σ.params e).getD e
  mentionsFinal A := A.anyVar isFinal
  occurs x A := A.anyVar (· == x)
  occursTm x t := t.anyVar (· == x)
  -- in the scope of the body that opens it: a bound may name the function's
  -- type parameters and the types opened with it
  typeVarContext v bounds :=
    let p : TyParam := { name := v, bounds }
    -- in its own place: the scope's order numbers its level variables
    let scope := if P.scope.any (·.name == v)
      then P.scope.map fun q => if q.name == v then p else q
      else P.scope ++ [p]
    scopeContextOf { P with scope } [p]
  conv L _ A B := accepted (convertible P L A B) = true
  same L a b := accepted (sameIn P L a b) = true
  convTy L _ T U := convTyIn P L T U
  const
    | .int v w s _ => intConst v w s
    | .bool b => c (if b then "Bool.true" else "Bool.false")
    | .char n => charSnap (.nat n) (scalarProof n)
    | .unit => c "PUnit.unit" [1]
    | .str s =>
      let E := intTy 8 false
      let bytes := s.toUTF8.data.toList
      let xs := bytes.foldr (fun b r => apps (c "List.Cons" [1]) [E, intConst b.toNat 8 false, r])
        (.app (c "List.Nil" [1]) E)
      let length := embed (numeralLe bytes.length P.usizeMax)
      let valid := refl (c "Nat") (.nat 0)
      seqMk 1 E (textRange P.usize) xs
        (apps (c "And.intro") [textFits P.usize xs, textValid xs, length, valid])
  fnAddr _ := .unrepresented "a function pointer"
  part := partOf P.types
  withPart
    | _, t, .field f, g => .setField t f (g (partOf P.types t (.field f)))
    | T, t, .elem i, g =>
      match seqParts P T with
      | some (u, E, R, L, _) =>
        let l := seqList u E R t
        let f := .lam E (g (.bound 0))
        seqMk u E R (apps (c "List.modify" [u]) [E, l, i, f])
          (apps (c "List.modify_keeps" [u]) [E, L, l, i, f, seqProof u E R t])
      | none => .unrepresented "an element of a value that is not an array or a slice"
    -- a payload: a case on the value (`withPayload`)
    | T, t, .payload v, g =>
      match shapeOfTy P fuel T with
      | some s => withPayload P.types (P.shapeLevel s) s t v g
      | none => .unrepresented "a payload of a value that is not an enum"
    | .slice U, t, .fixed width proof, g =>
      let E := image P U
      let u := P.typeLevel E
      let n := lenTm width
      let r := arrayRange u E n
      let s := sliceRange P.usize u E
      let after := g (seqMk u E r (seqList u E s t) proof)
      let xs := seqList u E r after
      let bound := match width with
        | .lit m => embed (numeralLe m P.usizeMax)
        | .param a => KTm.var (fitsVar a)
      seqMk u E s xs (apps (c "Nat.le_trans") [listLen u E xs, n, .nat P.usizeMax,
        apps (c "Nat.le_of_eq'") [listLen u E xs, n, seqProof u E r after], bound])
    | _, _, .fixed .., _ => .unrepresented "an array loan requires a slice"
    | T, t, .range lo hi, g =>
      match seqParts P T with
      | some (u, E, R, L, _) =>
        let l := seqList u E R t
        -- A nested write needs the old subview. RProj erases the
        -- endpoint proof. Capping the prefix again at usizeMax is
        -- identity for every checked endpoint and recovers the bound.
        let sr := sliceRange P.usize u E
        let top := KTm.nat P.usizeMax
        let taken := apps (c "List.take" [u]) [E, hi, l]
        let sub := apps (c "List.drop" [u]) [E, lo, apps (c "List.take" [u]) [E, top, taken]]
        let old := seqMk u E sr sub (apps (c "List.range_le" [u]) [E, lo, top, taken])
        let xs := seqList u E sr (g old)
        seqMk u E R (apps (c "List.splice" [u]) [E, l, lo, hi, xs])
          (apps (c "List.splice_keeps" [u]) [E, L, l, lo, hi, xs, seqProof u E R t])
      | none => .unrepresented "a range of a value that is not an array or a slice"
    | _, _, .any, _ => .unrepresented "the payload of a trait value"
  len
    | .array _ n, _ => constArg P n
    | T@(.slice _), t | T@(.str), t =>
      match seqParts P T with
      | some (u, E, R, _, _) =>
        let (domain, range) := intParts P.usize false
        let xs := seqList u E R t
        let length := if T == .str then
            apps (c "And.left") [textFits P.usize xs, textValid xs, seqProof u E R t]
          else seqProof u E R t
        apps (c "PSigma.mk" [1, 0]) [embed domain, embed range, listLen u E xs, length]
      | none => .unrepresented "the length of text"
    | _, _ => .unrepresented "the length of text"
  count T t :=
    match seqParts P T with
    | some (u, E, R, _, _) => listLen u E (seqList u E R t)
    | none => .unrepresented "the length of text"
  lenOf := lenTm
  widthEq count n := .ty (eq (c "Nat") count (lenTm n))
  fixed U t n h :=
    let E := image P U
    let u := P.typeLevel E
    seqMk u E (arrayRange u E (lenTm n)) (seqList u E (sliceRange P.usize u E) t) h
  offsetOf := offsetTerm P
  constParam n := constArg P (.param n)
  elem T t i h :=
    match seqParts P T with
    | some (u, E, R, _, n) =>
      let l := seqList u E R t
      -- an array's bound is its type's length, which its proof equates
      -- with its list's
      let h := match n with
        | some n => apps (c "List.index_lt" [u]) [E, l, i, n, h, seqProof u E R t]
        | none => h
      apps (c "List.get" [u]) [E, l, i, h]
    | none => .unrepresented "an element of a value that is not an array or a slice"
  range T t lo hi f :=
    match seqParts P T with
    | some (u, E, R, _, n) =>
      let l := seqList u E R t
      -- a range that covers an array has the array's list, which is as
      -- long as the array's type says
      if let some n := n.filter (rangeCovers lo hi) then
        seqMk u E (sliceRange P.usize u E) l
          (apps (c "Nat.le_trans") [listLen u E l, n, .nat P.usizeMax,
            apps (c "Nat.le_of_eq'") [listLen u E l, n, seqProof u E R t], f])
      else
      let sub := apps (c "List.drop" [u]) [E, lo, apps (c "List.take" [u]) [E, hi, l]]
      -- the range is at most `hi` long, and `hi` fits `usize`
      seqMk u E (sliceRange P.usize u E) sub
        (apps (c "Nat.le_trans") [listLen u E sub, hi, .nat P.usizeMax, apps (c "List.range_le" [u]) [E, lo, hi, l], f])
    | none => .unrepresented "a range of a value that is not an array or a slice"
  covers := rangeCovers
  indexFits w t :=
    let (domain, range) := intParts w false
    let fits := apps (c "PSigma.snd" [1, 0]) [embed domain, embed range, t]
    if w == P.usize then fits
    else
      let max := 2 ^ w - 1
      apps (c "Nat.le_trans") [apps (c "PSigma.fst" [1, 0]) [embed domain, embed range, t], .nat max, .nat P.usizeMax,
        fits, embed (numeralLe max P.usizeMax)]
  struct T fs :=
    match (shapeOfTy P fuel T).bind fun s => ((P.types.fieldsOf s "").toOption.map (s, ·)) with
    | some (s, fields) =>
      .record s (.ofList (fields.map fun e =>
        (fs.lookup e.1).getD (.unrepresented s!"the missing field {e.1}")))
    | none => .unrepresented "a struct value"
  variant T v ys :=
    match T, shapeOfTy P fuel T with
    | .bool, _ => c (if v == "true" then "Bool.true" else "Bool.false")
    | _, some s@(.named ..) => .variant s v (.ofList ys)
    | _, _ => .unrepresented "an enum value"
  tuple T ts :=
    -- `()` is the unit value, as the constant `()` is
    if ts.isEmpty then c "PUnit.unit" [1] else
    match shapeOfTy P fuel T with
    | some (.record n shape) =>
      if shape.toList.length == ts.length then
        .record (.record n shape) (.ofList ts)
      else .unrepresented "a tuple value of another length"
    -- the unit type is a scalar, and `()` its value
    | some (.scalar _) => if ts.isEmpty then c "PUnit.unit" [1] else .unrepresented "a tuple value"
    | _ => .unrepresented "a tuple value"
  array U ts :=
    let E := image P U
    let u := P.typeLevel E
    let n := .nat ts.length
    -- the kernel computes the length of the list it is given
    seqMk u E (arrayRange u E n) (ts.foldr (fun x r => apps (c "List.Cons" [u]) [E, x, r]) (.app (c "List.Nil" [u]) E))
      (refl (c "Nat") n)
  repeated U t n :=
    let E := image P U
    let u := P.typeLevel E
    let n := lenTm n
    seqMk u E (arrayRange u E n) (apps (c "List.replicate" [u]) [E, n, t])
      (apps (c "List.length_replicate" [u]) [E, n, t])
  -- an enum's or union's variant: `cases` of `t` into `Bool`, `true` at
  -- `V` and `false` elsewhere, is `true`
  isVariant T t v :=
    match T, (shapeOfTy P fuel T).bind fun s => (P.types.variantsOf s "").toOption.map (s, ·.2) with
    | .bool, _ => .ty (.isBool t (v == "true"))
    | _, some (s, vs) =>
      let arms := vs.map fun (w, fs) =>
        (fs.toList.map (·.2)).foldr (fun s body => .lam (.shapeTy s) body)
          (c (if w == v then "Bool.true" else "Bool.false"))
      .ty (apps (.const "Eq" [1])
        [c "Bool", .cases s t (.lam (.shapeTy s) (c "Bool")) 1 (.ofList arms), c "Bool.true"])
    | _, _ => .none
  variantEq T t v ys :=
    match T, shapeOfTy P fuel T with
    | .bool, _ => .ty (.isBool t (v == "true"))
    | _, some s@(.named ..) =>
      .ty (apps (.const "Eq" [P.shapeLevel s]) [.shapeTy s, t, .variant s v (.ofList ys)])
    | _, _ => .none
  falseProp := .ty (c "False")
  primValue := primValue
  defined := .defined
  nextIndex i := some (.app (c "Nat.succ") i)
  indexModel w t := apps (c "PSigma.fst" [1, 0]) [embed (intParts w false).1, embed (intParts w false).2, t]
  eqAt L a b := (typeOfIn P L a).toOption.map fun (A, w) => .ty (apps (c "Eq" [w]) [A, a, b])
  cast L a b h motive w := (castIn P L a b h motive w).toOption
  inBounds i n := .ty (natLt i n)
  rangeIn lo hi n := .ty (andProp (natLe lo hi) (natLe hi n))
  ne i j := .ty (notProp (eq (c "Nat") i j))
  outside i lo hi := .ty (apps (c "Or") [natLt i lo, natLe hi i])
  rangesApart lo1 hi1 lo2 hi2 := .ty (apps (c "Or") [natLe hi1 lo2, natLe hi2 lo1])

/-- A value of the type may be copied (`core.check.copy`): a primitive, a
pointer or a function pointer; a tuple or array of Copy types; a type
parameter bounded `Copy` (`core.check.generic`); or a struct or enum
declared `Copy` whose fields or payloads, at its arguments, are Copy
(`types.class.copy`); a proof or logical value, which holds nothing. A
permission is not. The budget bounds recursive declaration and projection expansion. -/
def isCopyF (P : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => structuralClass (fun u =>
    match normTy P u with
    | .bool | .int _ _ _ | .char | .float _ | .ptr _ | .static _ | .fnPtr .. | .externFn .. => true
    | .tuple ts .. => ts.all (isCopyF P n)
    | .array e _ => isCopyF P n e
    | .any bs _ body => isCopyF (P.inAny bs) n body
    | .logical .. => true
    | .param x => (P.scope.find? (·.name == x)).any (·.copy)
    -- an abstract associated type, by its declaration (`gen.assoc.copy`)
    | .assoc I N _ _ _ => (P.traits.find? (·.name == I)).any (·.copyAssocs.contains N)
    | .named nm args _ es =>
      match P.structs.find? (·.name == nm), P.enums.find? (·.name == nm) with
      | some d, _ =>
        d.copy && d.parts.all fun u => isCopyF P n (P.partTyAt d.typeParams args es u)
      | none, some d =>
        d.copy && d.variants.all fun v => v.2.all fun u => isCopyF P n (P.partTyAt d.typeParams args es u)
      | none, none => false
    | _ => false) t

/-- Literal is independent of Copy. Check every instantiated part,
including a payload of a variant which the block never constructs. -/
def isLiteralF (P : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => structuralClass (fun u =>
    match normTy P u with
    | .bool | .int .. | .char | .float _ | .static _ | .str => true
    | .tuple ts .. => ts.all (isLiteralF P n)
    | .array e _ | .slice e => isLiteralF P n e
    | .logical .. => true
    | .param x => (P.scope.find? (·.name == x)).any (·.literal)
    | .named nm args _ es =>
      match P.structs.find? (·.name == nm), P.enums.find? (·.name == nm) with
      | some d, _ =>
        d.literal && !d.linear && d.drop.isNone && d.cell.isNone && d.root.isNone &&
          d.parts.all fun u => isLiteralF P n (P.partTyAt d.typeParams args es u)
      | none, some d =>
        d.literal && !d.linear && d.drop.isNone &&
          d.variants.all fun v => v.2.all fun u => isLiteralF P n (P.partTyAt d.typeParams args es u)
      | none, none => false
    | _ => false) t

def isLiteral (P : Program) (t : Ty) := isLiteralF P 64 t

def isCopy (P : Program) (t : Ty) : Bool := isCopyF P 64 t

def isPlain (P : Program) (t : Ty) : Bool := isPlainF P 64 t

/-- `core.ctx.drop`: a `drop` exists for the type: a type parameter of the
function being checked that is not marked `?Discard`, or a type that may
be discarded and is not plain (one that implements `Drop` or holds one). -/
def isDroppable (P : Program) : Ty → Bool
  | .param n => (P.scope.find? (·.name == n)).any (!·.maybeLinear)
  | t => isDiscardF P 64 t && !isPlain P t

/-- A struct type declared `!Discard`. -/
def isLinearStruct (P : Program) : Ty → Bool
  | .named nm _ _ _ => (P.structs.find? (·.name == nm)).any (·.linear)
  | _ => false

/-- The type of an object that foreign code makes (`foreign.object.foreign`). -/
def isForeignObject (P : Program) : Ty → Bool
  | .named nm _ _ _ => (P.structs.find? (·.name == nm)).any (·.foreign)
  | _ => false

/-- A foreign object, or a type parameter in scope that may stand for one. -/
def maybeForeign (P : Program) : Ty → Bool
  | .param n => (P.scope.find? (·.name == n)).any (·.maybeForeign)
  | T => isForeignObject P T

/-- `Decls.unsized`. -/
def isUnsized (P : Program) (T : Ty) : Bool :=
  let T := normTy P T
  T.unsized || maybeForeign P T ||
    match T with
    | .named .. => ((fieldsOf P T).bind List.getLast?).any (·.2.unsized)
    | _ => false

mutual
/-- A value of `T` may end by a `drop` that gives nothing: `T` meets the bound
`Drop<Gives = ()>` (`values.drop.param`). -/
partial def endsByDrop (P : Program) (T : Ty) : Bool :=
  let bounded (T : Ty) : Bool := P.dropTrait.any fun d => implementsTy P T d.name &&
    isPartless P 64 (.assoc d.name "Gives" [T] [] [])
  match normTy P T with
  | T@(.param _) | T@(.assoc ..) => isDiscardF P 64 T || bounded T
  | .tuple ts .. => ts.all (endsByDrop P)
  | .array e _ => endsByDrop P e
  | T@(.named nm args _ es) =>
    let own (params : List TyParam) (f : String) : Bool :=
      dropApplies P params args f && (P.fns.lookup f).any fun sig =>
        match sig.ret with
        | .owned R => isPartless P 64 (P.partTyAt sig.typeParams args (dropEvidence params args es sig) R)
        | .places _ => false
    isDiscardF P 64 T || match P.structs.find? (·.name == nm), P.enums.find? (·.name == nm) with
      | some d, _ => d.drop.any (own d.typeParams)
      | none, some d => d.drop.any (own d.typeParams)
      | none, none => false
  | T => isDiscardF P 64 T

/-- The `drop` `f` of a type with the parameters `params` holds of it at
`args`: each type that only the `drop` bounds may end by one
(`values.drop.param`). -/
partial def dropApplies (P : Program) (params : List TyParam) (args : List Ty) (f : String) : Bool :=
  (P.fns.lookup f).any fun sig =>
    (sig.typeParams.zip args).all fun (q, T) =>
      let declared := ((params.find? (·.name == q.name)).map (·.bounds.length)).getD 0
      q.bounds.length == declared || endsByDrop P T
end

/-- A struct or enum type with a `drop` of its own that holds of it, which
takes the whole value. A type that its `drop` does not hold of is linear, and
is taken apart as one (`values.drop.discard`). -/
def hasDropImpl (P : Program) : Ty → Bool
  | .named nm args _ _ =>
    let own (params : List TyParam) (derived : Bool) (drop : Option String) : Bool :=
      !derived && drop.any (dropApplies P params args)
    (P.structs.find? (·.name == nm)).any (fun d => own d.typeParams d.derivedDrop d.drop) ||
      (P.enums.find? (·.name == nm)).any fun d => own d.typeParams d.derivedDrop d.drop
  | _ => false

/-- `Decls.partsDiscard`. -/
def partsDiscard (P : Program) (t : Ty) : Bool :=
  match normTy P t with
  | .named nm args _ es =>
    let one (params : List TyParam) (T : Ty) : Bool :=
      isDiscardF P 64 (P.partTyAt params args es T)
    match P.structs.find? (·.name == nm), P.enums.find? (·.name == nm) with
    | some d, _ => d.parts.all (one d.typeParams)
    | none, some d => d.variants.all fun v => v.2.all (one d.typeParams)
    | none, none => false
  | t => isDiscardF P 64 t

/-- Every signature of the program: its functions, the trusted erased
functions, and the erased functions with bodies. -/
def Program.sigs (P : Program) : List (String × FnSig KTm KTy) :=
  P.fns ++ P.erasedFns.map fun e => (e.1, e.2.1)

/-- A Phantom type (`isPhantomF`). -/
def isPhantom (P : Program) (t : Ty) : Bool := isPhantomF P 64 t

/-- `Decls.merged`. -/
def mergedOf (P : Program) (A B : Ty) : Option Ty :=
  (P.structs.find? (·.merged)).map fun d => .named d.name [A, B] [] []

/-- `Decls.sides`. -/
def sidesOf (P : Program) (T : Ty) : Option (Ty × Ty) :=
  match normTy P T with
  | .named nm [A, B] _ _ =>
    if (P.structs.find? (·.name == nm)).any (·.merged) then some (A, B) else none
  | _ => none

/-- `Decls.lentOnly`, of a normalized type. A pointer to a function holds no
value of the types in its signature. -/
partial def lentOnlyN (P : Program) : Ty → Bool
  | .ptr T | .slice T | .array T _ | .any _ _ T => lentOnlyN P T
  | .tuple Ts .. => Ts.any (lentOnlyN P)
  | .named nm Ts _ _ =>
    (P.structs.find? (·.name == nm)).any (·.merged) || Ts.any (lentOnlyN P)
  | .assoc I N _ _ _ => (P.traits.find? (·.name == I)).any (·.lentAssocs.contains N)
  | _ => false

def isLentOnly (P : Program) (T : Ty) : Bool :=
  -- without either there is no such type
  (P.structs.any (·.merged) || P.traits.any (!·.lentAssocs.isEmpty)) && lentOnlyN P (normTy P T)

/-- How many nodes an associated type in the table may have, how many of
them a declaration may reach, and how many are looked up one from the other.
A declaration that names itself with arguments that grow would go on without
end, and counts as one that reaches `OneThread`. -/
def reachLimit : Nat := 64

partial def tyNodes : Ty → Nat
  | .ptr t | .slice t | .array t _ => 1 + tyNodes t
  | .tuple ts .. | .named _ ts _ _ | .assoc _ _ ts _ _ => 1 + (ts.map tyNodes).sum
  | .fnPtr _ ts r | .externFn _ ts r => 1 + tyNodes r + (ts.map tyNodes).sum
  | .any _ _ body => 1 + tyNodes body
  | _ => 1

def Reached.and (a b : Reached) : Reached :=
  { oneThread := a.oneThread || b.oneThread, parts := a.parts ++ b.parts.filter (!a.parts.contains ·) }

def Program.typeParamsOf (P : Program) (nm : String) : List TyParam :=
  match P.structs.find? (·.name == nm), P.enums.find? (·.name == nm) with
  | some d, _ => d.typeParams
  | none, some d => d.typeParams
  | none, none => []

/-- What a type written in a declaration with the type parameters `own`
reaches, by what `table` says of the others: parts, components, elements and
the target of a pointer. The binders of the trait value types around it are
in scope. A function and a logical value hold nothing. -/
partial def reach (P : Program) (table : List (String × Reached)) (own : List String) (t : Ty) : Reached :=
  let hidden := P.scope.filter fun q => !own.contains q.name
  match t with
  | .param x =>
    if own.contains x then { parts := [t] } else { oneThread := hidden.any fun q => q.name == x && q.maybeLocal }
  | .assoc I N _ _ _ =>
    if hidden.any fun q => t.mentions q.name (fun _ => false) (fun _ => false) then
      { oneThread := (P.traits.find? (·.name == I)).any (·.maybeLocalAssocs.contains N) }
    else if tyNodes t > reachLimit then { oneThread := true }
    else { parts := [t] }
  | .ptr u | .slice u | .array u _ => reach P table own u
  | .tuple ts .. => ts.foldl (fun r u => r.and (reach P table own u)) {}
  | .any bs _ body => reach (P.inAny bs) table own body
  | .named nm args _ es =>
    let r := (table.lookup nm).getD {}
    r.parts.foldl (init := { oneThread := r.oneThread }) fun r u =>
      r.and (reach P table own (P.partTyAt (P.typeParamsOf nm) args es u))
  | _ => {}

/-- The program with what each struct, enum and union reaches: the least
answer. Each round but the last adds something, and each declaration has
finitely much to add. A permission is over its type arguments
(`types.owner`), so it reaches them too. -/
partial def Program.withReached (P : Program) : Program :=
  { P with sendTable := some (go (decls.map fun (n, _) => (n, {}))) }
where
  decls : List (String × List TyParam × List Ty) :=
    let over (phantom : Bool) (ps : List TyParam) : List Ty :=
      if phantom then (ps.filter (!·.const)).map (.param ·.name) else []
    P.structs.map (fun d => (d.name, d.typeParams, d.parts ++ over d.phantom d.typeParams)) ++
    P.enums.map fun d => (d.name, d.typeParams, d.variants.flatMap (·.2) ++ over d.phantom d.typeParams)
  go (table : List (String × Reached)) : List (String × Reached) :=
    let next := decls.map fun (n, ps, parts) =>
      let r := parts.foldl (init := (table.lookup n).getD {}) fun r t =>
        r.and (reach { P with scope := [] } table (ps.map (·.name)) t)
      let one := r.oneThread || P.oneThread == some n || r.parts.length > reachLimit
      (n, if one then { oneThread := true } else r)
    if next == table then table else go next

/-- Whether a value of the type has a cell in it (`cell.holds`), not behind a
pointer. -/
partial def holdsCell (P : Program) (T : Ty) : Bool :=
  match T with
  | .tuple ts .. => ts.any (holdsCell P)
  | .array u _ => holdsCell P u
  | .named n ts _ es =>
    let variants : Option (List (String × List Ty)) := do
      let d ← P.enums.find? (·.name == n)
      d.variantsAt P (image P) (modelImage P) (modelFn P) ts es
    (cellOf P T).isSome || ((fieldsOf P T).getD []).any (holdsCell P ·.2) ||
      (variants.getD []).any (·.2.any (holdsCell P))
  | _ => false

/-- A value of the type may go to another thread (`types.class.send`): it
does not reach `OneThread`. A type parameter and an abstract associated type
have `Send` unless they are marked. `seen` has the associated types that are
being looked up: one that leads to itself this way adds nothing. -/
partial def isSendIn (P : Program) (table : List (String × Reached)) (seen : List Ty) (t : Ty) : Bool :=
  match normTy P t with
  | .param x => (P.scope.find? (·.name == x)).any (!·.maybeLocal)
  | .assoc I N _ _ _ =>
    (P.traits.find? (·.name == I)).any fun tr => tr.assocs.contains N && !tr.maybeLocalAssocs.contains N
  | .ptr u | .slice u | .array u _ => isSendIn P table seen u
  | .tuple ts .. => ts.all (isSendIn P table seen)
  | .any bs _ body => isSendIn (P.inAny bs) table seen body
  | .named nm args _ es => (table.lookup nm).any fun r =>
    !r.oneThread && r.parts.all fun u =>
      let at' := P.partTyAt (P.typeParamsOf nm) args es u
      match u with
      | .param _ => isSendIn P table seen at'
      | _ => seen.contains at' ||
        (tyNodes at' ≤ reachLimit && seen.length < reachLimit && isSendIn P table (at' :: seen) at')
  | _ => true

def isSend (P : Program) (t : Ty) : Bool :=
  match P.sendTable with
  | some table => isSendIn P table [] t
  | none => isSendIn P (P.withReached.sendTable.getD []) [] t

/-- The type has the classes the parameter `q` asks for
(`core.check.instance`). -/
def hasClasses (P : Program) (q : TyParam) (t : Ty) : Bool :=
  q.const || ((!q.copy || isCopy P t) && (!q.literal || isLiteral P t) && (q.maybeLinear || isDiscardF P 64 t) && (q.maybeLocal || isSend P t))

/-- The types an evidence gives to the parameters of the implementations it
names have the classes those ask for (`core.check.evidence`). -/
partial def evidenceClasses (P : Program) : Ev → Bool
  | .impl m types _ reqs =>
    ((P.implNamed m).all fun i => (i.typeParams.zip types).all fun (q, t) => hasClasses P q t) &&
      reqs.all (evidenceClasses P)
  | .bound .. => true

/-- The entries of `xs` that stand for a name in `closed`. -/
def markedOf {α} (closed names : List String) (xs : List α) : List α :=
  (names.zip xs).filterMap fun (n, x) => if closed.contains n then some x else none

/-- `Decls.markedEvidence`. -/
partial def markedEvidence (P : Program) : Ev → List Ty × List KTm
  | .impl m types indices reqs =>
    let here : List Ty × List KTm := match P.implNamed m with
      | some i => (markedOf i.closed (i.typeParams.map TyParam.name) types,
          markedOf i.closed (i.indices.map Prod.fst) indices)
      | none => ([], [])
    reqs.foldl (fun found r =>
      let more := markedEvidence P r
      (found.1 ++ more.1, found.2 ++ more.2)) here
  | .bound .. => ([], [])

/-- `Decls.markedArgs`. -/
def markedArgs (P : Program) (T : Ty) : List Ty × List KTm :=
  match normTy P T with
  | .named nm args indices evidence =>
    let own : List Ty × List KTm :=
      match P.structs.find? (·.name == nm), P.enums.find? (·.name == nm) with
      | some d, _ => (markedOf d.closed (d.typeParams.map TyParam.name) args,
          markedOf d.closed (d.indices.map Prod.fst) indices)
      | none, some d => (markedOf d.closed (d.typeParams.map TyParam.name) args, [])
      | none, none => ([], [])
    -- its bounds are met by implementations too, which its methods and its
    -- destructor run
    evidence.foldl (fun found e =>
      let more := markedEvidence P e
      (found.1 ++ more.1, found.2 ++ more.2)) own
  | _ => ([], [])

/-- `checkEvidence`, with the classes of the types in the evidence. -/
def provesBound (P : Program) (e : Ev) (T : Ty) (b : Bound) : Bool :=
  checkEvidence P e T b && evidenceClasses P e

/-- The module path `m` is `p` or a descendant of it: `p` followed by
`::` and more segments (`mod.vis.default`). -/
def withinModule (p : String) : Option String → Bool
  | some m => !p.isEmpty && (m == p || m.startsWith (p ++ "::"))
  | none => false

/-- `Decls.sealedFrom`: the struct type is sealed and `m` is outside the
module that declares it (`perm.struct`). -/
def isSealedFrom (P : Program) (t : Ty) (m : Option String) : Bool :=
  match normTy P t with
  | .named nm _ _ _ =>
    (P.structs.find? (·.name == nm)).any fun d =>
      match d.sealed with
      | some p => !withinModule p m
      | none => false
  | _ => false

/-- Whether a struct can be aligned to `n` (`layout.repr.align`). -/
def isAlignment (n : Nat) : Bool := n == 2 ^ Nat.log2 n && n ≤ 2 ^ 28

/-- The number that a struct type is declared aligned to, where it is known. -/
def Program.alignNumber (P : Program) (T : Ty) : Option Nat := do
  let .named n args _ es := T | none
  let d ← P.structs.find? (·.name == n)
  let .const (.lit a) := P.partTyAt d.typeParams args es (.const (← d.align))
    | none
  return a

/-- The alignment in bytes that a struct type is declared with: that number
if it is an alignment. No value has the type if it is not
(`Erase.rty`). -/
def Program.declaredAlign (P : Program) (T : Ty) : Option Nat :=
  (P.alignNumber T).filter isAlignment

/-- The variants of an enum type with their payloads. -/
def variantsOf (P : Program) : Ty → Option (List (String × List Ty))
  | .never => some []
  | .named n ts _ es => do
    let d ← P.enums.find? (·.name == n)
    d.variantsAt P (image P) (modelImage P) (modelFn P) ts es
  | _ => none

/-! Byte offsets must be the same in the source interpreter and in
the check for a common range of a union. -/
namespace Storage

def alignUp (n a : Nat) : Nat := (n + a - 1) / a * a

mutual

/-- How a struct of fields of these types is laid out. -/
partial def tupleOf (P : Program) (Ts : List Ty) : Except String SpareValues.Layout :=
  return SpareValues.product (← Ts.mapM (layoutOf P))

/-- How an enum of these variants without a declared tag is laid out (`layout.enum`). -/
partial def enumOf (P : Program) (vs : List (String × List Ty)) : Except String SpareValues.Enum :=
  return SpareValues.enum P.scalarAlign.int (← vs.mapM fun v => v.2.mapM (layoutOf P))

/-- How a value of a sized type is laid out. -/
partial def layoutOf (P : Program) : Ty → Except String SpareValues.Layout
  | .int w _ size => pure (.scalar (w / 8) (if size then w / 8 else P.scalarAlign.int w))
  | .bool => pure SpareValues.bool
  | .char => pure SpareValues.char
  | .float w => pure (.scalar (w / 8) (P.scalarAlign.float w))
  | .static (.slice _) | .static .str => pure (SpareValues.slice (P.usize / 8))
  | .ptr _ | .static _ | .fnPtr .. | .externFn .. => pure (SpareValues.pointer (P.usize / 8))
  | .array T (Len.lit n) => return SpareValues.array (← layoutOf P T) n
  | .tuple Ts .. => tupleOf P Ts
  | .never => pure SpareValues.never
  | .logical .. => pure {}
  | T@(.named n args _ _) => do
    if let some vs := variantsOf P T then
      let declared := (P.enums.find? (·.name == n)).bind (·.tag)
      let union := P.enums.any fun d => d.name == n && d.union
      if !union && declared.isNone then return (← enumOf P vs).layout
      let payloads := SpareValues.over (← vs.mapM fun v => tupleOf P v.2)
      -- an enum with a declared tag names the type of its tag (`layout.repr.tag`)
      match declared with
      | some tag => if union then pure payloads else return SpareValues.product [← layoutOf P tag, payloads]
      | none => pure payloads
    else match storedOf P T with
    | some fs =>
      let d? := P.structs.find? (·.name == n)
      let parts ← fs.mapM fun (f, t) => do
        let l ← layoutOf P t
        match d?.bind (conditionedField P · args f t) with
        | none => pure l
        | some none => throw s!"a bound in {n} is not known"
        | some (some (_, spare)) => pure { l with spare }
      let l := SpareValues.product parts
      let l := if (cellOf P T).isSome then l.bare else l
      pure (l.aligned ((P.declaredAlign T).getD 1))
    | none => throw (s!"no layout for {n}")
  | _ => throw ("no byte layout for an unsized, abstract or parameter type")

end

/-- The byte size and alignment of a struct of fields of these types. -/
def bytesTuple (P : Program) (Ts : List Ty) : Except String (Nat × Nat) :=
  return (fun l => (l.size, l.align)) (← tupleOf P Ts)

/-- The byte size and alignment of a value of a sized type. -/
def bytesOf (P : Program) (T : Ty) : Except String (Nat × Nat) :=
  return (fun l => (l.size, l.align)) (← layoutOf P T)

end Storage

namespace Common

/-- Half-open ranges of ordinary data, plus starting offsets at
    which only an entire pointer-sized word can be read. -/
structure Ranges where
  data : List (Nat × Nat) := []
  words : List Nat := []
  -- A sparse repetition contributes a test at its own offset. The
  -- test receives the read width, whether it can read a pointer, and
  -- the offset relative to this field.
  tests : List (Nat × (Nat → Bool → KTm → Option KTm)) := []
  deriving Inhabited

def Ranges.full (n : Nat) : Ranges := {data := if n == 0 then [] else [(0, n)]}

def Ranges.add (a b : Ranges) (off : Nat) : Ranges := Id.run do
  let mut result := a.data
  for (l, r) in b.data do
    let start := off + l
    if let some (_, end_) := result.getLast? then
      if end_ == start then
        result := result.modify (result.length - 1) (fun (x, _) => (x, off + r))
        continue
    result := result ++ [(start, off + r)]
  return ⟨result, a.words ++ b.words.map (off + ·),
    a.tests ++ b.tests.map (fun (o, test) => (off + o, test))⟩

def Ranges.covers (a : Ranges) (o n : Nat) :=
  a.words.contains o || a.data.any (fun (l, r) => l ≤ o && o + n ≤ r)

def Ranges.readable (s : Ranges) (n : Nat) (word : Bool) (o : KTm) : Option KTm := do
  let mut choices := s.data.filterMap fun (l, r) =>
    if l + n > r then none else
    if l + n == r then some (eq (c "Nat") o (.nat l))
    else if l == 0 then some (natLe o (.nat (r - n)))
    else some (andProp (natLe (.nat l) o) (natLe o (.nat (r - n))))
  if word then
    choices := choices ++ s.words.map (fun start => eq (c "Nat") o (.nat start))
  for (off, test) in s.tests do
    let relative := if off == 0 then o else apps (c "Nat.sub") [o, .nat off]
    if let some p := test n word relative then
      choices := choices ++ [if off == 0 then p else andProp (natLe (.nat off) o) p]
  let q :: qs := choices | none
  return qs.foldl (fun a b => apps (c "Or") [a, b]) q

/-- A sparse cell has a gap. A read either stays in one cell or
    crosses one seam between its suffix and the next cell's prefix.
    Keep the outside ends so adjacent fields can join them. -/
def Ranges.repeatSparse (s : Ranges) (stride bytes : Nat) : Ranges := Id.run do
  let front := match s.data.head? with
    | some (0, stop) => stop
    | _ => 0
  let back := match s.data.getLast? with
    | some (start, stop) => if stop == stride then stride - start else 0
    | _ => 0
  let edges := (if front == 0 then [] else [(0, front)]) ++
    (if back == 0 then [] else [(bytes - back, bytes)])
  let test (n : Nat) (word : Bool) (o : KTm) : Option KTm := do
    guard (n ≤ bytes)
    let localOff := apps (c "Nat.mod") [o, .nat stride]
    let within := s.readable n word localOff
    let seam := if front != 0 && back != 0 && n ≤ front + back then
        some (andProp (natLe (.nat (stride - back)) localOff) (natLe localOff (.nat (stride + front - n))))
      else none
    let choice ← match within, seam with
      | some p, some q => some (apps (c "Or") [p, q])
      | some p, none | none, some p => some p
      | none, none => none
    return andProp (natLe o (.nat (bytes - n))) choice
  return { data := edges, tests := [(0, test)] }

def Ranges.meet (a b : Ranges) (word : Nat) : Ranges :=
  let data := a.data.flatMap fun (l, r) => b.data.filterMap fun (i, j) =>
    if max l i < min r j then some (max l i, min r j) else none
  let words := (a.words ++ b.words).eraseDups.filter fun o => a.covers o word && b.covers o word
  let both (n : Nat) (ptr : Bool) (o : KTm) : Option KTm := do
    return andProp (← a.readable n ptr o) (← b.readable n ptr o)
  ⟨data, words, if a.tests.isEmpty && b.tests.isEmpty then [] else [(0, both)]⟩

def sizeAlign (P : Program) (t : Ty) : Option (Nat × Nat) := do
  let (n, a) ← (Storage.bytesOf P t).toOption
  guard (n ≤ P.maxSize)
  return (n, a)

/-- Follow only visible, fixed-layout fields. A nested tagged enum
    contributes its discriminant alone, a union the intersection. -/
partial def ranges (P : Program) (m : Option String) (t : Ty) : Option Ranges := do
  let t := normTy P t
  let (bytes, _) ← sizeAlign P t
  if bytes == 0 then return {}
  let fields (ts : List Ty) : Option Ranges := do
    let mut result := ({} : Ranges)
    let mut start := 0
    for ty in ts do
      let (n, a) ← sizeAlign P ty
      start := Storage.alignUp start a
      result := result.add (← ranges P m ty) start
      start := start + n
    return result
  match t with
  | .int .. | .float .. | .bool | .char => return .full bytes
  | .ptr .. | .named "foundation::option::Option" [.ptr _] .. => return { words := [0] }
  | .array ty (.lit n) =>
    let (stride, _) ← sizeAlign P ty
    let child ← ranges P m ty
    if child.data == [(0, stride)] then return .full bytes
    if n == 1 then return child
    if !child.tests.isEmpty || n * (child.data.length + child.words.length) > 1024 then
      return child.repeatSparse stride bytes
    if child.data.isEmpty && child.words.isEmpty then return {}
    return (List.range n).foldl (fun acc i => acc.add child (i * stride)) {}
  | .named name .. =>
    if let some d := P.structs.find? (·.name == name) then
      if !d.fixedLayout || isSealedFrom P t m then return {}
      return ← fields ((← fieldsOf P t).map (·.2))
    let d ← P.enums.find? (·.name == name)
    if let some tag := d.tag then return .full (← sizeAlign P tag).1
    if !d.union || !d.fixedLayout then return {}
    let (_, first) :: rest ← variantsOf P t | none
    let mut result ← fields first
    for (_, ts) in rest do result := result.meet (← fields ts) (P.usize / 8)
    return result
  | _ => return {}

def atRange (P : Program) (m : Option String) (u b : Ty) (o : KTm) : Option KTm := do
  let .named name .. := u | none
  guard (P.enums.any fun d => d.name == name && d.union && d.fixedLayout)
  let (n, _) ← sizeAlign P b
  if n == 0 then return c "True"
  let s ← ranges P m u
  s.readable n (b matches .int _ false true) o

end Common

namespace Protection

abbrev Field := String × Ty

/-- No implicit decomposition of a nominal or abstract type. A logical
argument is erased data in the Core grammar. A runtime permission,
including one with only logical fields, has its own nominal type. -/
inductive Treatment where
  | data
  | pure
  | intact
  | refuse
  deriving DecidableEq

def treatment : Ty → Treatment
  | .int .. | .bool | .char | .float .. => .data
  | .logical (.ty _) _ | .tuple [] _ => .pure
  | .ptr .. | .static .. | .named .. | .param .. | .tuple .. | .array .. | .assoc .. => .intact
  | .never | .const .. | .any .. | .slice .. | .str | .fnPtr .. | .externFn ..
  | .logical .. => .refuse

/-- The compiler's output indexes the original values. An empty
occurrence list is different from failure to classify. -/
def select (i : Nat) : List Field → Option (List (Nat × Ty))
  | [] => some []
  | (_, t) :: fs => do
    let rest ← select (i+1) fs
    match treatment t with
    | .refuse => none
    | .data | .pure => return rest
    | .intact => return (i,t) :: rest

/-- No caller supplied bit can open a nominal barrier. The fixed-layout
record rule also excludes sealed declarations outside their own scope.
An unknown representation is only eligible as an intact slot. A cell is never
taken apart: its content is no field, and may change behind a `&`
(`cell.bytes`). As a part of another record it stays whole. -/
def opens (d : StructDecl) : Bool :=
  d.cell.isNone && d.fixedLayout && !d.cAbi && d.plain && !d.linear && d.drop.isNone && !d.phantom

/-- Independently check the ordinary Core classification before a
field can be omitted. Opaque and unknown types never need this test. -/
def checkedLeaf (P : Program) (t : Ty) : Bool :=
  match treatment t with
  | .data | .pure => isCopy P t && isPlain P t
  | _ => true

def record (P : Program) (m : Option String) (t : Ty) : Option (List (Nat × Ty)) := do
  let .named name .. := t | none
  let d ← P.structs.find? (·.name == name)
  if opens d && !isSealedFrom P t m then
    let fs ← fieldsOf P t
    if fs.all (fun f => checkedLeaf P f.2) then select 0 fs else none
  else none

/-- Layout of a pointer does not depend on what it points to. An enum
payload counts as a struct in its own right. -/
def components (P : Program) (t : Ty) : Option (List Ty) := do
  match t with
  | .array elem _ => return [elem]
  | .tuple elements _ => return elements
  | .named name .. =>
    if let some variants := variantsOf P t then
      let d ← P.enums.find? (·.name == name)
      return d.tag.toList ++ variants.map (fun v => .tuple v.2 [])
    return (← storedOf P t).map Prod.snd
  | .int .. | .bool | .char | .float .. | .ptr .. | .static _ | .logical (.ty _) _ => return []
  | .never | .const .. | .any .. | .slice .. | .str | .fnPtr .. | .externFn ..
  | .logical .. | .param .. | .assoc .. => none

/-- A finite derivation bounds the depth. Refuse symbolic or incomplete
layouts here, and do not use a fallback size. -/
def fitsAt (P : Program) : Nat → Ty → Bool
  | 0, _ => false
  | fuel+1, t =>
    match Storage.bytesOf P t, components P t with
    | .ok (n,_), some children => decide (n ≤ P.maxSize) && children.all (fitsAt P fuel)
    | _, _ => false

/-- A fixed leaf travels at its exact type. A pointer retains its
pointee type, full location and protected occurrence. An array keeps
each literal count and its position even at zero length. Neither is
eligible to disappear into a gap (`projectFields`). -/
def fixedLeaf : Ty → Bool
  | .array elem (.lit _) => fixedLeaf elem
  | .ptr .. => true
  | t => treatment t == .data

def transparentField (P : Program) (m : Option String) (T : Ty) :
    Option (StructDecl × String × Ty) := do
  let .named name .. := T | none
  let d ← P.structs.find? (·.name == name)
  let i ← d.coerceField
  guard (d.plain && !d.linear && d.drop.isNone && !d.phantom && d.align.isNone && !isSealedFrom P T m)
  guard (d.fields.zipIdx.all fun ((f, t), j) =>
    (j == i) != (d.proofs.contains f || (t matches .tuple [] _)))
  let (f, u) ← (← fieldsOf P T)[i]?
  return (d, f, u)

/-- Unknown parameters are symbols, never zero. At concrete subtrees
keep the recursive fit check, even for arrays of length zero. -/
def layoutShape (P : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n+1, t =>
    match t with
    | .param .. | .assoc .. => true
    | _ =>
      match Storage.bytesOf P t with
      | .ok (size, _) => decide (size ≤ P.maxSize) && (components P t).any
          (fun ts => ts.all (layoutShape P n))
      | .error _ => (components P t).any
          (fun ts => !ts.isEmpty && ts.all (layoutShape P n))

end Protection

/-! ## The table of coerce.match

The comparison determines a derivation before considering any of the
propositions on values. In particular, failure to prove a field does
not authorize a different comparison. -/
namespace MatchParts

inductive Row where
  | same | byId | given
  | each (next : Row)
  | field (source : Bool) (next : Row)
  | group (join : Bool) (n : Len) (next : Row)
  deriving Inhabited

abbrev Facts := List (String × KTy)

def call : KTm → List KTm → Option (String × List KTm)
  | .app f a, xs => call f (a :: xs)
  | .const name _, xs => some (name, xs)
  | _, _ => none

def key (e : KTm) : Option KTm := do
  let some ("foundation::marker::typeid", xs) := call e [] | none
  guard (xs.length == 9)
  xs[4]?

def fact (L : Facts) (e : KTm) : Option (Bool × KTm × KTm) := do
  match ← call e [] with
  | ("foundation::mem::coerces", xs) =>
    guard (xs.length == 16)
    return (false, ← xs[4]?, ← xs[12]?)
  | _ =>
    let mut p := e
    if let some ("And", [.pi h q, _]) := call e [] then
      let some ("Eq", [.const "Bool" _, x, .const "Bool.true" _]) := call h [] | none
      guard (L.any fun (_, t) => t == .ty h || t == .ty (.isBool x true))
      p := q
    let some ("Eq", [.const "TypeId" _, a, b]) := call p [] | none
    return (true, ← key a, ← key b)

/-- The expression of a relation at smaller types, with the same
implicit arguments the elaborator supplies. -/
def relation (P : Program) (name : String) (A B : Ty) (values : List KTm) : KTm :=
  -- These declarations bind the ordinary type variables. Substitution
  -- also supplies observations for unions, which are not arguments here.
  let vars := typeVarTerms P (image P)
  let args := vars "A" A ++ vars "B" B
  apps (c name) (args.map Prod.snd ++ values)

def known (P : Program) (L : Facts) (byId : Bool) (A B : Ty) : Bool :=
  L.any fun
  | (_, .ty e) =>
    (fact L e).any fun (id, a, b) =>
      let matchesPair := fun x y =>
        a == exactTerm P x && b == exactTerm P y &&
          (id || (let wanted := relation P "foundation::mem::coerces" x y []
                  e == wanted || accepted (sameIn P L e wanted)))
      id == byId && (matchesPair A B || matchesPair B A)
  | _ => false

abbrev field := Protection.transparentField

partial def chain (P : Program) (m : Option String) (T : Ty) (seen : List Ty := []) : List Ty :=
  match field P m T with
  | some (_, _, U) => if U == T || seen.contains U then [T] else T :: chain P m U (T :: seen)
  | none => [T]

def group : Ty → Ty → Option (Ty × Len × Ty)
  | .array (.array T n) m, .array U k => do
    guard (n != .lit 0)
    if let (.lit r, .lit s, .lit t) := (m, n, k) then guard (r * s == t)
    return (T, n, U)
  | .slice (.array T n), .slice U => if n == .lit 0 then none else some (T, n, U)
  | _, _ => none

def directly (P : Program) (L : Facts) (A B : Ty) : Option Row :=
  if A == B then some .same else if known P L true A B then some .byId else none

partial def compare (P : Program) (m : Option String) (L : Facts) (A B : Ty) : Option Row := do
  if let some r := directly P L A B then return r
  let recurse := compare P m L
  match A, B with
  | .array T n, .array U k =>
    if n == k then
      if let some r := recurse T U then return .each r
  | .slice T, .slice U =>
    if let some r := recurse T U then return .each r
  | _, _ => pure ()
  let xs := chain P m A
  let ys := chain P m B
  let wrap (i j : Nat) (r : Row) :=
    (List.range i).foldl (fun row _ => Row.field true row)
      ((List.range j).foldl (fun row _ => Row.field false row) r)
  if xs.length > 1 || ys.length > 1 then
    for (x, i) in xs.zipIdx do
      for (y, j) in ys.zipIdx do
        if let some r := directly P L x y then return wrap i j r
    if let some r := recurse (← xs.getLast?) (← ys.getLast?) then
      return wrap (xs.length - 1) (ys.length - 1) r
  if let some (T, n, U) := group A B then
    if let some r := recurse T U then return .group true n r
  if let some (U, n, T) := group B A then
    if let some r := recurse T U then return .group false n r
  guard (known P L false A B)
  return .given

def positive : Ty → Bool
  | .int .. | .bool | .char | .float .. | .ptr .. => true
  | .array T (.lit n) => n != 0 && positive T
  | _ => false

def coerces := "foundation::mem::coerces"
def takes := "foundation::mem::takes"
def returns := "foundation::mem::returns"
def sameParts := "foundation::mem::same_parts"

/-- A snapshot under the proofs needed to build it, outermost first.
The obligations themselves are emitted separately. A later predicate is
quantified over these witnesses, never over an arbitrary inner snapshot. -/
structure Built where
  value : KTm
  binders : List KTm := []

def construct (K : Logic KTm KTy) (P : Program) (T : Ty) (d : StructDecl)
    (inner : Built) : Option (Built × List KTm) := do
  let mut values : List (String × KTm) := []
  let mut goals := []
  let mut binders := inner.binders
  let mut payload := inner.value
  for ((f, t), i) in (← fieldsOf P T).zipIdx do
    if d.coerceField == some i then
      values := values ++ [(f, payload)]
    else if d.proofs.contains f then
      let .logical A _ := t | none
      let .ty p := K.subst (.fields values) A | none
      goals := goals ++ [binders.foldr KTm.pi p]
      binders := binders ++ [p]
      payload := payload.lift 1 0
      values := values.map (fun (n, x) => (n, x.lift 1 0))
      values := values ++ [(f, .bound 0)]
    else
      values := values ++ [(f, K.tuple t [])]
  return (⟨K.struct T values, binders⟩, goals)

def all : List KTm → KTm
  | [] => c "True"
  | [p] => p
  | p :: ps => andProp p (all ps)

/-- Bind an index and a proof of its bound. The body is already
under the two binders, with the proof at index zero. -/
def eachIndex (n body : KTm) : KTm :=
  .pi (c "Nat") (.pi (natLt (.bound 0) (n.lift 1 0)) body)

def eachGoal (n : KTm) (ps : List KTm) : List KTm :=
  if ps.isEmpty then [] else [eachIndex n (all ps)]

def element (K : Logic KTm KTy) (A : Ty) (x : KTm) : KTm :=
  K.elem A (x.lift 2 0) (.bound 1) (.bound 0)

/-- Facts at a result keep the original opaque proposition as well.
For two sequences, bind both bounds so that each index proof checks
without reference to a term of a different type. -/
def corresponding (K : Logic KTm KTy) (P : Program) (m : Option String) :
    Row → Ty → Ty → KTm → KTm → Option KTm
  | .same, A, _, x, y => some (eq (image P A) x y)
  | .byId, A, B, x, y =>
    if image P A == image P B then some (eq (image P A) x y)
    else some (relation P sameParts A B [x, y])
  | .given, A, B, x, y => some (relation P sameParts A B [x, y])
  | .field true r, A, B, x, y => do
    let (_, f, T) ← field P m A
    corresponding K P m r T B (K.part x (.field f)) y
  | .field false r, A, B, x, y => do
    let (_, f, U) ← field P m B
    corresponding K P m r A U x (K.part y (.field f))
  | .each r, A, B, x, y => do
    let (T, n) ← K.elems A x
    let (U, k) ← K.elems B y
    let left := element K A x
    let right := K.elem B (y.lift 3 0) (.bound 2) (.bound 0)
    let parts ← corresponding K P m r T U (left.lift 1 0) right
    let atIndex := eachIndex n (.pi (natLt (.bound 1) (k.lift 2 0)) parts)
    return andProp (eq (c "Nat") k n) atIndex
  | .group join _ r, A, B, x, y => do
    let (G, F, grid, flat) := if join then (A, B, x, y) else (B, A, y, x)
    let (R, rows) ← K.elems G grid
    let row := element K G grid
    let (T, width) ← K.elems R row
    let (U, count) ← K.elems F flat
    let total := apps (c "Nat.mul") [rows, width]
    let off := apps (c "Nat.mul") [.bound 3, width.lift 4 0]
    let idx := apps (c "Nat.add") [off, .bound 1]
    let a := (element K R row).lift 1 0
    let b := K.elem F (flat.lift 5 0) (idx.lift 1 0) (.bound 0)
    let (T, U, a, b) := if join then (T, U, a, b) else (U, T, b, a)
    let parts ← corresponding K P m r T U a b
    let atIndex := eachIndex rows (eachIndex width (.pi (natLt idx (count.lift 4 0)) parts))
    return andProp (eq (c "Nat") count total) atIndex

def conditions (K : Logic KTm KTy) (P : Program) (m : Option String) (loan : Bool) (kind : String) :
    Row → Ty → Ty → Option KTm → Option (Option Built × List KTm)
  | .same, _, _, x => some (x.map (fun value => { value }), [])
  | .byId, _, _, _ => some (none, [])
  | .given, A, B, x => do
    if kind == coerces then return (none, [])
    let args ← if kind == takes then do pure [← x] else pure []
    return (none, [relation P kind A B args])
  | .field true r, A, B, x => do
    let (d, f, T) ← field P m A
    guard (kind != returns || d.proofs.isEmpty)
    conditions K P m loan kind r T B (x.map fun v => K.part v (.field f))
  | .field false r, A, B, x => do
    let (d, _, U) ← field P m B
    let (v, ps) ← conditions K P m loan kind r A U x
    if kind != takes then return (none, ps)
    match v with
    | none =>
      if d.proofs.isEmpty then return (none, ps)
      let (_, guards) ← construct K P B d { value := .bound 0 }
      let premise := relation P sameParts A U [((← x).lift 1 0), .bound 0]
      return (none, ps ++ [.pi (image P U) (.pi premise ((all guards).lift 1 0))])
    | some a =>
      let (u, qs) ← construct K P B d a
      return (some u, ps ++ qs)
  | .each r, A, B, x => do
    let (T, U) ← match A, B with
      | .array T _, .array U _ | .slice T, .slice U => some (T, U)
      | _, _ => none
    if let some a := x then
      let (_, count) ← K.elems A a
      let (_, ps) ← conditions K P m loan kind r T U (some (element K A a))
      return (none, eachGoal count ps)
    let (_, ps) ← conditions K P m loan kind r T U none
    return (none, ps)
  | .group join n r, A, B, x => do
    let (g, flat) := if join then (A, B) else (B, A)
    let (leaf, _, elem) ← group g flat
    let width := lenTm n
    let mut goals : List KTm := []
    if kind == coerces then
      goals := [natLt (.nat 0) width]
      if let (.array _ a, .array _ b) := (g, flat) then
        goals := goals ++ [eq (c "Nat") (apps (c "Nat.mul") [lenTm a, width]) (lenTm b)]
    else if kind == takes && (A matches .slice _) then
      let count := K.count A (← x)
      if !join then
        goals := [eq (c "Nat") (apps (c "Nat.mod") [count, width]) (.nat 0)]
      else if !loan || !positive leaf then
        goals := [natLe (apps (c "Nat.mul") [count, width]) (.nat P.usizeMax)]
    let (T, U) := if join then (leaf, elem) else (elem, leaf)
    if let some a := x then
      let (rowType, count) ← K.elems A a
      let row := element K A a
      let v := if join then element K rowType row else row
      let (_, ps) ← conditions K P m loan kind r T U (some v)
      return (none, goals ++ eachGoal count (if join then eachGoal width ps else ps))
    let (_, ps) ← conditions K P m loan kind r T U none
    return (none, goals ++ ps)

def takesLoan (P : Program) (x a b : String) (σ : Inst KTm KTy) (goal : KTy) : Bool := Id.run do
  let .ty p := goal | return false
  let some (kind, args) := call p [] | return false
  unless kind == takes && args.length == 17 do return false
  let some (_, t) := σ.types.find? (·.1 == a) | return false
  let some (_, v) := σ.terms.find? (·.1 == x) | return false
  let some (_, u) := σ.types.find? (·.1 == b) | return false
  return args[4]? == some (exactTerm P t) && args[12]? == some (exactTerm P u) && args[16]? == some v

/-- Only inspect a needs or gives entry if its head, past any
quantifiers and implications, is one of the four relations. -/
partial def entry (K : Logic KTm KTy) (P : Program) (result loan : Bool)
    (m : Option String) (L : Facts) (σ : Inst KTm KTy) (a : KTy) : Option KTy := do
  let .ty p := a | none
  if let .pi dom body := p then
    let .ty q ← entry K P result false m L σ (.ty body) | none
    return .ty (.pi dom q)
  let (kind, args) ← call p []
  guard (if result then kind == sameParts else [coerces, takes, returns, "foundation::mem::common_at"].contains kind)
  let find (t : KTm) := σ.types.find? fun (_, T) => exactTerm P T == t
  let (_, A) ← find (← args[4]?)
  let (_, B) ← find (← args[12]?)
  if !result then
    for (_, ty) in L do
      if let .ty e := ty then
        if let some (name, xs) := call e [] then
          if name == kind && xs.length == args.length && args[4]? == xs[4]? && args[12]? == xs[12]? then
            if p == e || accepted (sameIn P L p e) then return ty
  if kind == "foundation::mem::common_at" then
    return .ty (← Common.atRange P m A B (← args[16]?))
  let step ← compare P m L A B
  if result then
    if step matches .given then none
    return .ty (← corresponding K P m step A B (← args[16]?) (← args[17]?))
  let (_, goals) ← conditions K P m loan kind step A B args[16]?
  return .ty (all goals)

end MatchParts

namespace Protection

/-- Expose the result of a literal getter before projecting fields.
Substitute once, lifting the snapshot under every intervening binder. -/
def getterResult : KTm → KTm
  | .app (.lam _ body) arg =>
      body.mapFree (fun j d => if j == 0 then arg.lift d 0 else .bound (j - 1 + d)) 0
  | t => t

/-- An intact fixed array and a scalar each contribute a typed
leaf. Keep every occurrence selected by the record classifier.
A unit field has no children. -/
def exposed (K : Logic KTm KTy) (P : Program) (m : Option String) (T : Ty)
    (v : KTm) : Option (List (Ty × KTm)) := do
  if fixedLeaf T then return [(T,v)]
  let _ ← record P m T
  let fs ← fieldsOf P T
  let v := getterResult v
  return fs.filterMap fun (n,t) =>
    if treatment t == .pure then none else some (t,K.part v (.field n))

/-- The name in a hand-written Core program could belong to another
definition. Only a sealed proposition can have an image introduction.
The checker never reads the private value of an opaque definition. -/
def relationType : Nat → ProofKernel.Term → Bool
  | 0, .sort 0 => true
  | n+1, .pi _ rest => relationType n rest
  | _, _ => false

def installed (P : Program) (name : String := "foundation::mem::reinterprets")
    (arity : Nat := 18) : Bool :=
  (P.definitions.find? (·.name == name)).any
    fun d => d.opaqueBody && relationType arity d.type

def consequent : KTm → KTm
  | .pi _ rest => consequent rest
  | t => t

/-- Only the sealed relation on the actual types can authorize the
field equations. A result whose name is `same_parts` does not suffice.
Keep every enclosing binder on both sides of the implication. -/
def relatedPremise (P : Program) (σ : Inst KTm KTy) (p : KTm) : Option KTm := do
  if let .pi domain body := p then
    return .pi domain (← relatedPremise P σ body)
  let (name,args) ← MatchParts.call p []
  guard (name == MatchParts.sameParts && args.length == 18)
  let related := "foundation::mem::related"
  guard (installed P related)
  let find (t : KTm) := σ.types.find? fun (_, T) => exactTerm P T == t
  let (_, A) ← find (← args[4]?)
  let (_, B) ← find (← args[12]?)
  guard (MatchParts.relation P name A B (args.drop 16) == p)
  return apps (c related) args

/-- The proof term must apply this implication to a proof of the
relation. Foundation's projection provides that proof from the result. -/
def resultElim (K : Logic KTm KTy) (P : Program) (m : Option String)
    (L : MatchParts.Facts) (σ : Inst KTm KTy) (a : KTy) : Option KTy := do
  let .ty q ← MatchParts.entry K P true false m L σ a | none
  let .ty p := a | none
  let premise ← relatedPremise P σ p
  return .ty (.pi premise (q.lift 1 0))

/-- For a structural validity or restoration proof the replayed side
condition is only a premise. Preserve the entire original conclusion,
including its binders. In particular an existing proof needs no route.
A name alone never supplies a theorem about an arbitrary definition. -/
def partsNeed (P : Program) (σ : Inst KTm KTy) (goal condition : KTy) :
    KTy × Option KTy := Id.run do
  if goal == condition then return (goal, none)
  let .ty p := goal | return (condition, none)
  let tail := consequent p
  let some (name,args) := MatchParts.call tail [] | return (condition, none)
  unless [MatchParts.coerces, MatchParts.takes, MatchParts.returns].contains name do
    return (condition, none)
  let arity := if name == MatchParts.takes then 17 else 16
  unless args.length == arity do return (goal, none)
  if name == MatchParts.coerces then
    unless PartsContract.installed P.usize P.definitions P.inductives do return (goal, none)
  else unless installed P name arity do return (goal, none)
  let find (t : KTm) := σ.types.find? fun (_, T) => exactTerm P T == t
  let some (_, A) := args[4]?.bind find | return (goal, none)
  let some (_, B) := args[12]?.bind find | return (goal, none)
  unless MatchParts.relation P name A B (args.drop 16) == tail do return (goal, none)
  let .ty q := condition | return (goal, none)
  -- Discharge an empty list of side conditions with True.intro here.
  if q == c "True" then return (goal, some goal)
  return (goal, some (.ty (.pi q (p.lift 1 0))))

/-- Transitivity of two supplied image proofs (Transport.trans). The
middle endpoint includes every argument of the type, the hidden
dictionaries, and the precise witness. No field is opened here. -/
def via (facts : MatchParts.Facts) (args : List KTm) : Option KTm := do
  let edges := facts.filterMap fun (_,ty) => do
    let .ty p := ty | none
    let ("foundation::mem::reinterprets",xs) ← MatchParts.call p [] | none
    guard (xs.length == 18 && p == apps (c "foundation::mem::reinterprets") xs)
    return (p, xs.take 8, (xs.drop 8).take 8, xs[16]?, xs[17]?)
  for (p,a,b,x,y) in edges do
    if a == args.take 8 && x == args[16]? then
      for (q,b',d,y',z) in edges do
        if b == b' && y == y' && d == (args.drop 8).take 8 && z == args[17]? then
          return andProp p q
  none

/-- Walk both layouts in declaration order. At the same address and
type, retain the field and require a proof of its value. Otherwise
advance only the source, and only past ordinary data. In particular
a protected zero-size field cannot disappear into a padding interval. -/
def projectFields {α : Type} (ty : α → Ty) (dims : Ty → Option (Nat × Nat)) :
    List α → List α → Nat → Nat → Option (List (α × α))
  | [], [], _, _ => some []
  | [], _ :: _, _, _ => none
  | f :: fs, gs, i, j => do
    let (n,a) ← dims (ty f)
    let p := Storage.alignUp i a
    if let g :: rest := gs then
      let (m,b) ← dims (ty g)
      let q := Storage.alignUp j b
      if p == q && ty f == ty g then
        return (f,g) :: (← projectFields ty dims fs rest (p+n) (q+m))
    guard (treatment (ty f) == .data)
    projectFields ty dims fs gs (p+n) j

/-- The one payload of a union whose other variants are empty. Such a
union has as many parts as its payload, whether or not that is there. -/
def unionPayload (P : Program) (T : Ty) : Option Ty := do
  let .named name .. := T | none
  let d ← P.enums.find? (·.name == name)
  guard d.union
  match (← variantsOf P T).filter (!·.2.isEmpty) with
  | [(_, [t])] => some t
  | _ => none

/-- Elements without bytes are counted by their parts: the lengths of the
arrays around the part that a transparent record or a union of one payload
holds. A type that isn't known yet ends the list and has to be the same on
both sides, so that every instance has the same count. -/
def countFactors (P : Program) : Nat → Ty → Option (List Nat × Option Ty)
  | 0, _ => none
  | _+1, .array _ (.lit 0) => some ([], none)
  | n+1, .array t (.lit k) => do
    let (fs, last) ← countFactors P n t
    return (k :: fs, last)
  | _, t@(.array ..) | _, t@(.param _) | _, t@(.assoc ..) => some ([], some t)
  | n+1, t@(.named name ..) => do
    if let some u := unionPayload P t then return ← countFactors P n u
    let some i := (P.structs.find? (·.name == name)).bind (·.coerceField) | return ([], none)
    let (_,u) ← (← fieldsOf P t)[i]?
    countFactors P n u
  | _, _ => some ([], none)

/-- What a proof about two types still has to show about their layouts.
Two known layouts are compared here, and two that are written alike are
equal at every instance. Otherwise the sizes and the alignments have to be
proved equal, and that `u` fits where `t` does: a type over the limit has
size zero in a proof. Whether a type is a pointer, which its layout also
says, does not matter to a place that holds it. -/
def equalLayouts (P : Program) (t u : Ty) : Option (List KTm) := do
  if fitsAt P 64 t && fitsAt P 64 u then
    guard ((Storage.bytesOf P t).toOption == (Storage.bytesOf P u).toOption)
    return []
  guard (layoutShape P 64 t && layoutShape P 64 u)
  let (left, right) := (layoutTerm P t, layoutTerm P u)
  if left == right then return []
  let of (f : String) (l : KTm) : KTm := apps (c f) [.nat P.maxSize, l]
  let same (f : String) : KTm := eq (c "Nat") (of f left) (of f right)
  return [same "Layout.size", same "Layout.align",
    .pi (of "Layout.in_range" left) ((of "Layout.in_range" right).lift 1 0)]

/-- A view of a slice keeps the number of its elements. Where they have
bytes, the extent determines it. Where they have none, or may have none,
erasure goes by the parts (`Run.regroup`), so these have to agree. -/
def keepsCount (P : Program) (t u : Ty) : Bool :=
  (fitsAt P 64 t && (Storage.bytesOf P t).toOption.any (·.1 > 0))
    || (countFactors P 64 t).any fun fs => countFactors P 64 u == some fs

/-- Rebuild all enclosing quantifiers and implications around the
field obligations. The body uses the same bound variables throughout.
A fact outside this telescope cannot stand for its bound witnesses. -/
def imagePremise (K : Logic KTm KTy) (P : Program) (m : Option String)
    (facts : MatchParts.Facts) (σ : Inst KTm KTy) (p : KTm) : Option KTm := do
  if let .pi domain body := p then
    return .pi domain (← imagePremise K P m [] σ body)
  let ("foundation::mem::reinterprets",args) ← MatchParts.call p [] | none
  guard (args.length == 18 && installed P)
  let find (t : KTm) := σ.types.find? fun (_, T) => exactTerm P T == t
  let (_, A) ← find (← args[4]?)
  let (_, B) ← find (← args[12]?)
  let (x,y) := (← args[16]?, ← args[17]?)
  guard (MatchParts.relation P "foundation::mem::reinterprets" A B [x,y] == p)
  if let some both := via facts args then
    return both
  -- Identity is uniform in the layout, even at a private type.
  if A == B && (x == y || !(A matches .named ..) || (exposed K P m A x).isNone) then
    return eq (image P A) x y
  if let some (t,u) := (match A,B with
      | .array t _, .array u _ | .slice t, .slice u => some (t,u)
      | _, _ => none) then
    let layouts ← equalLayouts P t u
    if let (.array _ n, .array _ k) := (A,B) then
      guard (n == k && layoutShape P 64 A && layoutShape P 64 B)
    else guard (keepsCount P t u)
    let (_, count) ← K.elems A x
    let (_, limit) ← K.elems B y
    let v := (MatchParts.element K A x).lift 1 0
    let w := K.elem B (y.lift 3 0) (.bound 2) (.bound 0)
    let child := MatchParts.relation P "foundation::mem::reinterprets" t u [v,w]
    let indexed := MatchParts.eachIndex count (.pi (natLt (.bound 1) (limit.lift 2 0)) child)
    let point := andProp (eq (c "Nat") limit count) indexed
    return MatchParts.all (layouts ++ [point])
  let left ← exposed K P m A x
  let right ← exposed K P m B y
  if left.length == right.length then
    guard (layoutShape P 64 A && layoutShape P 64 B)
    let align : Ty → Option Len := fun t => do
      let .named n .. := t | none
      let d ← P.structs.find? (·.name == n)
      d.align
    let dims := fun t => (Storage.bytesOf P t).toOption
    let same := fun t u => t == u || ((dims t).any fun d => dims u == some d)
    guard (align A == align B || same A B)
    let goals ← (left.zip right).mapM fun ((t,v),(u,w)) => do
      if t == u then return [eq (image P t) v w]
      return (← equalLayouts P t u) ++
        [MatchParts.relation P "foundation::mem::reinterprets" t u [v,w]]
    return MatchParts.all goals.flatten
  guard (fitsAt P 64 A && fitsAt P 64 B)
  let layout ← (Storage.bytesOf P A).toOption
  guard (layout == (← (Storage.bytesOf P B).toOption))
  let pairs ← projectFields Prod.fst (fun t => (Storage.bytesOf P t).toOption) left right 0 0
  return MatchParts.all (pairs.map fun ((t,a),(_,b)) => eq (image P t) a b)

/-- This supplies a conditional theorem. The proof argument itself
still checks at the original proposition in both judgments. -/
def introduction (K : Logic KTm KTy) (P : Program) (m : Option String)
    (facts : MatchParts.Facts) (σ : Inst KTm KTy) (goal : KTy) : Option KTy := do
  let .ty p := goal | none
  let premise ← imagePremise K P m facts σ p
  return .ty (.pi premise (p.lift 1 0))

end Protection

def logic (P : Program) : Logic KTm KTy :=
  let K := baseLogic P
  { K with
    takesLoan := MatchParts.takesLoan P
    partsEntry := fun loan m L σ a => (MatchParts.entry K P false loan m L σ a).getD a
    partsResult := Protection.resultElim K P
    partsNeed := Protection.partsNeed P
    imageIntro := Protection.introduction K P }

mutual
/-- A runtime type determines its entry once it has no type parameter or
associated type left (`core.entry.held`). -/
def tyKnown : Ty → Bool
  | .param _ | .assoc .. => false
  | .ptr T | .static T | .slice T | .array T _ => tyKnown T
  | .tuple Ts .. | .named _ Ts _ _ => typesKnown Ts
  | .fnPtr _ Ts R | .externFn _ Ts R => tyKnown R && typesKnown Ts
  | _ => true

def typesKnown : List Ty → Bool
  | [] => true
  | T :: Ts => tyKnown T && typesKnown Ts
end

/-- The names a signature binds, which its types and entries may use: its
type parameters, logical parameters, parameters, `needs` entries, result
and `gives` entries. -/
def binders (sig : FnSig KTm KTy) : List String :=
  sig.typeParams.map (·.name) ++ sig.generic.map (·.1) ++ sig.params.map (·.1)
    ++ sig.needs.map (·.name) ++ [sig.result] ++ sig.gives.map (·.1)

/-- `x` with the first number of primes that gives a name `taken` is false
of. -/
partial def freshName (taken : String → Bool) (x : String) : String :=
  if taken (x ++ "'") then freshName taken (x ++ "'") else x ++ "'"

/-- A signature with type parameters replaced by types, and the logical
variables of those parameters (their snapshot types and dictionaries) by
terms, as in `StructDecl.fieldsAt`. What is put in belongs to the place the
signature is used at, and is never taken for a name the signature binds: a
binder it mentions is renamed apart from it. -/
def substSig (P : Program) (types : List (String × Ty)) (params : List TyParam)
    (sig : FnSig KTm KTy) (indices : List (String × KTm) := [])
    (evs : List (String × List Ev) := []) : FnSig KTm KTy :=
  -- a variable of `x`: itself, one of its type parameter's, its final value
  let mentions (x : String) : Bool :=
    let of (y : String) := y == x || y.startsWith (x ++ "::") || y == finalName x
    types.any (·.2.mentions x (·.anyVar of) (·.anyVar of)) || indices.any (·.2.anyVar of)
  let replaced := types.map (·.1) ++ indices.map (·.1)
  let captured := (binders sig).filter fun x => !replaced.contains x && mentions x
  let rename (x : String) : String :=
    if captured.contains x then
      freshName (fun y => mentions y || replaced.contains y || (binders sig).contains y) x
    else x
  -- a renamed type parameter meets its bounds by the renamed bounds
  let own := sig.typeParams.filter (captured.contains ·.name)
  let types := types ++ own.map fun q => (q.name, { q with name := rename q.name }.arg)
  let params := params ++ own
  let evs := evs ++ own.map fun q =>
    (q.name, q.bounds.zipIdx.map fun (_, k) => .bound (.param (rename q.name)) k [])
  let indices := indices ++ (captured.filter fun x => !own.any (·.name == x)).flatMap fun x =>
    [(x, .var (rename x)), (finalName x, .var (finalName (rename x)))]
  let σ := typeModelTerms P (image P) types params evs ++ indices
  let ty (T : Ty) : Ty := normTy P (P.declTyAt params types evs σ T)
  let lt := substLogical P params σ
  -- The member's own parameters stay abstract, but their requirements
  -- can refer to Self and to the enclosing trait's parameters and indices.
  let bound (b : Bound) : Bound :=
    { b with args := b.args.map ty, indices := b.indices.map (KTm.subst σ),
             bindings := b.bindings.map fun (n, t) => (n, ty t) }
  { sig with
    typeParams := sig.typeParams.map fun q =>
      { q with name := rename q.name, bounds := q.bounds.map bound }
    needs := sig.needs.map fun n => { n with name := rename n.name, ty := lt n.ty }
    generic := sig.generic.map fun e => (rename e.1, lt e.2)
    params := sig.params.map fun q => (rename q.1, q.2.1, ty q.2.2)
    ret := match sig.ret with
      | .owned T => .owned (ty T)
      | .places cs => .places (cs.map fun c => (c.1, ty c.2))
    result := rename sig.result
    gives := sig.gives.map fun e => (rename e.1, lt e.2)
    closed := sig.closed.map rename }

/-- The function `tupleScopeName n m` names, generic over the `n`
component types, each bounded by `Scope`: its signature is the trait's
member at the tuple, and its body calls the member of each component on
its component place, `enter` in order and `exit` in reverse
(`core.check.enter.tuple`). It is not checked as a body: the rule checks
the tuple's `enter` and `exit` where they are called. It only runs. -/
def Program.tupleScopeFn (P : Program) (g : String) : Option (FnSig KTm KTy × Stmt KTm KTy) := do
  let ["scope", "tuple", n, m] := g.splitOn "." | none
  let n ← n.toNat?
  guard (g == tupleScopeName n m)
  let i ← P.implNamed (tupleScopeImplName n)
  let I := i.trait
  let _ ← i.members.lookup m
  let t ← P.traits.find? (·.name == I)
  let msig ← t.members.lookup m
  let own (j : Nat) : Ev := .bound (.param s!"A{j}") 0 []
  let self : Ev := .impl i.name (i.typeParams.map (.param ·.name)) [] ((List.range n).map own)
  let sig := substSig { P with scope := i.typeParams } [("Self", i.ty)] t.lead msig [] [("Self", [self])]
  let self ← sig.params.head?.map (·.1)
  let sig := { sig with typeParams := i.typeParams }
  let js := List.range n
  let part (j : Nat) : Target KTm KTy := { callee := .member I [.param s!"A{j}"] m [], evidence := [own j] }
  let of (N : String) (j : Nat) : Ty := .assoc I N [.param s!"A{j}"] [] [own j]
  let place (j : Nat) : Arg KTm KTy := .shr (.field (.loc self) (toString j))
  let out (j : Nat) : String := s!"part{j}"
  if m == "enter" then
    -- each component yields what is inside it and what is held; the tuple
    -- yields the tuple of the first and that of the second
    let inside : Ty := .tuple (js.map (of "Inside"))
    let held : Ty := .tuple (js.map (of "Held"))
    let R : Ty := .tuple [inside, held]
    let each (f : String) : RVal KTm KTy :=
      .tuple (js.map fun j => .move (.field (.loc (out j)) f))
    let done : Stmt KTm KTy :=
      .var "inside" inside (.assign (.loc "inside") (each "0")
        (.var "held" held (.assign (.loc "held") (each "1")
          (.var "result" R (.assign (.loc "result")
            (.tuple [.move (.loc "inside"), .move (.loc "held")])
            (.ret (.move (.loc "result")) []))))))
    let body := js.foldr (fun j rest =>
      .var (out j) (.tuple [of "Inside" j, of "Held" j])
        (.assign (.loc (out j)) (.call (part j) [place j] [] [] []) rest)) done
    pure ({ sig with ret := .owned R }, body)
  else
    -- each component is passed its own part of what is held
    let [_, (held, _)] := sig.params | none
    let body := js.foldl (fun rest j =>
      .var (out j) (.tuple [])
        (.assign (.loc (out j))
          (.call (part j) [place j, .val (.move (.field (.loc held) (toString j)))] [] [] []) rest))
      (.ret (.const .unit) [])
    pure (sig, body)

/-- The function `discardDropName` names: `drop<T>` (`core.ctx.drop`) of its
`self`, which takes what the member lends, of types without parts. -/
def Program.discardDropFn (P : Program) (g : String) : Option (FnSig KTm KTy × Stmt KTm KTy) := do
  guard (g == discardDropName)
  let t ← P.dropTrait
  let (_, msig) ← t.members.find? (·.2.dropDef)
  let (drop, _) ← P.fns.find? (·.2.intrinsic == some .drop)
  let (self, _) ← msig.params.head?
  -- a result with parts is a tuple of units, which gives nothing either
  let units := match msig.ret with
    | .owned (.tuple ts ..) => ts.length
    | _ => 0
  let R : Ty := .tuple (List.replicate units (.tuple []))
  let sig := { msig with
    typeParams := [{ name := "T" }]
    params := msig.params.zipIdx.map fun ((x, m, _), i) => (x, m, if i == 0 then .param "T" else .tuple [])
    ret := .owned R }
  let last : Stmt KTm KTy := if units == 0 then .ret (.const .unit) [] else
    .var "given" R (.assign (.loc "given") (.tuple (List.replicate units (.const .unit)))
      (.ret (.copy (.loc "given")) []))
  pure (sig,
    .var "done" (.tuple []) (.assign (.loc "done")
      (.call { callee := .fn drop, types := [.param "T"] } [.val (.move (.loc self))] [] [] []) last))

/-- A built-in implementation's function: a tuple scope's, or the `drop` of a
type that is `Discard`. -/
def Program.builtInFn (P : Program) (g : String) : Option (FnSig KTm KTy × Stmt KTm KTy) :=
  P.tupleScopeFn g <|> P.discardDropFn g

/-- A function's signature: declared, or a built-in implementation's. -/
def Program.fnSig (P : Program) (g : String) : Option (FnSig KTm KTy) :=
  (P.fns.lookup g) <|> (P.builtInFn g).map (·.1)

/-- A function's body: declared, or a built-in implementation's. -/
def Program.bodyOf (P : Program) (g : String) : Option (Stmt KTm KTy) :=
  (P.bodies.lookup g) <|> (P.builtInFn g).map (·.2)

/-- The signature of `I::m` for a full trait application, receiver first,
at the trait's indices `idx`: the member's declaration with `Self`, the
trait's parameters and its indices replaced, `Self`'s dictionary the one
the evidence `self` gives. That the receiver implements `I` at those indices
is `self`, which the call checks (`core.check.evidence`). -/
def memberSig (P : Program) (I : String) (ts : List Ty) (m : String) (idx : List KTm := [])
    (self : List Ev := []) : Option (FnSig KTm KTy) := do
  let t ← P.traits.find? (·.name == I)
  let recv :: args := ts.map (normTy P) | none
  guard (args.length == t.params.length && idx.length == t.indices.length)
  let sig ← t.members.lookup m
  -- that the receiver implements the trait is the call's first piece of
  -- evidence (`core.check.evidence`); every implementation names a function
  -- for `m` or the trait a default (`core.check.trait`)
  -- The receiver is a view parameter exactly when the member takes
  -- a view target. Other methods of the same trait stay sized.
  let lead := if sig.typeParams.any (·.byteExtent) then
      t.lead.map fun q => {q with byteExtent := q.name == "Self"}
    else t.lead
  some (substSig P (("Self", recv) :: t.params.zip args) lead sig
    ((t.indices.map (·.1)).zip idx) (evidenceFor lead self))

/-- What a type holds inline (`types.decl.finite`): declarations by name,
associated types as `I|N`, and type parameters; a declaration holds the
arguments for the parameters it holds inline (`held`), an associated type
every part of its receiver and arguments. -/
partial def holdsInline (held : List (String × List Bool)) : Ty → List String × List String
  | .param a => ([], [a])
  | .tuple Ts .. => all held Ts
  | .array T _ | .slice T => holdsInline held T
  | .named n Ts _ _ =>
    match held.lookup n with
    | none => ([], [])
    | some hs =>
      let (ns, ps) := all held ((Ts.zip hs).filterMap fun (T, h) => if h then some T else none)
      (n :: ns, ps)
  | .assoc I N Ts _ _ =>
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
  P.structs.map (fun d => (d.name, d.typeParams.map (·.name), d.parts))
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
      let is := bounds.map fun b => do
        let i ← index b.1
        let decl ← P.traits[i]?
        let fixed ← b.2.2.mapM fun (n, _) => decl.assocs.findIdx? (· == n)
        guard (sorted fixed)
        return i
      is.all Option.isSome && sorted (is.filterMap id)
    let layout := match body with
      | .logical .. => true
      | _ => (holdsInline P.heldParams body).2.all fun x =>
          (List.range binders.length).all fun i => x != anyBinder 0 i
    ordered && layout
  | _ => false
where
  /-- Strictly increasing: in order, and no trait twice. -/
  sorted : List Nat → Bool
    | a :: b :: rest => a < b && sorted (b :: rest)
    | _ => true

/-- The plain values of `core.check.foreign` (`foreign.value`). A recursive
path cannot describe a finite by-value layout. A pointer is an address and
no right, so foreign code may pass one to anything. -/
private def foreignValue (P : Program) : Nat → Ty → Bool
  | _, .int w _ _ => [8, 16, 32, 64].contains w
  | _, .float w => w == 32 || w == 64
  | _, .bool | _, .char | _, .ptr _ | _, .externFn .. => true
  | fuel + 1, .named name [] [] _ =>
    match P.structs.find? (·.name == name) with
    | some s => s.cAbi && s.typeParams.isEmpty && s.indices.isEmpty &&
        s.copy && s.plain && !s.linear && (s.drop.isNone || s.derivedDrop) && !s.fields.isEmpty &&
        s.fields.all fun (_, t) => foreignValue P fuel t
    -- an `extern enum` (`foreign.value.enum`)
    | none => match P.enums.find? (·.name == name) with
      | some e => e.tag.isSome && e.copy &&
          e.variants.all fun (_, ts) => ts.all (foreignValue P fuel)
      | none => false
  | _, _ => false

/-- A `Phantom` struct whose fields hold only `()` and structs of the same kind.
The fuel bounds the depth of that. -/
private def emptyRight (P : Program) : Nat → StructDecl → Bool
  | 0, _ => false
  | fuel + 1, s => s.phantom && s.typeParams.isEmpty && s.fields.all fun (_, t) =>
    match t with
    | .tuple [] => true
    | .named name [] _ _ =>
      match P.structs.find? (·.name == name) with
      | some inner => emptyRight P fuel inner
      | none => false
    | _ => false

/-- A right that foreign code may lend (`foreign.roots`): a `Phantom` struct
sealed by its module, as the roots and a thread's `Current` are. -/
private def foreignRight (P : Program) : Ty → Bool
  | .named name [] _ _ =>
    match P.structs.find? (·.name == name) with
    | some s => s.sealed.isSome && emptyRight P (P.structs.length + 1) s
    | none => false
  | _ => false

/-- A logical parameter of a defined extern function, which no foreign caller
writes: its type has a value whatever the program says, since it has a
constructor that takes numbers alone, as `ThreadId` does. -/
private def foreignName (P : Program) : KTy → Bool
  | .ty (.const name _) =>
    let rec numbers : ProofKernel.Term → Bool
      | .pi (.constant "Nat" _) body => numbers body
      | .constant own _ => own == name
      | _ => false
    match P.inductives.find? (·.name == name) with
    | some i => i.params == 0 && i.ctors.any (fun c => numbers c.type)
    | none => false
  | _ => false

/-- An object of which foreign code gets the address and no more
(`foreign.object`, `foreign.callback.type`): what a type parameter stands for, a
tuple, an array, or a declared struct or enum that is not `Phantom` and has no
logical parameters. The type checker asks more where the header names the
type. -/
private def foreignObject (P : Program) : Ty → Bool
  | .param _ | .tuple .. | .array .. => true
  | .named name _ is _ =>
    match P.structs.find? (·.name == name) with
    | some s => s.foreign || is.isEmpty && !s.phantom
    | none => is.isEmpty && match P.enums.find? (·.name == name) with
      | some e => !e.union && !isPhantom P (.named name [] [] [])
      | none => false
  | _ => false

/-- `foreign.own.cross`: a sealed linear struct over a type that may stand for
a foreign object, whose first field is a pointer to it and whose other fields
are logical. Its module alone can say what holding one means, and the pointer
is all of it that runs, so it crosses as that pointer. -/
def ownsForeign (s : StructDecl) : Bool :=
  match s.typeParams, s.fields with
  | [p], (_, first) :: rest => p.maybeForeign && s.sealed.isSome && s.linear &&
      s.drop.isNone && s.indices.isEmpty && first == .ptr (.param p.name) &&
      rest.all (·.2.isLogical)
  | _, _ => false

/-- `foreign.own.cross`: a sealed struct that holds one value of its
first type parameter where a pointer leads, such as std's `Box`. The pointer is
its first field and its other fields leave nothing that runs, so it crosses as
that pointer. Foreign code that gives one back gives what it was given
(`foreign.caller`). -/
def ownsObject (P : Program) (s : StructDecl) : Bool :=
  match s.typeParams, s.fields with
  | p :: _, (_, first) :: rest => !p.maybeForeign && s.sealed.isSome &&
      (s.linear || s.drop.isSome) && s.indices.isEmpty && first == .ptr (.param p.name) &&
      rest.all fun (_, t) => t.isLogical || match t with
        | .named name .. => P.structs.any fun s => s.name == name && s.phantom
        | _ => false
  | _, _ => false

/-- An owner of a foreign object, or of a plain value of C, and a box of an
object of Proverb or of a plain value. -/
private def foreignOwner (P : Program) (T : Ty) : Bool := boxed T || match T with
  | .named name [T] [] _ => P.structs.any (fun s => s.name == name && ownsForeign s) &&
    match T with
    | .named object .. => P.structs.any (fun s => s.name == object && s.foreign) ||
        foreignValue P (P.structs.length + P.enums.length) T
    | _ => false
  | _ => false
where
  boxed : Ty → Bool
    | .named name (T :: _) [] _ => P.structs.any (fun s => s.name == name && ownsObject P s) &&
        (foreignValue P (P.structs.length + P.enums.length) T || foreignObject P T && !isForeignObject P T)
    | _ => false

/-- What crosses by value as one pointer, which may be null for an enum such as
`Option`: one variant holds nothing, and the other an address or an owner
(`foreign.value`, `foreign.own.cross`). -/
private def foreignPointer (P : Program) (T : Ty) : Bool := foreignOwner P T || match T with
  | .named n ts [] es =>
    -- one with a tag of its own stores it always (`layout.repr.tag`)
    match (P.enums.find? fun e => e.name == n && !e.union && e.tag.isNone).bind fun e =>
        e.variantsAt P (image P) (modelImage P) (modelFn P) ts es with
    | some [(_, []), (_, [held])] | some [(_, [held]), (_, [])] =>
        foreignOwner P held || (held matches .ptr _ | .externFn ..)
    | _ => false
  | _ => false

/-- `foreign.result`: an enum of two variants, each of which holds nothing or
one value of a type parameter, such as `Option` and `Result`. Without cleanup of
its own, nothing is lost when its parts go into a struct of C. -/
def isTagged (e : EnumDecl) : Bool :=
  !e.union && e.tag.isNone && !e.linear && (e.drop.isNone || e.derivedDrop) && e.variants.length == 2 &&
    e.variants.all fun (_, held) => match held with
      | [] => true
      | [.param x] => e.typeParams.any (·.name == x)
      | _ => false

/-- What foreign code gets as a struct of a tag and a union. Every type
argument is `()`, a plain value, one pointer, or such an enum again. -/
private def foreignTagged (P : Program) : Ty → Bool
  | .named n ts [] _ => P.enums.any (fun e => e.name == n && isTagged e) &&
      ts.all fun T => T == .tuple [] || foreignValue P (P.structs.length + P.enums.length) T ||
        foreignPointer P T || foreignTagged P T
  | _ => false

/-- Destruction needs an aggregate whose fields are visible from the
lexical module of the body, including when the body is generic. -/
def canDestruct (P : Program) (T : Ty) (m : Option String) : Bool :=
  match normTy P T with
  | .tuple .. => true
  | .named n .. => P.structs.any (·.name == n) && !isSealedFrom P T m
  | _ => false

/-- The evidence for the member `m`'s own bounds, from the evidence `evs` of
a call of it: that for the enclosing parameters comes first
(`Target.ownEvidence`). -/
def TraitDecl.ownEv (t : TraitDecl) (m : String) (evs : List Ev) : List Ev :=
  let own := ((t.members.lookup m).map (·.typeParams)).getD []
  evs.drop (evs.length - (own.map (·.bounds.length)).sum)

/-- The trait `I` is a scope trait: the language item `scope`, `scope_mut`,
`during` or `during_mut`. -/
def isScopeTrait (P : Program) (I : String) : Bool :=
  [P.scopeTrait, P.scopeTraitMut, P.duringTrait?, P.duringTraitMut?].contains (some I)

/-- The callee is the member `m` of a scope trait: a call of the trait's
member, or of the function an implementation of it names for `m`
(`core.check.enter`, `core.check.enter.pinned`). -/
def scopeMember (P : Program) (m : String) : Callee KTm KTy → Bool
  | .member I _ m' _ => isScopeTrait P I && m' == m
  | .fn g => P.impls.any fun i => isScopeTrait P i.trait && i.members.lookup m == some g

/-- For a target of `enter` of a scope trait and the logical results it gave, the
`exit` of the same implementation: the member at the same receiver, or the
function the implementation names, at the same arguments and evidence. The
key is its last logical argument: one that `enter` gave (`Scope`), or was
called at (`During`) (`core.check.enter.pinned`, `core.check.enter.key`). -/
def scopeExitOf (P : Program) (f : Target KTm KTy) (keys : List KTm) : Option (Target KTm KTy) :=
  match f.callee with
  | .member I ts "enter" idx =>
    if isScopeTrait P I then
      some { f with callee := .member I ts "exit" idx, indices := f.indices ++ keys }
    else none
  | .fn g => do
    let i ← P.impls.find? fun i => isScopeTrait P i.trait && i.members.lookup "enter" == some g
    let e ← i.members.lookup "exit"
    some { f with callee := .fn e, indices := f.indices ++ keys }
  | _ => none

/-- A trait member call's receiver and trait arguments meet the bounds of
the member's enclosing parameters, by the first pieces of the call's
evidence (`core.check.trait`, `core.check.evidence`): `Self: I`, then what
the member's default asks of them beyond the trait, which it records on its
own parameters. A call dispatched to an override meets them too. -/
def memberBounds (P : Program) (L : List (String × KTy)) (f : Target KTm KTy) : Bool := Option.getD (dflt := false) do
  let .member I (recv :: args) m idx := f.callee | return f.callee matches .fn _
  let t ← P.traits.find? (·.name == I)
  let msig ← t.members.lookup m
  let own := (msig.typeParams.map (·.bounds.length)).sum
  let es := f.evidence.take (f.evidence.length - own)
  let ts := recv :: args
  let types := ((t.lead ++ msig.typeParams).map (·.name)).zip (ts ++ f.types)
  let lead ← match t.defaults.lookup m with
    | some g => do pure ((← P.sigs.lookup g).typeParams.take t.lead.length)
    | none => pure t.lead
  let indices := ((t.indices ++ msig.generic).map (·.1)).zip (idx ++ f.indices)
  -- the bounds at the call's arguments, as a member's own are (`substSig`)
  let inst := substSig P types (lead ++ msig.typeParams) { typeParams := lead } indices
    (evidenceFor (lead ++ msig.typeParams) f.evidence)
  let reqs := (inst.typeParams.zip ts).flatMap fun (q, u) => q.bounds.map (u, ·)
  return ts.length == lead.length && levelsOk P L lead ts && es.all (evidenceLevelsOk P L) && es.length == reqs.length &&
    (lead.zip ts).all (fun (q, u) => hasClasses P q u) &&
    (reqs.zip es).all fun ((u, b), e) => provesBound P e u b

/-- `x` names a static, and following the addresses in its data ends after at
most `n` statics. With as many as the program has, no static leads back to
itself. -/
def leadsOut (P : Program) : Nat → String → Bool
  | 0, _ => false
  | n + 1, x => (P.statics.find? (·.name == x)).any fun d => (Datum.addresses d.init).all (leadsOut P n)

/-- The statics, each after those whose addresses it holds. -/
def staticsInOrder (P : Program) : List StaticDecl :=
  (List.range P.statics.length).flatMap fun n =>
    P.statics.filter fun d => leadsOut P (n + 1) d.name && !leadsOut P n d.name

/-- The value of `d` at the closed type `T`, or why it is none
(`core.check.static`). Data has no logical part, and builds a sealed struct
only where it is written in that struct's module, `m`. The address of a
static has the static's value, as `&static X` has. In a `shared` static a
cell holds data too. No term says what, and none needs to, since no proof
knows a shared static's value. -/
partial def datumValue (P : Program) (T : Ty) (d : Datum) (m : Option String := none) (shared : Bool := false) :
    Except String KTm := do
  let T := normTy P T
  let K := logic P
  let each (Us : List Ty) (xs : List Datum) : Except String (List KTm) := do
    if Us.length != xs.length then throw "the initializer has another number of parts than its type"
    if Us.any (·.isLogical) then throw "the initializer's type has a logical part"
    (Us.zip xs).mapM fun (U, x) => datumValue P U x m shared
  match d with
  | .address x => do
    let .static U := T | throw "the initializer has another type"
    let some d := P.statics.find? fun d => d.name == x && !d.mutable && !d.shared && !d.thread
      | throw "the initializer is not the address of an immutable static"
    let V := normTy P d.ty
    match U, V with
    | .slice A, .array B (.lit n) =>
      if A != B then throw "the initializer has another type"
      return K.range V (← datumValue P V d.init) (.nat 0) (.nat n) (embed (numeralLe n P.usizeMax))
    | _, _ =>
      if U != V then throw "the initializer has another type"
      datumValue P V d.init
  | .const c => do
    let U ← (constTy c : Chk Ty).mapError (·.detail)
    if normTy P U != T then throw "the initializer has another type"
    return K.const c
  | .fields xs => do
    if let some U := cellOf P T then
      if !shared then throw "the initializer holds a cell"
      if isSealedFrom P T m then throw "the initializer builds a sealed struct"
      let _ ← each [U] xs
      return .unrepresented "the content of a cell"
    let some fs := fieldsOf P T | throw "the initializer has another type"
    if isSealedFrom P T m then throw "the initializer builds a sealed struct"
    let ts ← each (fs.map (·.2)) xs
    return if T matches .tuple .. then K.tuple T ts else K.struct T ((fs.map (·.1)).zip ts)
  | .variant v xs => do
    let .named n ts _ es := T | throw "the initializer has another type"
    let some vs := (P.enums.find? (·.name == n)).bind
        (·.variantsAt P (image P) (modelImage P) (modelFn P) ts es)
      | throw "the initializer has another type"
    let some Us := vs.lookup v | throw "the initializer's type has no such variant"
    return K.variant T v (← each Us xs)
  | .array xs => do
    let .array U (.lit n) := T | throw "the initializer has another type"
    return K.array U (← each (List.replicate n U) xs)
  | .repeated x => do
    let .array U n@(.lit _) := T | throw "the initializer has another type"
    return K.repeated U (← datumValue P U x m shared) n
  | .within m x => datumValue P T x (some m) shared
  | .run .. | .absent | .unwritten | .null | .empty | .pointer _ | .proof _ =>
    throw "only the data of a run can contain this form"

/-- The value of the immutable static `d`, which `check` has found to have
one. -/
def staticValue (P : Program) (d : StaticDecl) : KTm :=
  match datumValue P d.ty d.init with
  | .ok t => t
  | .error why => .unrepresented why

/-- The function that gives the place of a shared static names one, and has
its type (`static.shared`). -/
def sharedPlaceOk (P : Program) (sig : FnSig KTm KTy) : Bool :=
  match sig.intrinsic, sig.ret with
  | some (.mem (.sharedStatic x)), .places [(_, T)] =>
    P.statics.any fun d => d.name == x && d.shared && normTy P d.ty == normTy P T
  | some (.mem (.sharedStatic _)), _ => false
  | _, _ => true

def decls (P : Program) : Decls KTm KTy where
  sig
    | .fn f, _ => (P.sigs.lookup f).map (·.called)
    | .member I ts m idx, es => (memberSig P I ts m idx (es.take 1)).map (·.called)
  levelsOk L ps ts := levelsOk P L ps ts = true
  memberBounds L f := memberBounds P L f = true
  implements T b := meets P T b = true
  proves L e T b := (evidenceLevelsOk P L e && provesBound P e T b) = true
  copy T := isCopy P T = true
  plain T := isPlain P T = true
  anyType T := anyTypeOk P T = true
  droppable T := isDroppable P T = true
  fields := fieldsOf P
  dependedOn T f := dependedOnTy P T f = true
  destructible T m := canDestruct P T m = true
  linear T := isLinearStruct P T
  dropImpl T := hasDropImpl P T
  partsDiscard T := partsDiscard P T
  variants
    | .never => some []
    | .bool => some [("true", []), ("false", [])]
    | .named n ts _ es => do
      let e ← P.enums.find? (fun e => e.name == n && !e.union)
      e.variantsAt P (image P) (modelImage P) (modelFn P) ts es
    | _ => none
  union
    | .named n ts _ es => do
      let e ← P.enums.find? (fun e => e.name == n && e.union)
      e.variantsAt P (image P) (modelImage P) (modelFn P) ts es
    | _ => none
  statics x := (P.statics.find? fun d => d.name == x && !d.shared && !d.thread).map fun d =>
    (d.ty, if d.mutable then staticMutValue P d else staticValue P d)
  staticMut x := P.statics.any fun d => d.name == x && d.mutable
  scopeEnter := scopeMember P "enter"
  scopeExit := scopeMember P "exit"
  exitOf f k := scopeExitOf P f k
  usize := P.usize
  complete T := foreignValue P (P.structs.length + P.enums.length) T = true
  lendable T := foreignRight P T = true
  object T := foreignObject P T = true
  owner T := foreignPointer P T = true
  tagged T := foreignTagged P T = true
  erasable T := isPhantom P T = true
  sealedFrom T m := isSealedFrom P T m = true
  phantom T := isPhantom P T = true
  unsized := isUnsized P
  merged := mergedOf P
  sides := sidesOf P
  lentOnly T := isLentOnly P T = true
  classes q T := hasClasses P q T = true
  markedArgs := markedArgs P
  markedEvidence := markedEvidence P
  exact L T := hasExact P L T = true
  norm := normTy P

def targetTys (argsOf : String → List Ty → List Ty) (f : Target KTm KTy) : List Ty :=
  match f.callee with
  | .member _ args _ _ => f.types ++ args
  | .fn name => argsOf name f.types

/-- The types an operand writes: a function's type arguments. -/
def operandTys (argsOf : String → List Ty → List Ty) : Operand KTm KTy → List Ty
  | .offsetOf t _ => [t]
  | .fnAddr name ts _ => argsOf name ts
  | _ => []

def argsTys (argsOf : String → List Ty → List Ty) (args : List (Arg KTm KTy)) : List Ty :=
  args.flatMap fun | .val o => operandTys argsOf o | _ => []

def rvalTys (argsOf : String → List Ty → List Ty) : RVal KTm KTy → List Ty
  | .use o | .replace _ o => operandTys argsOf o
  | .call f args .. => targetTys argsOf f ++ argsTys argsOf args
  | .callPtr o args => operandTys argsOf o ++ argsTys argsOf args
  | .struct T fs _ => T :: fs.flatMap (operandTys argsOf ·.2)
  | .variant T _ os _ | .array T os => T :: os.flatMap (operandTys argsOf)
  | .tuple os T _ => T.toList ++ os.flatMap (operandTys argsOf)
  | .repeated o n => .const n :: operandTys argsOf o
  | .arrayMade f _ n => .const n :: targetTys argsOf f
  | .arrayConst f _ n => .const n :: targetTys argsOf f
  | .anyMk T Cs _ _ o => T :: Cs ++ operandTys argsOf o
  | .transport o T _ => T :: operandTys argsOf o
  | .term _ | .len _ => []

/-- Applications inside declarations and written types, including an
argument that never occurs in the fields of the resulting type. -/
partial def typeLevelsOk (P : Program) (L : List (String × KTy)) : Ty → Bool
  | .named n ts _ es =>
    let params := ((P.structs.find? (·.name == n)).map (·.typeParams)) <|>
      ((P.enums.find? (·.name == n)).map (·.typeParams))
    params.all (fun ps => levelsOk P L ps ts) && es.all (evidenceLevelsOk P L) &&
      ts.all (typeLevelsOk P L)
  | .assoc n _ ts _ es =>
    (P.traits.find? (·.name == n)).all (fun t => levelsOk P L t.lead ts) &&
      es.all (evidenceLevelsOk P L) && ts.all (typeLevelsOk P L)
  | .ptr t | .slice t | .array t _ => typeLevelsOk P L t
  | .tuple ts .. => ts.all (typeLevelsOk P L)
  | .fnPtr _ ts r | .externFn _ ts r => (r :: ts).all (typeLevelsOk P L)
  | .any bs _ body =>
    let under := P.inAny bs
    (bs.all fun b => b.1.all fun e => (e.2.1 ++ e.2.2.map Prod.snd).all (typeLevelsOk under L)) && typeLevelsOk under L body
  | _ => true

/-- The type parameters of the struct or enum `nm`. -/
def typeParamsOf (P : Program) (nm : String) : List TyParam :=
  match P.structs.find? (·.name == nm) with
  | some d => d.typeParams
  | none => ((P.enums.find? (·.name == nm)).map (·.typeParams)).getD []

/-- Each type argument in `T` has the classes its parameter asks for
(`core.check.instance`), and so has each that its evidence names
(`core.check.evidence`). The bounds are `boundsMetBy`'s. -/
partial def argumentClasses (P : Program) : Ty → Bool
  | .named n Ts _ es =>
    ((typeParamsOf P n).zip Ts).all (fun (q, T) => hasClasses P q T) &&
      es.all (evidenceClasses P) && Ts.all (argumentClasses P)
  | .assoc _ _ Ts _ es => es.all (evidenceClasses P) && Ts.all (argumentClasses P)
  | .ptr T | .static T | .slice T | .array T _ => argumentClasses P T
  | .tuple Ts _ => Ts.all (argumentClasses P)
  | .fnPtr _ Ts R | .externFn _ Ts R => (R :: Ts).all (argumentClasses P)
  | .any bs _ body =>
    let P := P.inAny bs
    (bs.all fun b => b.1.all fun e => (e.2.1 ++ e.2.2.map Prod.snd).all (argumentClasses P)) &&
      argumentClasses P body
  | _ => true

/-- The types that a statement itself writes, without those of the
statements in it. -/
def writtenTys (stmt : Stmt KTm KTy) : List Ty :=
  let all := fun (_ : String) (ts : List Ty) => ts
  match stmt with
  | .var _ t _ | .openAny _ t .. => [t]
  | .assign _ r _ => rvalTys all r
  | .holdCall _ f args .. => targetTys all f ++ argsTys all args
  | .enter _ f .. => targetTys all f
  | .ret o _ => operandTys all o
  | _ => []

def oracle (P : Program) : Oracle KTm KTy where
  proofType L
    | .ty A => accepted (check P L A (.ty (.sort 0)))
    | _ => false
  hasType L t A := accepted (check P L t A)
  conv L _ A B := accepted (convertible P L A B)
  same L a b := accepted (sameIn P L a b)
  convTy L _ T U := convTyIn P L T U
  levelsOk := levelsOk P
  writtenLevelsOk L stmt := (writtenTys stmt).all (typeLevelsOk P L)
  writtenClassesOk stmt := (writtenTys stmt).all (argumentClasses P)
  memberBounds := memberBounds P
  implements T b := meets P T b
  proves L e T b := evidenceLevelsOk P L e && provesBound P e T b
  copy := isCopy P
  plain := isPlain P
  anyType := anyTypeOk P
  droppable := isDroppable P
  dependedOn := dependedOnTy P
  destructible := canDestruct P
  linear := isLinearStruct P
  dropImpl := hasDropImpl P
  partsDiscard := partsDiscard P
  complete := foreignValue P (P.structs.length + P.enums.length)
  lendable := foreignRight P
  object := foreignObject P
  owner := foreignPointer P
  tagged := foreignTagged P
  erasable := isPhantom P
  sealedFrom := isSealedFrom P
  phantom := isPhantom P
  unsized := isUnsized P
  lentOnly := isLentOnly P
  classes := hasClasses P
  markedArgs := markedArgs P
  markedEvidence := markedEvidence P
  exact := hasExact P
  norm := normTy P
  holes := KTm.holes
  holesTy := KTy.holes
  fill σ t := t.fill σ
  fillTy σ A := A.fill σ
  hole? | .hole i => some i | _ => none
  var x := some (.var x)
  solve L A := (L.reverse.find? fun e => match e.2 with
    | .ty _ => accepted (convertible P L e.2 A)
    | _ => false).map fun e => .var e.1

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

/-- The const parameters a type mentions, as an argument or as the length
of an array. -/
partial def constParamsOf : Ty → List String
  | .const (.param a) => [a]
  | .array T n => constParamsOf (.const n) ++ constParamsOf T
  | .ptr T | .static T | .slice T => constParamsOf T
  | .tuple Ts .. | .named _ Ts _ _ | .assoc _ _ Ts _ _ => Ts.flatMap constParamsOf
  | .fnPtr _ Ts R | .externFn _ Ts R => (R :: Ts).flatMap constParamsOf
  | _ => []

/-- The type parameters a type mentions. -/
partial def tyParamsOf : Ty → List String
  | .param a => [a]
  | .ptr T | .static T | .slice T | .array T _ => tyParamsOf T
  | .tuple Ts .. | .named _ Ts _ _ | .assoc _ _ Ts _ _ => Ts.flatMap tyParamsOf
  | .fnPtr _ Ts R | .externFn _ Ts R => (R :: Ts).flatMap tyParamsOf
  | _ => []

/-- The parameters among `vars` a type mentions, once per occurrence, as
`tyParamsOf` does, and also in a logical type, where a parameter `a`
stands as its snapshot type `a`, its model type `a::model` or its model
function `a::model_of` (`core.check.impl.founded`). -/
partial def tyParamsIn (vars : List String) : Ty → List String
  | .param a => [a]
  | .ptr T | .static T | .slice T | .array T _ => tyParamsIn vars T
  | .tuple Ts .. | .named _ Ts _ _ | .assoc _ _ Ts _ _ => Ts.flatMap (tyParamsIn vars)
  | .fnPtr _ Ts R | .externFn _ Ts R => (R :: Ts).flatMap (tyParamsIn vars)
  | .logical A _ =>
    let xs := match A with
      | .ty t => t.vars
      | .snap s => s.vars
      | _ => []
    xs.filterMap fun x => vars.find? fun a => x == a || x == modelName a || x == modelFnName a
  | _ => []

/-- Whether the type parameter `x` stands in the type as a type, and not only
in a type of the logic, whose term may not depend on it: with
`ModelOf<S<T>> = Nat`, `T` can be `Tag<ModelOf<S<T>>>`. -/
partial def standsIn (x : String) : Ty → Bool
  | .param a | .const (.param a) => a == x
  | .ptr T | .static T | .slice T => standsIn x T
  | .array T n => standsIn x T || standsIn x (.const n)
  | .tuple Ts .. | .named _ Ts _ _ | .assoc _ _ Ts _ _ => Ts.any (standsIn x)
  | .fnPtr _ Ts R | .externFn _ Ts R => (R :: Ts).any (standsIn x)
  | _ => false

/-- What is known of the parameters where two heads are one type: `types` are
their most general types, and `logical` the pairs of types of the logic that
have to be one too. -/
structure Meet where
  types : List (String × Ty) := []
  logical : List (Ty × Ty) := []

mutual
/-- What makes two types equal, given `σ`: a most general substitution of
`vars` (first-order unification, with the occurs check), and the types of the
logic that have to be one, which `Program.logicalMeet` compares. `none` where
nothing does. -/
partial def unifyTy (vars : List String) (σ : Meet) (a b : Ty) : Option Meet :=
  let walk (T : Ty) : Ty := match T with
    | .param x | .const (.param x) => if vars.contains x then (σ.types.lookup x).getD T else T
    | _ => T
  match walk a, walk b with
  -- a const argument is a number or a const parameter (`gen.impl.const`)
  | p@(.param x), T | T, p@(.param x) | p@(.const (.param x)), T@(.const _)
  | T@(.const _), p@(.const (.param x)) =>
    if !vars.contains x || (σ.types.lookup x).isSome then
      if T == p then some σ else
      match T with
      | .param y | .const (.param y) =>
        if vars.contains y && (σ.types.lookup y).isNone then some { σ with types := σ.types ++ [(y, p)] } else none
      | _ => none
    else if T == p then some σ
    else
      let U := T.subst σ.types id id
      if standsIn x U then none
      -- only the term of a type of the logic can say more
      else if U.mentions x (·.anyVar (·.startsWith x)) (·.anyVar (·.startsWith x)) then some σ
      else some { σ with types := (σ.types.map fun (y, V) => (y, V.subst [(x, U)] id id)) ++ [(x, U)] }
  | .ptr p, .ptr T | .static p, .static T | .slice p, .slice T => unifyTy vars σ p T
  | .array p n, .array T m => do unifyTy vars (← unifyTy vars σ (.const n) (.const m)) p T
  | .tuple ps .., .tuple Ts .. => unifyTys vars σ ps Ts
  | .named n ps _ _, .named m Ts _ _ => if n == m then unifyTys vars σ ps Ts else none
  | .fnPtr ms ps r, .fnPtr ns Ts R => if ms == ns then unifyTys vars σ (r :: ps) (R :: Ts) else none
  | .externFn ms ps r, .externFn ns Ts R => if ms == ns then unifyTys vars σ (r :: ps) (R :: Ts) else none
  -- an associated type of a hidden type, compared as it is written: right as
  -- long as the body of an `Any` is normalized without its binders in scope,
  -- since a bound such as `S: Tr<Out = bool>` would give it a value there
  | .assoc I N ps _ _, .assoc J M Ts _ _ => if I == J && N == M then unifyTys vars σ ps Ts else none
  -- the names of the binders are no parameters, so they are one only as
  -- they are written
  | .any bs ls T, .any cs ms U =>
    let bounds (bs : List (List (String × List Ty × List (String × Ty)) × BinderMarks)) :=
      bs.map fun b => (b.1.map fun e => (e.1, e.2.1.length, e.2.2.map Prod.fst), b.2)
    let parts (bs : List (List (String × List Ty × List (String × Ty)) × BinderMarks)) :=
      bs.flatMap fun b => b.1.flatMap fun e => e.2.1 ++ e.2.2.map Prod.snd
    if bounds bs == bounds cs && ls.length == ms.length then
      unifyTys vars σ (parts bs ++ [T]) (parts cs ++ [U])
    else none
  | p@(.logical ..), T@(.logical ..) =>
    some (if p == T || σ.logical.contains (p, T) then σ else { σ with logical := σ.logical ++ [(p, T)] })
  | p, T => if p == T then some σ else none

partial def unifyTys (vars : List String) (σ : Meet) : List Ty → List Ty → Option Meet
  | [], [] => some σ
  | p :: ps, T :: Ts => do unifyTys vars (← unifyTy vars σ p T) ps Ts
  | _, _ => none
end

/-- What makes the normal forms (`normForm`) of two types of the logic one, as
`convTyIn` compares them. Nothing is known of `Snap` and `ModelOf` of a type
parameter or of an associated type: such a form can be any. -/
partial def unifyForms (vars : List String) (σ : Meet) : Form KTm KTy → Form KTm KTy → Option Meet
  | .snap p, .snap T | .model p, .model T | .self p, .self T =>
    if any p || any T then some σ else unifyTy vars σ p T
  | .parts fs, .parts gs => do
    guard (fs.length == gs.length)
    (fs.zip gs).foldlM (fun σ e => unifyForms vars σ e.1 e.2) σ
  | f, g => if f == g || open_ f || open_ g then some σ else none
where
  any : Ty → Bool
    | .param _ | .assoc .. => true
    | _ => false
  open_ : Form KTm KTy → Bool
    | .snap T | .model T | .self T => any T
    | _ => false

mutual
/-- Whether two terms can be one, given what their variables stand for: `none`
where they can't be. Types of different type constructors never are, nor are
two terms without variables that the kernel doesn't convert. Of a function
applied, a match and the like nothing is said. -/
partial def Program.termsMeet (P : Program) (known : List (String × KTm)) (a b : KTm) :
    Option (List (String × KTm)) :=
  let (a, b) := (plain a, plain b)
  if a == b then some known
  else if closed a && closed b then if P.differ a b then none else some known
  else match a, b with
  | .var x, t | t, .var x =>
    match known.lookup x with
    -- a variable for a variable: which of them is known is looked up once
    | some u => if u == .var x || t == .var x then some known else P.termsMeet (known.filter (·.1 != x)) u t |>.map ((x, u) :: ·)
    | none => some ((x, t) :: known)
  | .pi A B, .pi C D => do P.termsMeet (← P.termsMeet known A C) B D
  | .nat m, .nat n => if m == n then some known else none
  | _, _ =>
    match former a, former b with
    | some (n, as), some (m, bs) => if n == m then P.eachMeet known (as.zip bs) else none
    | _, _ => some known
where
  /-- A scalar's snapshot type is its type. -/
  plain : KTm → KTm
    | .shapeTy (.scalar A) | .shapeTy (.proof A) => plain A
    | t => t
  closed (t : KTm) : Bool := t.vars.isEmpty && !t.loose 0
  /-- The type constructor a type is made by, and what it is applied to. -/
  former (t : KTm) : Option (String × List KTm) :=
    match t, spine t [] with
    | .sort _, _ => some ("Sort", [])
    | .pi .., _ => some ("->", [])
    | .shapeTy (.named n as), _ => (P.snaps.find? (·.name == n)).map fun d => (d.type, as.toList)
    | _, (.const n _, as) =>
      if typeFormers.contains n || P.inductives.any (·.name == n) then some (n, as) else none
    | _, _ => none
  spine : KTm → List KTm → KTm × List KTm
    | .app f a, args => spine f (a :: args)
    | t, args => (t, args)
  typeFormers : List String :=
    ["Nat", "Int", "Bool", "PUnit", "True", "False", "And", "Or", "Eq", "Nat.le", "PSigma"]

partial def Program.eachMeet (P : Program) (known : List (String × KTm)) (ts : List (KTm × KTm)) :
    Option (List (String × KTm)) :=
  ts.foldlM (fun known e => P.termsMeet known e.1 e.2) known

/-- The kernel takes both types, which have no variables, and doesn't convert
one to the other. -/
partial def Program.differ (P : Program) (a b : KTm) : Bool :=
  let P := { P with scope := [] }
  let one (a b : KTm) := accepted (convertible P [] (.ty a) (.ty b))
  !one a b && one a a && one b b
end

/-- The types of the logic that `σ` lists can be one, pair by pair and all
together (`core.type.logical`). A pair is compared at the types that `σ` gives
the parameters, normalized; comparing it can fix more of them, which is done
until nothing is new. Where nothing shows that two can't be one, they can. -/
partial def Program.logicalMeet (P : Program) (vars : List String) (σ : Meet) : Bool :=
  let at' (T : Ty) : Ty := normTy P (P.substTyEv σ.types (bindingTerms P σ.types [] P.scope [] [T]) [] P.scope T)
  let pairs := σ.logical.map fun (A, B) => (at' A, at' B)
  let forms := pairs.foldlM (init := σ) fun σ e => match e with
    | (.logical _ f, .logical _ g) => unifyForms vars σ f g
    | _ => some σ
  match forms with
  | none => false
  | some τ =>
    if τ.types.length != σ.types.length || τ.logical.length != σ.logical.length then P.logicalMeet vars τ
    else (P.eachMeet [] (pairs.filterMap fun
      | (.logical A _, .logical B _) => some (A.asType, B.asType)
      | _ => none)).isSome

/-- A common suffix keeps distinct right-hand names distinct. When a
left-hand name already ends in a prime, make the suffix longer than
every left-hand name. -/
-- spec: core.check.trait
def overlapSuffix (left : List String) : String :=
  if left.any (fun n => n.endsWith '\'') then
    let longest := left.foldr (fun n bound => max n.length bound) 0
    String.ofList (List.replicate (longest + 1) '\'')
  else "'"

/-- An implementation's head with its parameters, and the logical variables
that stand for them, renamed by `suffix`. -/
def Impl.renamed (i : Impl) (suffix : String) : Impl :=
  let ren := i.typeParams.map fun q => (q.name, { q with name := q.name ++ suffix }.arg)
  let terms := paramRenaming ren
  let ofVars (xs : List String) := xs.map fun x => (x, (terms.lookup x).getD (.var (x ++ suffix)))
  let at' (T : Ty) : Ty := T.subst ren (fun t => t.subst (ofVars t.vars)) (fun A => A.subst (ofVars A.vars))
  { i with typeParams := i.typeParams.map fun q => { q with name := q.name ++ suffix, bounds := [] }
           ty := at' i.ty, args := i.args.map at' }

/-- Two implementations of one trait could apply to one type: some types for
their parameters, with those of each renamed apart, make their heads one type
as types are compared (`convTyIn`). The heads are normal (`normTy`). -/
def Impl.overlaps (P : Program) (i j : Impl) : Bool :=
  i.trait == j.trait &&
    let j := j.renamed (overlapSuffix (i.typeParams.map (·.name)))
    let params := i.typeParams.map ({ · with bounds := [] }) ++ j.typeParams
    let vars := params.map (·.name)
    (unifyTys vars {} (i.ty :: i.args) (j.ty :: j.args)).any ({ P with scope := params }.logicalMeet vars)

/-- Which of a signature's type parameters, generic parameters and `gives`
entries are `Closed`, in order, after the first `types` type parameters and
`generic` generic parameters. A call through a trait checks the marks of the
member, not those of the function it runs. -/
def closedMarks (s : FnSig KTm KTy) (types generic : Nat := 0) : List Bool :=
  ((s.typeParams.drop types).map (·.name) ++ (s.generic.drop generic ++ s.gives).map (·.1)).map
    s.closed.contains

/-- Two bounds are the same up to conversion of their types and indices. -/
def sameBound (P : Program) (L : List (String × KTy)) (b c : Bound) : Bool :=
  let all {α : Type} (same : α → α → Bool) (xs ys : List α) :=
    xs.length == ys.length && (xs.zip ys).all fun (x, y) => same x y
  b.trait == c.trait && all (convTyIn P L) b.args c.args &&
    all (fun x y => accepted (sameIn P L x y)) b.indices c.indices &&
    b.bindings.length == c.bindings.length && b.bindings.all fun (n, T) =>
      c.bindings.any fun (m, U) => n == m && convTyIn P L T U

/-- Every type that has the classes of `r` has those of `q`. -/
def asksNoMore (q r : TyParam) : Bool :=
  (!q.copy || r.copy) && (!q.phantom || r.phantom) &&
    (q.maybeLinear || !r.maybeLinear) && (q.maybeLocal || !r.maybeLocal) &&
    (q.maybeForeign || !r.maybeForeign) && (q.anyLevel || !r.anyLevel)

/-- A signature's logical entries match another's (`core.check.trait`): the
type parameters by what they ask of their arguments, and the generic
parameters, the `needs` entries and the `gives` entries pairwise,
each kernel-convertible to the other's under what comes before it in `sig`.
A `needs` entry sees the generic parameters, the parameters' snapshots and
the earlier entries; a `gives` entry also sees the result's snapshot, the
final contents of the `&mut` parameters and the earlier `gives` entries.
So an implementation may write its contract with logic fns unfolded
(`gen.trait.contract.restate`). -/
def entriesConvert (P : Program) (sig other : FnSig KTm KTy)
    (lead : List (String × KTy) := []) : Bool := Id.run do
  let K := logic P
  let conv (L : List (String × KTy)) (A B : KTy) := accepted (convertible P L A B)
  unless sig.generic.length == other.generic.length && sig.needs.length == other.needs.length
      && sig.gives.length == other.gives.length do
    return false
  unless closedMarks sig == closedMarks other do return false
  -- `lead`: an implementation's indices, in scope
  let mut L : List (String × KTy) := lead
  -- Compare in the implementation's context. Each entry binds only
  -- subsequent entries. Renaming must be simultaneous even for a swap.
  let mut rename : List (String × KTm) := []
  for (g, h) in sig.generic.zip other.generic do
    unless conv L g.2 (h.2.subst rename) do return false
    L := L ++ [g]
    rename := (h.1, .var g.1) :: rename
  -- What meets the bounds of a call is passed by position, so the bounds are
  -- the same in the same order. The member fixes the type of a hidden
  -- parameter, which comes last: a function that needs nothing of it leaves
  -- out what the member asks, there and in each later one.
  let mut leftOut := false
  -- Equal under what the member asks: under the function's own bounds, a
  -- binding would prove itself.
  let member := (sig.typeParams.zip other.typeParams).map fun (q, r) =>
    { r with name := q.name, bounds := r.bounds.map (Bound.substAt · [] rename) }
  let asked := { P with
    scope := P.scope.take (P.scope.length - sig.typeParams.length) ++ member }
  for (q, r) in sig.typeParams.zip other.typeParams do
    let fixed := r.name.startsWith "$where"
    leftOut := leftOut || (fixed && q.bounds.isEmpty && !r.bounds.isEmpty)
    let bounds :=
      if leftOut then q.bounds.isEmpty
      else q.bounds.length == r.bounds.length &&
        -- a bound may name the logical parameters
        (q.bounds.zip r.bounds).all fun (b, c) => sameBound asked L b (Bound.substAt c [] rename)
    unless bounds && asksNoMore q r && (fixed || asksNoMore r q) do return false
  -- a parameter's type and the result's are compared up to conversion of
  -- their logical parts, under the entries before them (`Logic.convTy`)
  let ty (T : Ty) (rename : List (String × KTm)) : Ty := T.subst [] (·.subst rename) (·.subst rename)
  for (q, r) in sig.params.zip other.params do
    unless q.2.1 == r.2.1 && convTyIn P L q.2.2 (ty r.2.2 rename) do return false
    L := L ++ [(q.1, K.snap q.2.2)]
    rename := (r.1, .var q.1) :: rename
  for (n, m) in sig.needs.zip other.needs do
    unless conv L n.ty (m.ty.subst rename) do return false
    L := L ++ [(n.name, n.ty)]
    rename := (m.name, .var n.name) :: rename
  -- the result's type also names the logical results, the first `gives`
  let results := (sig.gives.take sig.results).zip other.gives
  let under := L ++ results.map (·.1)
  let named := (results.map fun (g, h) => (h.1, .var g.1)).reverse ++ rename
  match sig.ret, other.ret with
  | .owned T, .owned U =>
    unless convTyIn P under T (ty U named) do return false
    L := L ++ [(sig.result, K.snap T)]
    rename := (other.result, .var sig.result) :: rename
  | .places cs, .places ds =>
    unless cs.length == ds.length &&
        (cs.zip ds).all (fun e => e.1.1 == e.2.1 && convTyIn P under e.1.2 (ty e.2.2 named)) do
      return false
  | _, _ => return false
  for (q, r) in sig.params.zip other.params do
    if q.2.1 == .mut then
      L := L ++ [(finalName q.1, K.snap q.2.2)]
      rename := (finalName r.1, .var (finalName q.1)) :: rename
  for (g, h) in sig.gives.zip other.gives do
    unless conv L g.2 (h.2.subst rename) do return false
    L := L ++ [g]
    rename := (h.1, .var g.1) :: rename
  return true

/-! ## Termination by form (RFC 0044) and finite types (RFC 0045) -/

/-- The size of a type (`core.check.impl.founded`): each name and type
parameter written in it, each occurrence counted; pointers, arrays,
slices, tuples and function types count as names; indices and const
arguments count nothing. A logical type counts the constants its term
writes and the type parameters among `vars` it names (`tyParamsIn`), each
occurrence counted. -/
partial def tySize (vars : List String) : Ty → Nat
  | .ptr T | .static T | .slice T | .array T _ => 1 + tySize vars T
  | .tuple Ts .. | .named _ Ts _ _ | .assoc _ _ Ts _ _ => 1 + (Ts.map (tySize vars)).sum
  | .fnPtr _ Ts R | .externFn _ Ts R => 1 + ((R :: Ts).map (tySize vars)).sum
  | T@(.logical A _) =>
    let consts := match A with
      | .ty t => t.constCount
      | .snap s => s.constCount
      | _ => 0
    consts + (tyParamsIn vars T).length
  | .const _ => 0
  | _ => 1

/-- `goal` is smaller (`strict`) or not larger than `head`: its size is
less (not more), and no type parameter occurs in it more often. -/
def sizedBelow (vars : List String) (strict : Bool) (goal head : List Ty) : Bool :=
  let size (Ts : List Ty) := (Ts.map (tySize vars)).sum
  let occ (Ts : List Ty) (a : String) := ((Ts.flatMap (tyParamsIn vars)).filter (· == a)).length
  (if strict then size goal < size head else size goal ≤ size head) &&
    (goal.flatMap (tyParamsIn vars)).all fun a => occ goal a ≤ occ head a

/-- A goal `X, B..` is below the head `H, A..`: `X` is smaller than `H`, or
not larger and the whole goal smaller (`core.check.impl.founded`). -/
def goalBelow (vars : List String) (goal head : List Ty) : Bool :=
  match goal, head with
  | X :: _, H :: _ =>
    sizedBelow vars true [X] [H] || (sizedBelow vars false [X] [H] && sizedBelow vars true goal head)
  | _, _ => false

/-- The goals (receiver first) of the projections a type names, outermost,
wherever in it they stand. An opened binder’s own bound is opaque. A named
implementation on that binder still contributes a step. -/
partial def assocGoals : Ty → List (String × List Ty)
  | .assoc I _ Ts _ es =>
    if Ts.head?.any hidden && !es.any (fun e => e matches .impl ..) then
      Ts.tail.flatMap assocGoals
    else [(I, Ts)]
  | .ptr T | .static T | .slice T | .array T _ => assocGoals T
  | .tuple Ts .. | .named _ Ts _ _ => Ts.flatMap assocGoals
  | .fnPtr _ Ts R | .externFn _ Ts R => (R :: Ts).flatMap assocGoals
  | .any bs _ body =>
    (bs.flatMap fun b => b.1.flatMap fun e => (e.2.1 ++ e.2.2.map Prod.snd).flatMap assocGoals) ++ assocGoals body
  | .logical _ f => inForm f
  | .int .. | .bool | .char | .float _ | .str | .never | .param _ | .const _ => []
where
  hidden (T : Ty) : Bool := isAbstract T && match T with
    | .param a | .assoc _ _ (.param a :: _) _ _ => (anyBinderDepth? a).isSome
    | _ => false
  inForm : Form KTm KTy → List (String × List Ty)
    | .plain => []
    | .snap T | .model T | .self T => assocGoals T
    | .parts fs => fs.flatMap inForm

def namesAssoc (T : Ty) : Bool := !(assocGoals T).isEmpty

/-- The type parameters of an implementation that only a binding fixes, `X`
in `a: Source<Item = X>`: found in rounds, from those its type and arguments
name, each by a bound whose own parameters are known. -/
def Impl.fixedParams (i : Impl) : List String := Id.run do
  let vars := (i.typeParams.filter (!·.const)).map (·.name)
  let mut known := (i.ty :: i.args).flatMap (tyParamsIn vars)
  let mut fixed := []
  for _ in vars do
    let round := (i.typeParams.filter fun q => known.contains q.name).flatMap fun q =>
      (q.bounds.filter fun b => (b.args.flatMap (tyParamsIn vars)).all known.contains).flatMap fun b =>
        b.bindings.filterMap fun (_, u) => match u with
          | .param a => if known.contains a then none else some a
          | _ => none
    known := known ++ round
    fixed := fixed ++ round
  return fixed

/-- Requirement evidence includes every nested premise, regardless of the
types it substitutes. In particular an impl cannot justify its own law
through a sequence of other implementations. -/
private partial def dependencies : Ev → List String
  | .bound .. => []
  | .impl m _ _ rs => m :: rs.flatMap dependencies

private def Program.requirementsGrounded (P : Program) : Bool :=
  let edges := P.impls.flatMap fun i =>
    -- Naming the impl itself as the root of a different trait's proof
    -- is malformed evidence. Preserve the specific error in implOk.
    let supers := i.supers.filter fun e => match e with
      | .impl m .. => m != i.name
      | _ => true
    ((supers ++ i.argumentEvidence).flatMap dependencies).map fun name =>
      Blanket.Edge.mk i.name name true
  Blanket.accepts edges

/-- A non-decreasing receiver contributes an edge even for an ordinary
implementation. Only a blanket on the very same parameter can mark it. -/
private def searchStep (vars : List String) (head goal : List Ty)
    (src dst : String) (edges : List Blanket.Edge) : Option (List Blanket.Edge) := do
  let x :: _ := goal | none
  let h :: _ := head | none
  if sizedBelow vars true [x] [h] then return edges
  let marked := !goalBelow vars goal head
  guard (!marked || ((h matches .param _) && x == h))
  return ⟨src, dst, marked⟩ :: edges

/-- RFCs 0044, 0099 and 0244. Projected bounds are justified by finite
evidence. Plain bounds and associated definitions share one rank check. -/
def Program.foundedOk (P : Program) : Chk Unit := do
  let mut edges := P.traits.flatMap fun t =>
    (t.supers ++ t.paramDecls.flatMap (·.bounds)).map fun b =>
      Blanket.Edge.mk t.name b.trait false
  for i in P.impls do
    let head := i.ty :: i.args
    -- the error is the implementation's first member's, as the trait
    -- checks name it (`CoreError.orDecl`)
    let owner := (i.members.head?.map (·.2)).getD i.trait
    let bad (rule detail : String) : Chk Unit :=
      throw ((err rule s!"the implementation of {i.trait}: {detail}").orDecl owner)
    if (i.ty matches .param _) && (P.dropTrait.any (·.name == i.trait) ||
        P.scopeTrait == some i.trait || P.scopeTraitMut == some i.trait ||
        i.trait == "Typed") then
      bad "core.check.trait" "a blanket overlaps a compiler-supplied implementation"
    if head.any namesAssoc then
      bad "core.check.impl.founded" "its type or arguments name an associated type"
    let vars := (i.typeParams.filter (!·.const)).map (·.name)
    let fixed := i.fixedParams
    let known := head.flatMap (tyParamsIn vars) ++ fixed
    let constInHead := head.flatMap constParamsOf
    for q in i.typeParams do
      for b in q.bounds do
        let goal := (CTy.param q.name : Ty) :: b.args
        let named := goal.flatMap (tyParamsIn vars)
        unless named.all known.contains && (goal.flatMap constParamsOf).all constInHead.contains do
          bad "core.check.impl.founded" s!"the bound {q.name}: {b.trait} names a parameter not in its type or arguments"
        unless b.args.any namesAssoc || named.any fixed.contains do
          match searchStep vars head goal i.trait b.trait edges with
          | some next => edges := next
          | none => bad "core.check.impl.founded" s!"the bound {q.name}: {b.trait} is not below the implemented type"
        -- a binding `N = U` names no associated type, and only parameters
        -- of the head or that a binding fixes
        for (n, u) in b.bindings do
          if namesAssoc u then
            bad "core.check.impl.founded" s!"the binding {n} of {q.name}: {b.trait} names an associated type"
          unless (tyParamsIn vars u).all known.contains && (constParamsOf u).all constInHead.contains do
            bad "core.check.impl.founded" s!"the binding {n} of {q.name}: {b.trait} names a parameter not in its type or arguments"
    for (N, T) in i.assocTys do
      for (dst, g) in assocGoals T do
        if g.any namesAssoc || (g.flatMap (tyParamsIn vars)).any fixed.contains then
          bad "core.check.impl.founded.assoc" s!"{N} names an associated type of an associated type"
        match searchStep vars head g i.trait dst edges with
        | some next => edges := next
        | none => bad "core.check.impl.founded.assoc" s!"{N} names an associated type of a type not below the implemented type"
  unless Blanket.accepts edges do
    throw (err "core.check.impl.founded" "a blanket step lies on a cycle of trait requirements")
  unless P.requirementsGrounded do
    throw (err "core.check.trait.acyclic" "an implementation supplies its own requirement")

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
    unless t.paramDecls.isEmpty || t.paramDecls.map (·.name) == t.params do
      throw (err "core.check.trait" s!"inconsistent parameter declarations in {t.name}")
    unless t.markedAssocs.all (t.assocs.contains ·) &&
        t.markedParams.all (("Self" :: t.params).contains ·) do
      throw (err "core.level" s!"unknown type marked in {t.name}")
    unless t.lentAssocs.all (t.assocs.contains ·) do
      throw { decl := t.name, rule := "core.check.trait", detail := "an associated type lent by a member is not the trait's" }
    unless t.maybeLinearAssocs.all (t.assocs.contains ·) do
      throw (err "core.check.trait" s!"unknown associated type marked ?Discard in {t.name}")
    unless t.maybeLocalAssocs.all (t.assocs.contains ·) do
      throw (err "core.check.trait" s!"unknown associated type marked ?Send in {t.name}")
    unless (t.maybeLinearParams ++ t.maybeLocalParams).all (t.params.contains ·) do
      throw (err "core.check.trait" s!"unknown type parameter marked in {t.name}")
    unless t.copyAssocs.all (t.assocs.contains ·) do
      throw (err "core.check.trait" s!"unknown associated type marked Copy in {t.name}")
    for (m, f) in t.defaults do
      (do
        let some msig := t.members.lookup m
          | throw (err "core.check.trait" s!"{t.name} has a default for {m}, which is not a member")
        let some fs := P.sigs.lookup f
          | throw (err "core.check.trait" s!"no function {f}")
        let lead := t.lead
        -- a call checks the member's marks of `Self`, the trait's parameters
        -- and its indices, not those of its default
        unless (lead.map TyParam.name ++ t.indices.map Prod.fst).all
            (fun x => !fs.closed.contains x || msig.closed.contains x) do
          throw (err "core.any.witness" s!"{f} bounds a parameter Closed, which {t.name}::{m} does not")
        let key (q : TyParam) := (q.name, q.const, q.anyLevel, q.bounds, q.maybeLinear, q.maybeLocal, q.copy, q.literal, q.phantom, q.maybeForeign)
        let base (q : TyParam) (r : TyParam) :=
          key { r with bounds := q.bounds, maybeLinear := q.maybeLinear, maybeLocal := q.maybeLocal, copy := q.copy, literal := q.literal } == key q &&
          -- a default may ask more classes than the trait, as `where Self:
          -- Discard` does: a call of it gives them (`memberBounds`)
          (r.maybeLinear || !q.maybeLinear) && (r.maybeLocal || !q.maybeLocal) && (q.copy || !r.copy) && (q.literal || !r.literal) &&
          -- the trait's own bounds first: a call's evidence gives them first
          (q.bounds.take r.bounds.length).map ({ · with bindings := [] }) == r.bounds
        unless (fs.typeParams.zip lead).all (fun (q,r) => base q r)
            && (fs.typeParams.drop lead.length).map key == msig.typeParams.map key
            && fs.typeParams.length == lead.length + msig.typeParams.length
            && fs.generic.take t.indices.length == t.indices
            && fs.generic.length == t.indices.length + msig.generic.length
            && closedMarks fs lead.length t.indices.length == closedMarks msig
            && fs.params.map (fun q => (q.2.1, normTy P q.2.2)) == msig.params.map (fun q => (q.2.1, normTy P q.2.2))
            && (match fs.ret, msig.ret with
                | .owned a, .owned b => normTy P a == normTy P b
                | .places a, .places b =>
                  a.map (fun (m,t) => (m, normTy P t)) == b.map (fun (m,t) => (m, normTy P t))
                | _, _ => false)
            && fs.erased == msig.erased do
          throw (err "core.check.trait" s!"{f} does not have the signature of {t.name}::{m} over Self")
        : Chk Unit).mapError (·.orDecl f)
  for t in P.traits do
    (do
      for (N, b) in t.assocBounds do
        unless t.assocs.contains N && P.traits.any (fun j =>
            j.name == b.trait && j.params.length == b.args.length && j.indices.length == b.indices.length) do
          throw (err "core.check.trait" s!"invalid bound {b.trait} on {t.name}::{N}")
      for S in t.supers do
        unless P.traits.any (·.name == S.trait) do
          throw (err "core.check.trait" s!"no trait {S.trait}, a supertrait of {t.name}")
      -- the dictionaries its interface takes are of its supertraits
      let closure := t.supers.flatMap fun S => P.boundClosure S.trait
      for S in t.superDicts do
        unless closure.contains S.trait do
          throw (err "core.check.trait" s!"{t.name}'s interface takes a dictionary of {S.trait}, which is not its supertrait")
      : Chk Unit).mapError (·.orDecl t.name)
  -- heads are compared as types are, after normalization
  let heads := P.impls.map fun i =>
    let norm := normTy { P with scope := i.typeParams }
    { i with ty := norm i.ty, args := i.args.map norm }
  for (i, normal) in P.impls.zip heads do
    let owner := (i.members.head?.map (·.2)).getD i.trait
    (do
      let some t := P.traits.find? (·.name == i.trait)
        | throw (err "core.check.trait" s!"no trait {i.trait}")
      let vars := i.typeParams.map (·.name)
      let head := i.ty :: i.args
      let headScope := { P with scope := i.typeParams }
      unless levelsOk headScope i.indices t.lead head do
        throw (err "core.level.check" "the implementation has an argument of the wrong level")
      for (n, U) in i.assocTys do
        unless assocLevelOk headScope i.indices t n U do
          throw (err "core.level.check" "the associated type has the wrong level")
      unless i.typeParams.all fun q =>
          (head.flatMap (if q.const then constParamsOf else tyParamsIn vars)).contains q.name ||
            (!q.const && i.fixedParams.contains q.name) do
        throw (err "core.check.trait" s!"a parameter of an implementation of {i.trait} is not in its type or arguments")
      if i.traitIndices.length != t.indices.length then
        throw (err "core.check.trait" s!"the implementation of {i.trait} gives the wrong number of indices")
      -- each index is fixed where the head stands (`implIndices`)
      let positions : List KTm :=
        (i.ty :: i.args).flatMap fun (p : Ty) => (indexPairs p p).map Prod.fst
      let byTypes := (i.indices.map Prod.fst).filter fun x => positions.contains (.var x)
      unless i.indices.all fun (e : String × KTy) =>
          byTypes.contains e.1 || i.traitIndices.contains (.var e.1) do
        throw (err "core.check.trait" s!"an index of an implementation of {i.trait} is not an index of its type, arguments or trait")
      -- One witness serves every index of the trait: a logical member takes
      -- them as its own first arguments. So it names no index that only the
      -- trait's indices fix (`evDict`).
      if i.witness.anyVar (fun v => i.indices.any (·.1 == v) && !byTypes.contains v) then
        throw (err "core.check.trait" s!"the witness of the implementation of {i.trait} mentions an index only the trait's indices fix; a logical member takes the trait's indices as its own first arguments")
      if (heads.filter fun j => j.overlaps P normal).length != 1 then
        throw (err "core.check.trait" s!"two implementations of {i.trait} for one type")
      -- Every supertrait is implemented for the type, under the
      -- implementation's own parameters and bounds.
      -- Its evidence proves each supertrait at its head, under its own
      -- parameters and bounds (`core.check.evidence`).
      if i.supers.length != t.supers.length then
        throw (err "core.check.evidence" s!"the implementation of {i.trait} gives the wrong number of pieces of supertrait evidence")
      for (S, e) in t.supers.zip i.supers do
        -- the receiver's logical variables become the implementation's
        -- type's: a binding may name its snapshot type (`core.ty.assoc`)
        let types := ("Self", i.ty) :: t.params.zip i.args
        let under := { P with scope := i.typeParams }
        let σ := typeModelTerms under (image under) types []
        let ι : List (String × KTm) := (t.indices.map Prod.fst).zip i.traitIndices
        -- `Self` meets the trait by this implementation, so an associated
        -- type of a trait above it is the one this evidence leads to
        let evs := [("Self", [i.selfEv])]
        let at' (U : Ty) := under.substTyEv types
          (bindingTerms under types ι t.lead evs [U]) evs t.lead U
        let S : Bound := { S with
          args := S.args.map at'
          indices := S.indices.map (KTm.subst ι ∘ KTm.subst σ)
          bindings := S.bindings.map fun (n, T) => (n, at' T) }
        unless provesBound under e i.ty S do
          throw (err "core.check.evidence" s!"the evidence of the implementation of {i.trait} does not prove its supertrait {S.trait}")
      if i.args.length != t.params.length then
        throw (err "core.check.trait" s!"the implementation of {i.trait} gives the wrong number of arguments")
      for (q, u) in t.lead.zip (i.ty :: i.args) do
        unless hasClasses { P with scope := i.typeParams } q u do
          throw (err "core.check.trait" s!"the implementation of {i.trait} is for a type that lacks a class {q.name} asks for")
      let head := ("Self", i.ty) :: t.params.zip i.args
      let under := { P with scope := i.typeParams }
      let indices := (t.indices.map Prod.fst).zip i.traitIndices
      let terms := indices ++ typeModelTerms under (image under) head []
      let obligations := (t.paramDecls.zip i.args).flatMap fun (q, a) =>
        q.bounds.map fun b => (a, Bound.substAt b head terms)
      unless obligations.length == i.argumentEvidence.length do
        throw (err "core.check.evidence" s!"wrong number of argument witnesses for {i.trait}")
      for ((a, b), e) in obligations.zip i.argumentEvidence do
        unless provesBound under e a b do
          throw (err "core.check.evidence" s!"unproved argument bound of {i.trait}")
      for N in t.assocs do
        let some value := i.assocTys.lookup N
          | throw (err "core.check.trait" s!"the implementation of {i.trait} gives no type {N}")
        unless t.lentAssocs.contains N || !isLentOnly { P with scope := i.typeParams } value do
          throw { decl := i.name, rule := "core.check.merged", detail := s!"the associated type {N} is only lent, and the trait does not declare it so" }
        unless t.maybeLinearAssocs.contains N || isDiscardF { P with scope := i.typeParams } 64 value do
          throw (err "core.check.trait" s!"the associated type {i.trait}::{N} requires Discard")
        unless t.maybeLocalAssocs.contains N || isSend { P with scope := i.typeParams } value do
          throw (err "core.check.trait" s!"the associated type {i.trait}::{N} requires Send")
        unless !t.copyAssocs.contains N || isCopyF { P with scope := i.typeParams } 64 value do
          throw (err "core.check.trait" s!"the associated type {i.trait}::{N} requires Copy")
        let under := { P with scope := i.typeParams }
        let reqs := assocRequirements under t N i.ty i.args i.traitIndices
          (((i.assocBinders.lookup N).getD []).map .var)
        let evs := (i.assocEvidence.lookup N).getD []
        if evs.length != reqs.length then
          throw (err "core.check.evidence" s!"the implementation of {i.trait} gives the wrong number of pieces of evidence for {N}")
        for (b, e) in reqs.zip evs do
          unless provesBound under e value b do
            throw (err "core.check.evidence" s!"the associated type {i.trait}::{N} requires {b.trait}, which its evidence does not prove")
      -- `core.any.witness`: the parameters that the implementations above
      -- bound `Closed` are given only what this one bounds `Closed`
      let unmarked := (i.typeParams.map TyParam.name ++ i.indices.map Prod.fst).filter
        (!i.closed.contains ·)
      for e in i.supers ++ i.argumentEvidence ++ i.assocEvidence.flatMap Prod.snd do
        let (types, terms) := markedEvidence under e
        unless unmarked.all fun x =>
            types.all (fun T => !T.mentions x (·.anyVar (· == x)) (·.anyVar (· == x))) &&
              terms.all fun t => !t.anyVar (· == x) do
          throw (err "core.any.witness"
            s!"an implementation that {i.name} uses bounds a parameter Closed, which it does not")
      -- The witness has the trait's interface type at the implementation's
      -- receiver, arguments and associated types, under its parameters and
      -- indices.
      let under := { P with scope := i.typeParams }
      -- each supertrait dictionary the interface takes is the one its
      -- evidence gives, followed from the trait's own supertraits
      let dicts ← (t.superDictsAt i.ty i.args).mapM fun S =>
        let w := do
          let (_, j :: rest) ← P.pathTo i.ty [{ trait := t.name, args := i.args }] (Bound.isAt S.trait S.args) | none
          let e ← i.supers[j]?
          let e ← rest.foldlM P.followEv e
          evDict under (typeVarTerms under (image under)) e
        match w with
        | some w => pure w
        | none => throw (err "core.check.evidence" s!"the implementation of {i.trait} has no evidence for its supertrait {S.trait}")
      -- an associated type with logical parameters is a function of them
      let assocModel (N : String) : KTm :=
        let T := (i.assocTys.lookup N).getD .never
        let As := (under.assocIndexTys t N i.ty i.args i.selfEv).map (modelImage under)
        let bs := (i.assocBinders.lookup N).getD []
        let σ := bs.zipIdx.map fun (b, j) => (b, KTm.bound (bs.length - 1 - j))
        As.foldr (fun A body => .lam A body) (modelImage under (T.subst [] (KTm.subst σ) (KTy.subst σ)))
      let A := under.interfaceAt t (modelImage under i.ty) (i.args.map (modelImage under))
        (t.assocs.map assocModel) dicts
      unless accepted (check under (scopeContext under ++ i.indices) i.witness (.ty A)) do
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
          let key (q : TyParam) := (q.name, q.const, q.anyLevel, q.bounds, q.maybeLinear, q.maybeLocal, q.copy, q.literal, q.maybeForeign)
          unless (fs.typeParams.take vars.length).map key == i.typeParams.map key
              && fs.generic.take i.indices.length == i.indices do
            throw (err "core.check.trait" s!"{f} does not take the parameters of its implementation first")
          -- a call through the trait checks the implementation's marks, not
          -- those of the function that it runs
          unless (vars ++ i.indices.map Prod.fst).all
              (fun x => !fs.closed.contains x || i.closed.contains x) do
            throw (err "core.any.witness"
              s!"{f} bounds a parameter Closed, which its implementation does not")
          let fs := { fs with typeParams := fs.typeParams.drop vars.length
                              generic := fs.generic.drop i.indices.length }
          if fs.typeParams.any (·.anyLevel) then
            throw (err "core.level" "a member cannot introduce a level parameter")
          -- Substitution selects conditional witnesses under the implementation's bounds.
          let Pi := { P with scope := i.typeParams ++ fs.typeParams }
          -- The member's own type parameters are compared by position: the
          -- function may name them differently.
          -- `Self` meets the trait by this implementation, at its own
          -- parameters; the member's own parameters by their bounds
          -- (`core.check.evidence`). A parameter the default fixes to an
          -- associated type of an earlier one is that associated type.
          let ownEv : List (String × List Ev) := (msig.typeParams.zip fs.typeParams).map fun (u, v) =>
            (u.name, v.bounds.zipIdx.map fun (_, k) => .bound (.param v.name) k [])
          let evs := ("Self", [i.selfEv]) :: (evidenceFor t.paramDecls i.argumentEvidence ++ ownEv)
          let mut types := ("Self", i.ty) :: t.params.zip i.args
          let ps := ((t.defaults.lookup m).bind (fun g => P.sigs.lookup g)).map (·.typeParams) |>.getD []
          let given := (i.memberEvidence.lookup m).getD []
          for (u, v) in msig.typeParams.zip fs.typeParams do
            let mut value : Ty := v.arg
            if u.name.startsWith "$where" then
              for q in ps do
                let some recv := types.lookup q.name | continue
                for (b, k) in q.bounds.zipIdx do
                  for (name, ty) in b.bindings do
                    if ty == .param u.name then
                      let args := b.args.map (·.subst types id id)
                      let own := (evs.lookup q.name).bind (·[k]?)
                      if own.isNone then
                        if let some e := given.lookup u.name then
                          unless provesBound Pi e (normTy Pi recv) { trait := b.trait, args } do
                            throw (err "core.check.evidence" s!"the evidence of {f} for a projection does not prove {b.trait}")
                      value := .assoc b.trait name (recv :: args) []
                        (own <|> given.lookup u.name).toList
            types := types ++ [(u.name, value)]
          -- The member as it declares itself: under the function's bounds a
          -- binding of the member would take the value the function gives it.
          let asked := (msig.typeParams.zip fs.typeParams).map fun (u, v) =>
            { u with name := v.name, bounds := u.bounds.map (Bound.substAt · types []) }
          let exp := substSig { P with scope := i.typeParams ++ asked } types
            (t.lead ++ msig.typeParams) msig ((t.indices.map (·.1)).zip i.traitIndices)
            evs
          -- parameter and result types are compared, up to conversion, by
          -- `entriesConvert`
          unless fs.params.length == exp.params.length &&
              fs.typeParams.map (·.const) == exp.typeParams.map (·.const) &&
              fs.results == exp.results &&
              entriesConvert { P with scope := i.typeParams ++ fs.typeParams } fs exp i.indices do
            throw (err "core.check.trait" s!"{f} does not have the signature of {i.trait}::{m}")
          if fs.erased != msig.erased then
            throw (err "fn.erase" s!"{f} is erased exactly when {i.trait}::{m} is")
          : Chk Unit).mapError (·.orDecl f)
      : Chk Unit).mapError (·.orDecl owner)

/-! ### The kernel's constants for the trait value types of a program -/

/-- Collect the trait values and tuples with proof positions in written
types, including nested ones. -/
partial def admissionNodes : Ty → List Ty
  | .ptr t | .static t | .slice t | .array t _ => admissionNodes t
  | T@(.tuple ts ps) =>
    let rest := ts.flatMap admissionNodes
    if ps.isEmpty then rest else T :: rest
  | .named _ ts _ _ | .assoc _ _ ts _ _ => ts.flatMap admissionNodes
  | .fnPtr _ ps r | .externFn _ ps r => ps.flatMap admissionNodes ++ admissionNodes r
  | T@(.any bs _ body) =>
    T :: (bs.flatMap fun b => b.1.flatMap fun e => (e.2.1 ++ e.2.2.map Prod.snd).flatMap admissionNodes) ++ admissionNodes body
  | _ => []

/-- The structural part of `types.tuple.dependent`. Construction checks
the actual propositions after substituting the earlier values. -/
def proofPositionsOk (ts : List Ty) (ps : List Nat) : Bool := Id.run do
  let mut next := 0
  for i in ps do
    if i < next then return false
    let some (.logical (.ty _) _) := ts[i]? | return false
    next := i + 1
  return true

/-- The types a body writes, with `argsOf` of the type arguments it gives to
each function. -/
partial def stmtTysWith (argsOf : String → List Ty → List Ty) : Stmt KTm KTy → List Ty
  | .var _ T s => T :: stmtTysWith argsOf s
  | .assign _ r s => rvalTys argsOf r ++ stmtTysWith argsOf s
  | .letE _ _ _ s | .bind _ _ s | .unpack _ s | .destruct _ s | .pack _ _ s
  | .select _ _ _ _ s | .selectVal _ _ _ _ _ s | .endE _ s | .clear _ s | .hold _ _ _ _ s
  | .release _ _ s => stmtTysWith argsOf s
  | .holdCall _ f args _ _ _ s => targetTys argsOf f ++ argsTys argsOf args ++ stmtTysWith argsOf s
  | .enter _ f _ args _ s => targetTys argsOf f ++ argsTys argsOf args ++ stmtTysWith argsOf s
  | .ret o _ => operandTys argsOf o
  | .case _ _ arms => arms.flatMap fun a => stmtTysWith argsOf a.2.2
  | .casePlace _ _ _ arms => arms.flatMap fun a => stmtTysWith argsOf a.2
  | .join _ _ _ b s | .loop _ _ _ _ _ _ b s => stmtTysWith argsOf b ++ stmtTysWith argsOf s
  | .openAny _ T _ _ b => T :: stmtTysWith argsOf b
  | _ => []

/-- The types a body writes. -/
def stmtTys : Stmt KTm KTy → List Ty := stmtTysWith fun _ Ts => Ts

/-- Every name a statement binds. -/
partial def stmtNames : Stmt KTm KTy → List String
  | .var x _ s | .letE x _ _ s | .bind x _ s | .hold x _ _ _ s => x :: stmtNames s
  | .assign _ _ s | .unpack _ s | .destruct _ s | .pack _ _ s
  | .endE _ s | .clear _ s => stmtNames s
  | .select _ _ _ h s => h :: stmtNames s
  | .selectVal _ _ _ h xs s => h :: xs ++ stmtNames s
  | .release _ xs s => xs ++ stmtNames s
  | .holdCall x _ _ _ xs _ s => x :: xs ++ stmtNames s
  | .enter v _ _ _ xs s => v :: xs ++ stmtNames s
  | .case _ h arms => h :: arms.flatMap fun a => a.2.1.getD [] ++ stmtNames a.2.2
  | .casePlace _ _ h arms => h :: arms.flatMap fun a => stmtNames a.2
  | .join _ xs ps b s => xs.map (·.var) ++ ps.map (·.1) ++ stmtNames b ++ stmtNames s
  | .loop _ xs ps _ ys qs b s =>
    (xs ++ ys).map (·.var) ++ (ps ++ qs).map (·.1) ++ stmtNames b ++ stmtNames s
  | .openAny _ _ xs ys b => xs ++ ys ++ stmtNames b
  | .jump .. | .continue .. | .break .. | .ret .. | .retPlaces .. | .absurd .. => []

/-- Every name a signature binds. -/
def sigNames (sig : FnSig KTm KTy) : List String :=
  sig.typeParams.map (·.name) ++ sig.generic.map (·.1) ++ sig.params.map (·.1)
    ++ sig.needs.map (·.name) ++ [sig.result] ++ sig.gives.map (·.1)

/-- Every name a declaration of the program binds, with the declaration's. -/
def Program.names (P : Program) : List (String × List String) :=
  P.sigs.map (fun f => (f.1, sigNames f.2)) ++ P.bodies.map (fun b => (b.1, stmtNames b.2))
    ++ P.erasedFns.map (fun e => (e.1, (e.2.2.map stmtNames).getD []))
    ++ P.structs.map (fun d => (d.name, d.typeParams.map (·.name) ++ d.indices.map (·.1)))
    ++ P.enums.map (fun d => (d.name, d.typeParams.map (·.name)))
    ++ P.traits.map (fun t => (t.name, t.params ++ t.indices.map (·.1) ++ t.members.flatMap (sigNames ·.2)))
    ++ P.impls.map (fun i => (i.trait, i.typeParams.map (·.name) ++ i.indices.map (·.1)))

/-- The types a signature's parameters and result have. -/
def sigTys (sig : FnSig KTm KTy) : List Ty :=
  sig.params.map (·.2.2) ++ match sig.ret with
    | .owned R => [R]
    | .places cs => cs.map (·.2)

mutual
/-- Every part of a type that is a value there has a known size: a foreign
object stands only behind `&`, `&mut` and `Ptr` (`foreign.object.foreign`).
`T` itself is not asked, since a place of it may be borrowed. -/
def partsSized (P : Program) : Ty → Bool
  | .ptr T => partsSized P T
  | .array T _ | .slice T => sized P T
  | .named nm Ts _ _ => argsSized P (typeParamsOf P nm) Ts
  | .tuple Ts _ | .assoc _ _ Ts _ _ => allSized P Ts
  | .fnPtr ms Ts R | .externFn ms Ts R => modesSized P ms Ts && sized P R
  | .any bs _ body => bindersSized P bs && sized P body
  | _ => true

/-- The type of a value: of known size, as are its parts. -/
def sized (P : Program) (T : Ty) : Bool := !maybeForeign P T && partsSized P T

def allSized (P : Program) : List Ty → Bool
  | [] => true
  | T :: Ts => sized P T && allSized P Ts

/-- Type arguments at the parameters `ps`: one that may stand for a foreign
object is given any type. -/
def argsSized (P : Program) : List TyParam → List Ty → Bool
  | p :: ps, T :: Ts => (if p.maybeForeign then partsSized P T else sized P T) && argsSized P ps Ts
  | _, Ts => allSized P Ts

def modesSized (P : Program) : List Mode → List Ty → Bool
  | m :: ms, T :: Ts => (if m == .val then sized P T else partsSized P T) && modesSized P ms Ts
  | _, Ts => allSized P Ts

def bindersSized (P : Program) : List (List (String × List Ty × List (String × Ty)) × BinderMarks) → Bool
  | [] => true
  | (bs, _) :: rest => boundsSized P bs && bindersSized P rest

def boundsSized (P : Program) : List (String × List Ty × List (String × Ty)) → Bool
  | [] => true
  | (_, Ts, eqs) :: rest => allSized P Ts && fixedSized P eqs && boundsSized P rest

def fixedSized (P : Program) : List (String × Ty) → Bool
  | [] => true
  | (_, T) :: ts => sized P T && fixedSized P ts
end

/-- The types of a signature are those of values and of borrowed places. -/
def sigSized (P : Program) (sig : FnSig KTm KTy) : Bool :=
  (sig.params.all fun (_, m, T) => if m == .val then sized P T else partsSized P T)
    && match sig.ret with
      | .owned R => sized P R
      | .places cs => cs.all fun c => partsSized P c.2

/-- The type arguments a body gives to the functions it names: one for a
parameter that may stand for a foreign object as a pointer to it, which asks
of its parts alone what it asks. -/
def Program.foreignArgs (P : Program) (name : String) (Ts : List Ty) : List Ty :=
  let ps := ((P.sigs.lookup name).map (·.typeParams)).getD []
  Ts.mapIdx fun i T => if (ps[i]?).any (·.maybeForeign) then .ptr T else T

/-- `foreign.object.foreign`: a foreign object is declared with logical
fields alone and no classes, and no declaration or body writes its type
where a value stands. -/
def Program.foreignOk (P : Program) : Chk Unit := do
  for d in P.structs do
    if d.foreign then
      unless d.typeParams.isEmpty && d.fields.all (·.2.isLogical) && d.proofs.isEmpty
          && d.fields.getLast? == some (foreignRest, .logical (.ty (.const "Nat" [])) .plain)
          && !(d.cAbi || d.plain || d.linear || d.copy || d.phantom)
          && d.drop.isNone && d.own.isNone && d.sealed.isNone do
        throw { decl := d.name, rule := "foreign.object.foreign", detail := "the declaration is not that of a foreign object" }
  let bad (decl : String) : Chk Unit :=
    throw { decl, rule := "foreign.object.foreign", detail := "a foreign object stands where a value does" }
  let within (ps : List TyParam) : Program := { P with scope := ps }
  for (name, sig) in P.sigs do
    unless sigSized (within sig.typeParams) sig do bad name
  for d in P.structs do
    unless allSized (within d.typeParams) (d.fields.map (·.2)) do bad d.name
  for d in P.enums do
    unless allSized (within d.typeParams) (d.variants.flatMap (·.2)) do bad d.name
  for t in P.traits do
    unless t.members.all fun m => sigSized (within m.2.typeParams) m.2 do bad t.name
  for i in P.impls do
    unless allSized (within i.typeParams) (i.ty :: i.args ++ i.assocTys.map (·.2)) do bad i.trait
  for s in P.statics do
    unless sized P s.ty do bad s.name
  let bodySized (name : String) (sig : FnSig KTm KTy) (body : Stmt KTm KTy) : Chk Unit := do
    unless allSized (within sig.typeParams) (stmtTysWith P.foreignArgs body) do bad name
  for (name, body) in P.bodies do
    if let some sig := P.sigs.lookup name then bodySized name sig body
  for (name, sig, body) in P.erasedFns do
    if let some body := body then bodySized name sig body

/-- `argumentClasses` of every type that a declaration writes; the checker of
statements asks the same of a body's (`Oracle.writtenClassesOk`). A value has
a type that is written where it is made, and substitution keeps the classes
of an argument, so no value has a type whose arguments lack a class
(`core.check.instance`). -/
def Program.instancesOk (P : Program) : Chk Unit := do
  let ok (decl : String) (scope : List TyParam) (tys : List Ty) : Chk Unit := do
    let bounds := scope.flatMap fun q => q.bounds.flatMap fun b => b.args ++ b.bindings.map (·.2)
    unless (bounds ++ tys).all (argumentClasses { P with scope }) do
      throw { decl, rule := "core.check.instance"
              detail := "an argument of a type lacks a class its parameter asks for" }
  for d in P.structs do ok d.name d.typeParams (d.fields.map (·.2))
  for d in P.enums do ok d.name d.typeParams (d.variants.flatMap (·.2))
  for d in P.statics do ok d.name [] [d.ty]
  for (name, sig) in P.sigs do ok name sig.typeParams (sigTys sig)
  for t in P.traits do
    ok t.name t.lead []
    for (m, sig) in t.members do
      -- a call gives the classes that the default asks beyond the trait's,
      -- also one that reaches an override (`memberBounds`)
      let asked := (((t.defaults.lookup m).bind (fun g => P.sigs.lookup g)).map (·.typeParams)).getD t.lead
      let lead := (t.lead.zip asked).map fun (q, a) =>
        { q with copy := a.copy, maybeLinear := a.maybeLinear, maybeLocal := a.maybeLocal }
      ok m (lead ++ sig.typeParams) (sigTys sig)
  for i in P.impls do ok i.trait i.typeParams (i.ty :: i.args ++ i.assocTys.map (·.2))

/-- The program with the kernel's constant for each trait value type it
writes (`core.any.kernel`), one per skeleton. A skeleton does not change under substitution, so the types a program writes
give every constant its checking needs. -/
def Program.prepareTypes (P : Program) : Chk Program := do
  let tys := P.sigs.flatMap (fun f => sigTys f.2)
    ++ P.structs.flatMap (fun d => d.fields.map (·.2))
    ++ P.enums.flatMap (fun d => d.variants.flatMap (·.2))
    ++ P.traits.flatMap (fun t => t.members.flatMap fun m => sigTys m.2)
    ++ P.impls.map (·.ty) ++ P.statics.map (·.ty)
    ++ P.bodies.flatMap (fun b => stmtTys b.2)
    ++ P.erasedFns.flatMap (fun e => (e.2.2.map stmtTys).getD [])
  let mut nodes := #[]
  for t in tys.flatMap admissionNodes do
    if let .tuple ts ps := t then
      unless proofPositionsOk ts ps do
        throw (err "types.tuple.dependent" "proof positions must be increasing indices of logical terms")
    else nodes := nodes.push t
  let defs := nodes.foldl (init := ([] : List ProofKernel.Definition)) fun acc T =>
    match anySkeleton (normTy P T) with
    | some (skeleton, holes) =>
      if acc.any (·.name == anyConst skeleton) || P.definitions.any (·.name == anyConst skeleton) then acc
      else acc ++ [anyDefinition skeleton holes.length]
    | none => acc
  let keys := (P.statics.filter (·.mutable)).zipIdx.map fun (d, i) => staticKeyDefinition d.name i
  let keys := keys.filter fun k => !P.definitions.any fun d =>
    d.name == k.name && d.type == k.type && d.value == k.value && d.opaqueBody == k.opaqueBody
  return { P with definitions := P.definitions ++ defs ++ keys }.withSnapshots.withReached

/-- A const argument, and an array's length, is a number that fits `usize`
or a const parameter of the declaration (`core.check.const`). -/
def lenOk (P : Program) (scope : List TyParam) : Len → Bool
  | .lit n => n ≤ P.usizeMax
  | .param a => scope.any fun q => q.name == a && q.const

/-- A type of a declaration whose parameters are `scope` has const arguments
where the declaration it names has const parameters and types where it has
type parameters, and names each of its own parameters as what it is
(`core.check.const`). -/
partial def constArgsOk (P : Program) (scope : List TyParam) : Ty → Bool
  | .param a => !scope.any fun q => q.name == a && q.const
  | .const _ => false
  | .array T n => lenOk P scope n && constArgsOk P scope T
  | .ptr T | .static T | .slice T => constArgsOk P scope T
  | .named n Ts _ _ =>
    let params := ((P.structs.find? (·.name == n)).map (·.typeParams)) <|>
      ((P.enums.find? (·.name == n)).map (·.typeParams))
    params.all (kindsMatch · Ts) && argsOk Ts
  | .tuple Ts .. | .assoc _ _ Ts _ _ => Ts.all (constArgsOk P scope)
  | .fnPtr _ Ts R | .externFn _ Ts R => (R :: Ts).all (constArgsOk P scope)
  | .any bs _ body =>
    (bs.all fun b => b.1.all fun e => (e.2.1 ++ e.2.2.map Prod.snd).all (constArgsOk P scope)) && constArgsOk P scope body
  | _ => true
where
  /-- The arguments of a type or a call. -/
  argsOk (Ts : List Ty) : Bool := Ts.all fun
    | .const n => lenOk P scope n
    | T => constArgsOk P scope T

/-- Check constant arguments before admission and logical levels after
admission. Both passes visit the same declarations and parameter scopes. -/
def Program.argumentsOk (P : Program) (levels : Bool) : Chk Unit := do
  let traitArgs (scope : List TyParam) (key : String) (args : List Ty) :=
    constArgsOk.argsOk P scope args &&
      (if let some t := P.traits.find? (·.name == key) then
        (!args.any (·.isConst) || args.length == t.params.length) && kindsMatch t.lead.tail args
       else !args.any (·.isConst))
  let ok (decl : String) (scope : List TyParam) (indices : List (String × KTy)) (tys : List Ty) (args : List Ty := [])
      (signature : Option (FnSig KTm KTy) := none) (inBody := false)
      (record? : Option StructDecl := none) : Chk Unit := do
    let bad (detail : String) : Chk Unit := throw { decl, rule := "core.check.const", detail }
    let bounds := scope.flatMap fun q => q.bounds.flatMap fun b => b.args ++ b.bindings.map (·.2)
    unless levels do
      if scope.any fun q => q.const && (!q.bounds.isEmpty || q.maybeLinear || q.maybeLocal || q.copy || q.literal || q.phantom || q.anyLevel) then
        bad "a const parameter with a bound or a mark"
      let valid := scope.all fun q => q.bounds.all fun b =>
        traitArgs scope b.trait b.args && b.bindings.all fun pair => constArgsOk P scope pair.2
      unless valid && tys.all (constArgsOk P scope) && constArgsOk.argsOk P scope args do
        bad "a const argument that is not a number that fits usize or a const parameter in scope, or that stands for a type"
      return
    let under := { P with scope }
    let fits := match signature with
      | none => match record? with
        | none => tys.all (typeLevelsOk under indices)
        | some d => Id.run do
          let mut L := d.indices
          for (x, t) in d.fields do
            unless typeLevelsOk under L t do return false
            L := L ++ [(x, (logic under).snap t)]
          return true
      | some sig =>
        let L := (CoreSpec.entryState (logic under) sig).logic
        tys.zipIdx.all fun (t,i) =>
          let ctx := if i < sig.params.length then L.take (sig.generic.length + i)
                     else L ++ sig.gives.take sig.results
          typeLevelsOk under ctx t
    unless fits && (bounds ++ if inBody then [] else args).all (typeLevelsOk under indices) do
      throw { decl, rule := "core.level.check", detail := "an argument of a type has the wrong level" }
    for q in scope do
      for b in q.bounds do
        if let some t := P.traits.find? (·.name == b.trait) then
          unless levelsOk under indices t.lead (.param q.name :: b.args) do
            throw { decl, rule := "core.level.check", detail := "a trait argument has the wrong level" }
          for (n, U) in b.bindings do
            unless assocLevelOk under indices t n U do
              throw { decl, rule := "core.level.check", detail := "a fixed associated type has the wrong level" }
  for d in P.structs do ok d.name d.typeParams d.indices (d.fields.map (·.2)) (d.align.map .const).toList (record? := some d)
  for d in P.enums do ok d.name d.typeParams [] (d.variants.flatMap (·.2))
  for d in P.statics do ok d.name [] [] [d.ty]
  for t in P.traits do
    ok t.name t.lead t.indices []
    for (m, sig) in t.members do
      -- a default body has the member's parameters and types, and its own
      -- levels are checked with every function's
      unless levels && (t.defaults.lookup m).isSome do
        ok s!"{t.name}::{m}" (t.lead ++ sig.typeParams) (t.indices ++ sig.generic) (sigTys sig) []
          (some { sig with generic := t.indices ++ sig.generic })
      -- a member table has one entry for a member, whatever its arguments
      if levels && sig.typeParams.any (·.anyLevel) then
        throw { decl := m, rule := "core.level", detail := "a member cannot introduce a level parameter" }
      if !levels && sig.typeParams.any (·.const) then
        throw { decl := s!"{t.name}::{m}", rule := "core.check.const", detail := "a trait's member with a const parameter" }
  for i in P.impls do
    let decl := (i.members.head?.map (·.2)).getD i.trait
    if !levels && !traitArgs i.typeParams i.trait i.args then
      throw {decl, rule := "core.check.const", detail := "a trait argument has the wrong kind"}
    ok decl i.typeParams i.indices (i.ty :: i.assocTys.map (·.2)) i.args
  for (name, sig) in P.sigs do ok name sig.typeParams sig.generic (sigTys sig) [] (some sig)
  let bodies := P.bodies ++ P.erasedFns.filterMap fun (name, _, body) => body.map (name, ·)
  for (name, body) in bodies do
    let sig := P.sigs.lookup name
    ok name ((sig.map (·.typeParams)).getD []) ((sig.map (·.generic)).getD []) [] (stmtTys body) (inBody := true)

/-- Whether `d` declares the kernel's own disjunction `Or`, its two
constructors by position: each arm's name is the source's
(`logic.prop.or`). -/
def isDisjunction (d : ProofKernel.Inductive) : Bool :=
  let prop : ProofKernel.Term := .sort 0
  let over (body : ProofKernel.Term) : ProofKernel.Term := .pi prop (.pi prop body)
  -- under `p`, `q` and a proof of the side
  let side (i : Nat) : ProofKernel.Term :=
    .pi (.bound i) (.app (.app (.constant "Or" []) (.bound 2)) (.bound 1))
  match d.ctors with
  | [left, right] =>
    d.params == 2 && d.after.isNone && d.type == over prop
      && left.type == over (side 1) && right.type == over (side 0)
  | _ => false

/-- Each library declaration bound to a prelude declaration is that
declaration exactly (`core.check.bound`): an inductive type with the same
parameters, type, and constructors with their names and types; a trait
with the same interface, parameters, indices, associated types, supertraits and
members. The prelude's is the one the program uses; the library's is its
readable source, and nothing of it is trusted. -/
def Program.boundOk (P : Program) : Chk Unit := do
  for (name, b) in P.bound do
    let same : Bool := match b with
      | .inductive d => if name == "Or" then isDisjunction d else match P.inductives.find? (fun (i : ProofKernel.Inductive) => i.name == name) with
        | some i => (Lean.toJson i).compress == (Lean.toJson d).compress
        | none => false
      | .trait d => match P.traits.find? (fun (t : TraitDecl) => t.name == name) with
        | some t => d == t
        | none => false
    unless same do
      throw { decl := name, rule := "core.check.bound",
              detail := "the library's declaration is not the prelude's" }

/-- An imported declaration has callers with obligations. A defined
external entry must be callable without any logical input. -/
private def checkForeign (P : Program) (name : String) (sig : FnSig KTm KTy) : Chk Unit := do
  let failAt (detail : String) : Chk Unit :=
    throw { decl := name, rule := "core.check.foreign", detail }
  unless sig.generic.all (fun (_, t) => foreignName P t) && sig.typeParams.all (!·.const) do
    failAt "the logical parameters of a defined extern function name threads, and it has no const ones"
  unless sig.needs.isEmpty do
    failAt "defined extern functions cannot have a nonempty needs block"
  let ok := (oracle P).complete
  let lent := (oracle P).lendable
  let loan (exclusive : Bool) : Ty → Bool
    | .slice e => ok e
    | .str => !exclusive
    | t => ok t || (oracle P).object t
  -- a right that names something is only lent with `&`
  let right (m : Mode) (t : Ty) : Bool := lent t && match t with
    | .named _ _ (_ :: _) _ => m == .shr
    | _ => true
  let param : Mode × Ty → Bool
    | (.val, t) => ok t || (oracle P).owner t || right .val t
    | (.mut, t) => loan true t || right .mut t
    | (.shr, t) => loan false t || right .shr t
  unless sig.params.all (fun (_, q) => param q) do
    failAt "an extern parameter has no form that crosses to C"
  let rights := sig.params.filterMap fun (_, _, t) => if lent t then some t else none
  unless rights.eraseDups.length == rights.length do
    failAt "an extern function lists a right twice"
  let K := logic P
  let results ← match sig.ret with
    | .owned t => do
      unless t == .tuple [] || ok t || (oracle P).owner t || (oracle P).tagged t do
        failAt "an extern result is not a plain value"
      pure [(sig.result, K.snap t)]
    | .places [(exclusive, t)] => do
      unless loan exclusive t do
        failAt "an extern result borrows what has no form that crosses to C"
      -- its value at the call, and when the loan ends
      pure [(sig.result, K.snap t), (finalName sig.result, K.snap t)]
    | .places _ => failAt "an extern function returns one place"; pure []
  -- what is lent with `&mut` has a value at the return, which `gives` may name
  let finals := sig.params.filterMap fun (x, m, t) =>
    if m == .mut then some (finalName x, K.snap t) else none
  let mut L := sig.generic ++ sig.params.map (fun (x, _, t) => (x, K.snap t)) ++ finals ++ results
  for (x, A) in sig.gives do
    let .ty prop := A | failAt "an extern function gives only propositions"
    unless accepted (Kernel.check P L prop (.ty (.sort 0))) do
      failAt "an extern function gives only propositions"
    L := L ++ [(x, A)]

private partial def dependentTuple : Ty → Bool
  | .tuple ts _ => ts.any fun t => t.isLogical || dependentTuple t
  | _ => false

/-- Check the universe of each binder in a represented dependent tuple,
even when no constructor or projection appears in the program. -/
def checkTupleSignature (P : Program) (name : String) (sig : FnSig KTm KTy) : Chk Unit := do
  unless (sigTys sig).any dependentTuple do return
  let P := { P with scope := sig.typeParams }
  let K := logic P
  let L := (CoreSpec.entryState K sig).logic
  for (t, i) in (sigTys sig).zipIdx do
    if dependentTuple t then
      if let .snap s := K.snap t then
        let ctx := if i < sig.params.length then L.take (sig.generic.length + i)
                   else L ++ sig.gives.take sig.results
        let L := scopeContext P ++ ctx
        let (names, _) := telescope P.types L
        let valid : Except String Unit := do
          let t ← lowerShape P.types L names [] s
          let u := P.types.fieldLevel t
          if u == .num 0 then throw "a snapshot cannot be a proposition"
          Kernel.check P ctx (.shapeTy s) (.ty (.sort u))
        unless accepted valid do
          throw { decl := name, rule := "types.tuple.dependent"
                  detail := "the dependent tuple's snapshot is ill-typed at its listed proof positions" }

/-! ## Statics made by a checked run (RFC 0243) -/

namespace Made

/-- A primitive declaration has an identity in Core. A name or an ABI shape
is never sufficient evidence that a bodyless call can run. -/
def supplied : Intrinsic → Bool
  | .atomic _ => false
  | .mem op => match op with
    | .reserveSystem | .returnSystem | .staticMark | .staticStorage | .staticUnmark
    | .sharedStatic _ | .cellAt | .cellGet | .cellGetMut | .ptrAddress
    | .tagSet | .tagClear | .tagBits | .sameType => false
    | .load | .take | .store | .copy | .move | .writeBytes | .via | .viaMut
    | .offset | .ptrCast | .freshEmpty | .enterInline | .leaveInline | .inlineBytes
    | .inlineBlock | .sizeOf | .alignOf | .viewStride | .transmute | .common
    | .coerce | .coerceRef | .coerceMut | .coerceCells | .recast | .grantsAligned
    | .view | .viewMut | .zeroed | .sliceBound | .staticGet | .cellNew | .cellInto => true
  | .arith .. | .cmp _ | .not | .neg _ | .convert _ | .drop | .bits _ | .bytes _
  | .floatBits | .charFrom | .charCode | .abort => true

def members (P : Program) (I m : String) (known : Option String) : List String :=
  let dflt := (P.traits.find? (·.name == I)).bind (·.defaults.lookup m)
  let choices := match known with
    | some i => (P.implNamed i).toList
    | none => P.impls.filter (·.trait == I)
  choices.filterMap fun i => i.members.lookup m <|> dflt

def boundMembers (P : Program) (sig : FnSig KTm KTy) : List String :=
  sig.typeParams.flatMap fun q => q.bounds.flatMap fun b =>
    ((P.traits.find? (·.name == b.trait)).toList.flatMap (·.members)).flatMap fun (m, _) =>
      members P b.trait m none

partial def drops (P : Program) (t : Ty) : List String :=
  let t := normTy P t
  match t with
  | .tuple ts _ => ts.flatMap (drops P)
  | .array u _ => drops P u
  | .named .. =>
    let parts := ((storedOf P t).getD []).map (·.2) ++ ((variantsOf P t).getD []).flatMap (·.2)
    (if hasDropImpl P t then (declaredDrop P t).toList else []) ++ parts.flatMap (drops P)
  | .param _ | .assoc .. | .any .. =>
    (P.structs.filterMap (·.drop)) ++ (P.enums.filterMap (·.drop))
  | _ => []

def targets (P : Program) (t : Target KTm KTy) : List String :=
  match t.callee with
  | .fn g => g :: (if (P.sigs.lookup g).any (·.intrinsic == some .drop) then t.types.flatMap (drops P) else [])
  | .member I _ m _ =>
    let known := match t.evidence with
      | .impl i .. :: _ => some i
      | _ => none
    members P I m known

/-- A bound of a type introduced by open dispatches through a trait value.
A declared type parameter instead denotes every matching implementation. -/
def dynamic (params : List String) (f : Target KTm KTy) : Bool :=
  match f.callee, f.evidence with
  | .member .., .bound recv .. :: _ => (tyParamsOf recv).any (!params.contains ·)
  | _, _ => false

/-- In this Core a proof term cannot name a runtime declaration. The only
access to a shared static is its sharedStatic primitive. A static mut place
alone denotes its key. Function addresses carry no body dependency. -/
partial def calls (P : Program) (root : Option String) (params : List String) : Stmt KTm KTy → Option (List String)
  | .assign _ (.callPtr ..) _ => none
  -- A cycle must cross a run edge. Check each such edge from its own
  -- initializer, so ordinary recursion and diamonds remain legal.
  | .assign _ (.arrayMade f ..) s => do
    let .fn g := f.callee | none
    if root.isNone || root == some g then none else (calls P root params s).map (g :: ·)
  | .assign _ (.arrayConst f ..) s => (calls P root params s).map (targets P f ++ ·)
  | .assign _ (.call f ..) s | .holdCall _ f _ _ _ _ s =>
    if dynamic params f then none else (calls P root params s).map (targets P f ++ ·)
  | .enter _ f _ _ _ s =>
    let exit := (scopeExitOf P f []).toList.flatMap (targets P)
    if dynamic params f then none else (calls P root params s).map ((targets P f ++ exit) ++ ·)
  | .var _ _ s | .assign _ _ s | .letE _ _ _ s | .bind _ _ s | .unpack _ s | .destruct _ s
  | .pack _ _ s | .select _ _ _ _ s | .selectVal _ _ _ _ _ s | .endE _ s | .clear _ s
  | .hold _ _ _ _ s | .release _ _ s | .openAny _ _ _ _ s => calls P root params s
  | .case _ _ arms => (arms.mapM fun a => calls P root params a.2.2).map List.flatten
  | .casePlace _ _ _ arms => (arms.mapM fun a => calls P root params a.2).map List.flatten
  | .join _ _ _ b s | .loop _ _ _ _ _ _ b s => do return (← calls P root params b) ++ (← calls P root params s)
  | .ret .. | .retPlaces .. | .jump .. | .continue .. | .break .. | .absurd _ => some []

partial def independent (P : Program) (root : String) (seen : List String) : List String → Bool
  | [] => true
  | g :: todo => Id.run do
    if seen.contains g then return independent P root seen todo
    let some sig := P.sigs.lookup g | return false
    if sig.cAbi then return false
    let body := P.bodies.lookup g <|> ((P.erasedFns.lookup g).bind (·.2))
    if let some b := body then
      let some next := calls P (some root) (sig.typeParams.map (·.name)) b | return false
      return independent P root (g :: seen) (next ++ todo)
    if !(sig.intrinsic.elim sig.erased supplied) then return false
    return independent P root (g :: seen) (boundMembers P sig ++ todo)

/-- Root identities are language items, independent of spelling. Use the
same transitive calculation as Send with each root as its seed. -/
def rootFree (P : Program) (t : Ty) : Bool :=
  P.structs.all fun s => s.root.isNone ||
    isSend { P with oneThread := some s.name, sendTable := none } t

/-- Check closure on the arguments as written, before projections or
unused arguments disappear. Evidence may itself carry instantiations. -/
def closedTerm (t : KTm) := !(t.anyVar (fun _ => true)) && t.holes.isEmpty

mutual
partial def closedTy : Ty → Bool
  | .param _ | .const (.param _) | .array _ (.param _) => false
  | .ptr t | .static t | .slice t | .array t _ => closedTy t
  | .tuple ts _ => ts.all closedTy
  | .named _ ts is es | .assoc _ _ ts is es => ts.all closedTy && is.all closedTerm && es.all closedEv
  | .fnPtr _ ts r | .externFn _ ts r => ts.all closedTy && closedTy r
  | .logical a f => !(a.anyVar (fun _ => true)) && closedForm f
  | .any bs ls t => closedTy t && ls.all (fun l => !l.anyVar (fun _ => true)) &&
      bs.all fun b => b.1.all fun e => e.2.1.all closedTy && e.2.2.all (closedTy ·.2)
  | .int .. | .float .. | .bool | .char | .str | .never | .const (.lit _) => true
partial def closedForm : Form KTm KTy → Bool
  | .plain => true
  | .snap t | .model t | .self t => closedTy t
  | .parts fs => fs.all closedForm
partial def closedEv : CoreSpec.Ev KTm KTy → Bool
  | .impl _ ts is es => ts.all closedTy && is.all closedTerm && es.all closedEv
  | .bound .. => false
end

def runType (P : Program) (target : Target KTm KTy) : Option Ty := do
  let .fn f := target.callee | none
  let sig ← P.fns.lookup f
  guard (target.types.all closedTy && target.indices.all closedTerm && target.evidence.all closedEv)
  let σ ← (CoreSpec.instantiate (logic P) (oracle P) [] sig.typeParams sig.generic target).toOption
  guard (!sig.erased && !sig.cAbi && !sig.dropDef &&
    sig.needs.isEmpty && sig.gives.isEmpty && sig.results == 0 && (P.bodies.lookup f).isSome)
  match sig.params with
  | [] => pure ()
  | [(_, .shr, t@(.named n [] [] []))] =>
    guard (foreignRight P t && P.structs.any fun s => s.name == n && s.root == some "root.abort")
  | _ => none
  let .owned t := sig.ret | none
  let t := normTy P ((logic P).substTy σ t)
  guard (!t.isLogical && rootFree P t && independent P f [] [f])
  return t

/-- Float data carries the exact unsigned word of the same width. A run
does not perform a numeric conversion or give the word a logical value. -/
def scalar (T : Ty) (c : Const) : Bool :=
  let expected : Ty := match T with
    | .float w => .int w false false
    | _ => T
  (constTy c : Chk Ty).toOption == some expected

#guard scalar (.float 32) (.int 0x7fc12345 32 false false)
#guard scalar (.float 64) (.int 0x8000000000000000 64 false false)
#guard !scalar (.float 64) (.int 0 32 false false)
#guard !scalar (.float 32) (.int 0 32 true false)
#guard !scalar (.float 32) (.int 0 32 false true)
#guard !scalar (.float 32) (.int 0x100000000 32 false false)

/-- No term is built from made data. In particular an absent field cannot
be projected to obtain a proof. Explicit proofs are checked in empty scope. -/
partial def shape (P : Program) (T : Ty) (d : Datum) : Bool := Id.run do
  let T := normTy P T
  let zero := isPhantom P T || (Storage.bytesOf P T).toOption.any (·.1 == 0)
  if let .proof t := d then
    let .logical A _ := T | return false
    return accepted (Kernel.check P [] t A)
  if let .absent := d then return zero
  if zero then return false
  let each (us : List Ty) (xs : List Datum) :=
    us.length == xs.length && (us.zip xs).all fun (u, x) => shape P u x
  match d with
  | .const c => return scalar T c
  | .address _ => return (datumValue P T d).toOption.isSome
  | .pointer o =>
    unless o matches .fnAddr .. | .staticAddr _ do return false
    return (CoreSpec.checkFn (logic P) (decls P) (oracle P) { ret := .owned T } (.ret o [])).toOption.isSome
  | .fields xs => return (storedOf P T).any fun fs => each (fs.map (·.2)) xs
  | .variant v xs =>
    unless T matches .named .. do return false
    return ((variantsOf P T).bind (·.lookup v)).any (each · xs)
  | .array xs =>
    let .array u (.lit n) := T | return false
    return n == xs.length && xs.all (shape P u)
  | .repeated x =>
    let .array u (.lit _) := T | return false
    return shape P u x
  | .null | .empty => return (T matches .ptr _)
  | .unwritten => return (slotOf P T).isSome
  | .within .. | .run .. | .proof _ | .absent => return false

/-- A literal block uses the checked function of a constant. No run can
stand in that function. Its model equality is checked at the use. -/
def constantBody (P : Program) (f : Callee KTm KTy) (T : Ty) : Bool := Id.run do
  let .fn g := f | return false
  let some sig := P.fns.lookup g | return false
  let some body := P.bodies.lookup g | return false
  return !sig.erased && !sig.cAbi && !sig.dropDef && sig.intrinsic.isNone &&
    !T.isLogical && isLiteral P T &&
    (calls P none (sig.typeParams.map (·.name)) body).isSome

/-- The count and the constant's arguments belong to the enclosing scope.
The run and its data have no access to that scope. -/
def declsFor (P Q : Program) : Decls KTm KTy :=
  { decls Q with runType := runType P, dataShape := shape P, constantBody := constantBody Q }

end Made

/-- `FnChecks` for a function of the program, decided. The types that the
body opens are in scope in all of it, so each has a name of its own
(`core.any.open`): two of one name would share their bounds. -/
def checkFn (P : Program) (sig : FnSig KTm KTy) (body : Stmt KTm KTy) : Chk Unit := do
  let Q := { P with scope := sig.typeParams ++ body.openedScope (logic P) }
  unless (Q.scope.map (·.name)).Nodup do
    throw (err "core.any.open" "two types that a body opens have one name").here
  CoreSpec.checkFn (logic Q) (Made.declsFor P Q) (oracle Q) sig body

/-- Fill in the holes and current values of a body (`elab.hole`). -/
def fillFn (P : Program) (sig : FnSig KTm KTy) (body : Stmt KTm KTy) : Chk (List (Nat × KTm)) :=
  let Q := { P with scope := sig.typeParams ++ body.openedScope (logic P) }
  CoreSpec.fillFn (logic Q) (Made.declsFor P Q) (oracle Q) sig body

/-- What each hole and current value of each body resolves to, by function
and id: elaboration writes these in before the program is checked. -/
def Program.fill (P : Program) : Chk (List (String × List (Nat × KTm))) :=
  P.bodies.filterMapM fun (name, body) => do
    let some sig := P.fns.lookup name | pure none
    let fs ← (fillFn P sig body).mapError (·.inDecl name)
    pure (if fs.isEmpty then none else some (name, fs))


/-- Every erased function has a body unless it is trusted, the erased
functions call each other with no cycle, and every body checks. -/
def Program.check (P : Program) : Chk Unit := do
  unless P.usize == 32 || P.usize == 64 do
    throw { rule := "core.syntax.decls", detail := "unsupported pointer width" }
  unless P.scalarAlign.valid P.usize do
    throw { rule := "core.syntax.decls", detail := "unsupported scalar alignment" }
  -- A lookup must have one answer, independent of serialization order.
  -- A named type selects one declaration in D (core.ctx), including
  -- when the enum and union lookup functions are used separately.
  let mut dataNames : Std.HashSet String := {}
  for name in P.structs.map (·.name) ++ P.enums.map (·.name) do
    if dataNames.contains name then
      throw { decl := name, rule := "core.syntax.decls", detail := "duplicate type declaration" }
    dataNames := dataNames.insert name
  let mut seen : Std.HashSet String := {}
  for (name, _) in P.sigs do
    if seen.contains name then
      throw { decl := name, rule := "core.syntax.functions", detail := "duplicate function signature" }
    seen := seen.insert name
  let mut bodies : Std.HashSet String := {}
  for (name, _) in P.bodies do
    if bodies.contains name then
      throw { decl := name, rule := "core.syntax.functions", detail := "duplicate function body" }
    bodies := bodies.insert name
  let mut staticNames : Std.HashSet String := {}
  for d in P.statics do
    if staticNames.contains d.name then
      throw { decl := d.name, rule := "core.syntax.decls", detail := "duplicate static declaration" }
    staticNames := staticNames.insert d.name
  -- `final x` and a field as its siblings call it are no program's names
  for (decl, xs) in P.names do
    if let some x := xs.find? reservedName then
      throw { decl, rule := "core.syntax.functions", detail := s!"the name {x} is reserved" }
  -- A signature's types and entries name what it binds, and a call or an
  -- implementation puts arguments in by name, so each name is bound once:
  -- a member's apart from its trait's too.
  let once (decl : String) (outer : List String) (sig : FnSig KTm KTy) : Chk Unit := do
    let mut bound : Std.HashSet String := {}
    for x in outer ++ binders sig do
      if bound.contains x then
        throw { decl, rule := "core.syntax.functions", detail := s!"the signature binds {x} twice" }
      bound := bound.insert x
  for (name, sig) in P.sigs do
    once name [] sig
  for t in P.traits do
    for (m, sig) in t.members do
      once s!"{t.name}::{m}" (t.lead.map (·.name) ++ t.indices.map (·.1)) sig
  -- Reject cycles by name before following bounds whose arguments may grow.
  for t in P.traits do
    for S in t.supers do
      if (P.boundClosure S.trait).contains t.name then
        throw { decl := t.name, rule := "core.check.trait", detail := s!"{t.name} is its own supertrait" }
  -- Check projection steps before any normalization can follow them.
  P.foundedOk
  let P ← P.prepareTypes
  P.argumentsOk (levels := false)
  P.foreignOk
  -- Every logical declaration is admitted before anything uses it, once: the
  -- checks below run in that environment.
  let P ← match ProofKernel.admitted P.env P.inductives P.definitions P.reserved with
    | .ok A => pure { P with proofContext := some A }
    | .error (decl, detail) => throw { decl, rule := "core.syntax.decls", detail }
  -- Checking the levels of type arguments infers their images in this
  -- environment. Report a failed admission before using it for inference.
  P.argumentsOk (levels := true)
  -- termination by form (RFC 0044) and finite types (RFC 0045)
  for d in P.statics do
    unless levelsOk P [] [{ name := d.name }] [d.ty] do
      throw { decl := d.name, rule := "core.level.check", detail := "a static must have ordinary type" }
  P.finiteOk
  P.boundOk
  P.instancesOk
  -- A Copy type has no cleanup: no `Drop` of its own, not `!Discard` (`types.class.copy`).
  for d in P.structs do
    if d.copy && (!d.plain || d.linear) then
      throw { decl := d.name, rule := "core.check.copy", detail := "a type declared Copy has cleanup" }
  -- `Merged` is one struct of two sides, with no cleanup of its own.
  for d in P.structs do
    if d.merged then
      let [a, b] := d.typeParams.map (·.name)
        | throw { decl := d.name, rule := "core.check.merged", detail := "it does not take two types" }
      unless d.fields == [(leftSide, .param a), (rightSide, .param b)] && d.indices.isEmpty &&
          !d.copy && !d.cAbi && d.drop.isNone && d.own.isNone &&
          (P.structs.filter (·.merged)).length == 1 do
        throw { decl := d.name, rule := "core.check.merged", detail := "it is not the struct of its two sides" }
    else if let some (f, _) := d.fields.find? fun f => (otherSide f.1).isSome then
      throw { decl := d.name, rule := "core.check.merged", detail := s!"the field {f} is a side of no `Merged`" }
  -- A type declared Phantom has only Phantom fields or payloads, at its own
  -- type parameters, and an enum at most one variant (`types.class.phantom`).
  for d in P.structs do
    if d.phantom && !d.fields.all (isPhantom { P with scope := d.typeParams } ·.2) then
      throw { decl := d.name, rule := "types.class.phantom", detail := "a field of a type declared Phantom has a runtime representation" }
    if d.order.isSome && !(d.typeParams.isEmpty && d.indices.isEmpty && d.fields.isEmpty) then
      throw { decl := d.name, rule := "core.check.prim", detail := "an order of atomic steps is a struct with no parameters or fields" }
  -- The content of a cell is its one type parameter, and the declaration says
  -- nothing else of it (`cell.primitive`).
  for d in P.structs do
    if let some content := d.cell then
      unless d.typeParams.map (fun p => ((.param p.name : Ty), p.const)) == [(content, false)] && d.fields.isEmpty
          && d.plain && !(d.cAbi || d.linear || d.copy || d.phantom || d.foreign || d.merged)
          && d.drop.isNone && d.own.isNone && d.align.isNone && d.order.isNone && d.sealed.isSome do
        throw { decl := d.name, rule := "cell.primitive", detail := "the declaration is not that of a cell's content" }
  -- What tells an exact type nothing is a proof (`mach.type`).
  for d in P.structs do
    for (x, A) in d.indices do
      if d.proofIndices.contains x &&
          !accepted (Kernel.check { P with scope := d.typeParams } (d.indices.takeWhile (·.1 != x)) (KTy.asType A) (.ty (.sort 0))) then
        throw { decl := d.name, rule := "core.type.exact", detail := s!"its parameter {x} is no proof" }
  for d in P.enums do
    if let some observe := d.storage then
      let Q := { P with scope := d.typeParams }
      let U : Ty := .named d.name (d.typeParams.map (·.arg)) [] (boundsEv d.typeParams)
      unless d.fixedLayout && d.union &&
          accepted (Kernel.check Q [] observe (.ty (storageType (image Q U)))) do
        throw { decl := d.name, rule := "layout.repr.common", detail := "a fixed union's observation must give a byte list for a snapshot and a range" }
    if d.phantom && (d.union || d.variants.length > 1) then
      throw { decl := d.name, rule := "types.class.phantom", detail := "an enum declared Phantom has more than one variant" }
    if d.phantom && !d.variants.all (·.2.all (isPhantom { P with scope := d.typeParams } ·)) then
      throw { decl := d.name, rule := "types.class.phantom", detail := "a payload of a type declared Phantom has a runtime representation" }
  -- A declared tag always distinguishes the variants, including at open types.
  for d in P.enums do
    let valid := match d.tag with
      | none => d.tagValues.isEmpty
      | some (.int w _ size) =>
        [8, 16, 32, 64].contains w && (!size || w == P.usize) &&
        !d.union && !d.phantom && !d.variants.isEmpty && d.tagValues.length == d.variants.length &&
        d.tagValues.all (fun n => decide (n < 2 ^ w)) && decide d.tagValues.Nodup
      | _ => false
    unless valid do
      throw { decl := d.name, rule := "layout.repr.tag", detail := "each variant needs a distinct bit pattern of the declared integer type" }
  for d in P.enums do
    if d.linear && d.plain then
      throw { decl := d.name, rule := "core.check.drop-def", detail := "a linear enum cannot be plain" }
    if d.copy && (!d.plain || d.linear) then
      throw { decl := d.name, rule := "core.check.copy", detail := "a type declared Copy has cleanup" }
  -- A `Drop` implementation's `drop` (`core.check.drop-def`): a function
  -- written `fn drop(self: &mut T, ..)` for the type at its own parameters,
  -- the logical ones among them, with the same bounds, of a type declared with cleanup unless the
  -- implementation is derived. It borrows what it
  -- needs, and may ask `Drop` of a parameter marked `?Discard`
  -- (`values.drop.param`).
  let drops := P.structs.map (fun d => (d.name, d.typeParams, d.indices, d.drop, d.plain, d.derivedDrop, d.closed))
    ++ P.enums.map (fun d => (d.name, d.typeParams, [], d.drop, d.plain, d.derivedDrop, d.closed))
  for (name, ps, indices, drop, plain, derived, closed) in drops do
    let some f := drop | continue
    let bad := fun (detail : String) =>
      (throw { decl := name, rule := "core.check.drop-def", detail } : Chk Unit)
    if plain != derived then bad "a type is declared with cleanup of its own where its Drop implementation is not derived"
    let some sig := P.fns.lookup f | bad "its drop is not a function of the program"
    let self : Ty := .named name (ps.map (·.arg)) (indices.map (.var ·.1)) (boundsEv ps)
    let binder := fun (q : TyParam) => (q.name, q.const, q.maybeLinear, q.maybeLocal, q.copy, q.literal, q.maybeForeign)
    let bounds := (sig.typeParams.zip ps).all fun (q, p) =>
      (q.anyLevel == p.anyLevel || (derived && p.anyLevel)) &&
      q.bounds.take p.bounds.length == p.bounds &&
        (q.bounds.drop p.bounds.length).all fun b =>
          q.maybeLinear && P.dropTrait.any (·.name == b.trait)
    unless sig.typeParams.map binder == ps.map binder && bounds do
      bad "its drop does not take the type's own type parameters, with the bounds the type declares"
    unless sig.generic == indices do
      bad "its drop does not take the type's own logical parameters"
    -- a drop is run without a call that would check what it marks
    unless sig.closed.all closed.contains do
      bad "its drop bounds a parameter Closed, which the type does not"
    unless sig.dropDef && sig.intrinsic.isNone && !sig.erased
        && (sig.params.head?.map (·.2)) == some (.mut, self)
        && (sig.params.drop 1).all (·.2.1 != .val)
        && sig.needs.isEmpty && sig.gives.isEmpty
        && (match sig.ret with | .owned _ => true | _ => false) do
      bad "its drop is not written `fn drop(self: &mut Self)`, with what it borrows after"
  let paramLists := P.structs.map (fun d => (d.name, d.typeParams)) ++ P.enums.map (fun d => (d.name, d.typeParams))
    ++ P.sigs.map (fun (n, s) => (n, s.typeParams))
  for (name, ps) in paramLists do
    if ps.any fun q => q.copy && q.maybeLinear then
      throw { decl := name, rule := "core.check.copy", detail := "a type parameter is both Copy and ?Discard" }
  for (name, sig) in P.fns do
    if let some i := sig.intrinsic then
      unless intrinsicOk i sig (isPhantom { P with scope := sig.typeParams }) (staticMutOf P) (cellOf P) && sharedPlaceOk P sig do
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
  -- read at its type parameters' logical variables, those of their bounds
  -- it names and a snapshot, of the model type, which names no model
  -- function
  for d in P.structs do
    if let some o := d.own then
      let fail := fun (detail : String) =>
        throw { decl := d.name, rule := "core.check.trait", detail }
      let fns := d.typeParams.map (modelFnName ·.name)
      if o.ty.anyVar (fns.contains ·) then
        fail "the model type names a model function"
      let P' := { P with scope := d.typeParams }
      let some s := shapeOfTy P' fuel (.named d.name (d.typeParams.map (·.arg))
          (d.indices.map (.var ·.1)) (boundsEv d.typeParams))
        | fail "the struct has no snapshot type"
      let args := d.typeParams.flatMap fun a =>
        if a.const then [KTm.var a.name, .var (fitsVar a.name)] else
        [KTm.var a.name, .var (modelName a.name), .var (modelFnName a.name), .var (layoutName a.name)] ++
          (exactNames a.name).map .var
      unless accepted (Kernel.check P' [("s", .snap s)] (apps (c o.fn) (args ++ o.bounds.map .var ++ [.var "s"])) (.ty o.ty)) do
        fail "the model definition does not read the struct's snapshot into its model type"
  -- `core.check.spare`: each condition on a number is proved of every
  -- snapshot of the struct
  for d in P.structs do
    let P' := { P with scope := d.typeParams }
    for k in d.conditions do
      let fail := fun (detail : String) =>
        throw { decl := d.name, rule := "core.check.spare", detail := s!"{k.field}: {detail}" }
      let some (.int w signed _) := (d.numberType k).map (normTy P')
        | fail "a condition is on a field that is no integer"
      let own := d.typeParams.map (·.arg)
      let indices := d.indices.map (.var ·.1)
      -- the struct as it is but for the type of the field
      let same := match k.given with
        | none => true
        | some (.named n args is _) => n == d.name && is == indices && args.length == own.length &&
          (own.zip args).all fun (p, a) => a == p || d.fields.lookup k.field == some p
        | some _ => false
      unless same do fail "a condition is at a type that is not the struct"
      let me := k.given.getD (.named d.name own indices (boundsEv d.typeParams))
      let some s := shapeOfTy P' fuel me | fail "the struct has no snapshot type"
      let (domain, range) := intParts w signed
      let number := apps (c "PSigma.fst" [1, 0]) [embed domain, embed range, .field (.var "%s") k.field]
      let some goal := k.prop (if signed then number else .app (c "Int.ofNat") number)
        | fail "the count of a shift in a bound may be negative"
      unless accepted (Kernel.check P' [("%s", .snap s)] k.proof (.ty goal)) do
        fail "the proof does not show that the field meets the condition"
  for (name, sig) in P.fns ++ (P.erasedFns.map fun e => (e.1, e.2.1)) do
    checkTupleSignature P name sig
  -- `core.check.logical-results`: the logical results are among the gives
  for (name, sig) in P.fns do
    if sig.cAbi && (P.bodies.lookup name).isSome then checkForeign P name sig
    if sig.results > sig.gives.length then
      throw { decl := name, rule := "core.check.call", detail := "more logical results than gives" }
  for d in P.statics do
    unless leadsOut P P.statics.length d.name do
      throw { decl := d.name, rule := "core.check.static", detail := "an address in it leads to no static, or back to one on the way" }
  for d in P.statics do
    let ty := normTy P d.ty
    let some stored := if d.mutable then staticMutOf P ty else some ty
      | throw { decl := d.name, rule := "core.check.static-mut", detail := "its place is not a `StaticMut`" }
    if d.mutable && d.shared then
      throw { decl := d.name, rule := "core.check.static", detail := "it is both shared and mutable" }
    -- every thread may use its place at once (`static.shared.class`)
    if d.shared && !holdsCell P ty then
      throw { decl := d.name, rule := "core.check.static", detail := "it is shared, and its type holds no cell" }
    if d.shared && !isSend P ty then
      throw { decl := d.name, rule := "core.check.static", detail := "it is shared, and its type must stay on one thread" }
    -- a copy would be another static with the same value
    if d.mutable && isCopy P ty then
      throw { decl := d.name, rule := "core.check.static-mut", detail := "its place can be copied" }
    unless isDiscardF P 64 stored do
      throw { decl := d.name, rule := "core.check.static", detail := "its value would never be consumed" }
    if d.thread && (d.mutable || d.shared) then
      throw { decl := d.name, rule := "core.check.static.made", detail := "thread-local storage has another storage class" }
    if let .run f x := d.init then
      let some R := Made.runType P { callee := .fn f }
        | throw { decl := d.name, rule := "core.check.run", detail := "the initializer does not stand on its own" }
      unless (d.mutable || d.shared || d.thread) && R == normTy P stored &&
          (!d.mutable || isSend P stored) && Made.shape P stored x do
        throw { decl := d.name, rule := "core.check.static.made", detail := "the type or data does not match the run" }
    else if let .error detail := datumValue P stored d.init (shared := d.shared || d.thread) then
      throw { decl := d.name, rule := "core.check.static", detail }
    unless staticAligned P ty do
      throw { decl := d.name, rule := "static.align", detail := s!"its type is aligned to more than {2 ^ staticAlignLog}" }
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
