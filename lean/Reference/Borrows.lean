import Proverb.GenericTypes
import Reference.ContractLookup

/-! RFC 0245, `perm.borrows`. Check an implementation's definition under its
own bounds, before substituting concrete arguments. The input is resolved:
aliases and known projections have been expanded. Lifetime names identify
binders. Neither parsing nor finding the trait evidence belongs to this step. -/
namespace Reference.Borrows

open Proverb ContractLookup

/-- Evidence in the declaration. A family key is an associated type with
its lifetime argument removed. The receiver, trait arguments and member
name remain part of its identity. The position in the table is the type
number used by `ContractLookup`. -/
inductive Evidence where
  | fungible (send : Bool)
  | borrows (copy send : Bool)

abbrev Bounds := List (Ty × Evidence)

/-- A candidate for `Borrows<'a>`. Ordinary types, including associated
types, go through `other`. Only the built-in tuple and Merged forms
introduce subgroups. -/
inductive Group where
  | ref (lifetime : String) (mode : Mode) (target : Ty)
  | tuple (parts : List Group)
  | merged (left right : Group)
  | other (ty : Ty)

structure Split where
  shared : Need
  exclusive : Need
  send : Bool
  deriving BEq, Repr, Inhabited

/-- Only unit is evidence that the exclusive half is absent. In particular
`Merged<(), ()>` has no leaves but is still a Merged. -/
def Split.copy (s : Split) : Bool := s.exclusive == .tuple []

private def unit : Need := .tuple []

/-- Keep tuple boundaries for lookup. An all-shared tuple has the unit
exclusive half, including when it contains other all-shared tuples. -/
private def tuple (parts : List Split) : Split :=
  ⟨.tuple (parts.map (·.shared)),
   if parts.all Split.copy then unit else .tuple (parts.map (·.exclusive)),
   parts.all (·.send)⟩

private def evidence (bounds : Bounds) (key : Ty) : Option (Evidence × Nat) := do
  let ((_, e), i) ← bounds.zipIdx.find? (fun ((t, _), _) => t == key)
  return (e, i)

/-- Keep the original order for lookup as well as the two projections for
lowering. In particular, an unknown group occupies just one place even
when both projections are present. -/
private structure Checked where
  halves : Split
  parts : Need

private partial def checkGroup (bounds : Bounds) (lifetime : String) : Group → Option Checked
  | .other .unit => some ⟨⟨unit, unit, true⟩, unit⟩
  | .ref l mode target => do
    guard (l == lifetime && !(Generics.indexVariables target).contains lifetime)
    let (.fungible send, i) ← evidence bounds target | none
    match mode with
    | .shr => return ⟨⟨.one i, unit, send⟩, .read i⟩
    | .mut => return ⟨⟨unit, .one i, send⟩, .one i⟩
    | .val => none
  | .other (.assoc tr receiver args indices name [.var l]) => do
    let family := Ty.assoc tr receiver args indices name []
    guard (l == lifetime && !(Generics.indexVariables family).contains lifetime)
    let (.borrows copy send, i) ← evidence bounds family | none
    return ⟨⟨.one i, if copy then unit else .one i, send⟩, if copy then .read i else .one i⟩
  | .tuple parts => do
    let children ← parts.mapM (checkGroup bounds lifetime)
    return ⟨tuple (children.map (·.halves)), .tuple (children.map (·.parts))⟩
  | .merged left right => do
    let a ← checkGroup bounds lifetime left
    let b ← checkGroup bounds lifetime right
    let halves := Split.mk (.tuple [a.halves.shared, b.halves.shared])
      (.merged a.halves.exclusive b.halves.exclusive) (a.halves.send && b.halves.send)
    return ⟨halves, .merged a.parts b.parts⟩
  | .other _ => none

/-- The two results are in separate mode spaces. For an unknown family
its number denotes the corresponding projection in each space. A Copy
bound fixes the exclusive projection to unit. No group is granted the
Fungible law on account of its parts. -/
def split (bounds : Bounds) (lifetime : String) (group : Group) : Option Split :=
  (checkGroup bounds lifetime group).map (·.halves)

/-- One call, after types and explicit argument labels have been resolved.
Each entry carries its own lifetime. A written slot supplies one place per
leaf in source order. `live` lists loans of leaves still in use, including
ordinary arguments. All type numbers come from the same bounds table. -/
def resolveEntries (bounds : Bounds) (scope needs : List (String × Group))
    (unnamed : List Nat := []) (written : List (Nat × List Held) := [])
    (live : List (Held × Mode) := []) :
    Option (List (Asked × Held)) := do
  let parts := fun (l, g) => (checkGroup bounds l g).map (·.parts)
  resolveParts (← scope.mapM parts) (← needs.mapM parts) unnamed written live

/-- Just the places, in argument order. -/
def lookup (bounds : Bounds) (scope needs : List (String × Group))
    (unnamed : List Nat := []) (written : List (Nat × List Held) := [])
    (live : List (Held × Mode) := []) : Option (List Held) :=
  (resolveEntries bounds scope needs unnamed written live).map (List.map Prod.snd)

end Reference.Borrows
