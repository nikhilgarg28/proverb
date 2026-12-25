import Reference.Types

/-! Foreign interfaces, from `trust.abi.definition`, `trust.abi.type`,
`trust.abi.checks`, and `foreign.value`, `foreign.borrow` and
`foreign.roots` for what crosses in a defined extern function. Admission
examines complete source types, before logical components can be erased.
This reference computes a verdict and source location; it inserts no checks.
-/
namespace Reference.Types
open Reference

private def bound (f : SFile) (n : Nat) (name : String) (negative : Bool := false) : Bool :=
  if name == "Logical" && !negative && f.isPermRecord n then true else
  match f.child n "Bounds" with
  | none => false
  | some b => (f.nodes b).any fun bd =>
      f.has bd "Bang" == negative && !f.has bd "Question" &&
      (f.nodes bd).any fun t => f.text t == name

/-- Fuel rejects recursive by-value layouts; all other nominal occurrences
must explicitly request extern representation. Aliases have been resolved.
Standard C has no 128-bit integer. -/
def externValue (w : World) : Nat → Ty → Bool
  | 0, _ => false
  | _ + 1, .int name => !name.endsWith "128"
  | _ + 1, .float _ | _ + 1, .bool | _ + 1, .char | _ + 1, .ptr _ => true
  | fuel + 1, .adt key _ => match w.adts[key]? with
    | none => false
    | some a =>
      let f := w.files[a.file]!.src
      f.has a.node "Extern" && a.kind == "StructItem" && a.generics.isEmpty &&
      a.copy && !bound f a.node "Discard" true && !bound f a.node "Logical" &&
      !a.fields.isEmpty && a.fields.all (fun field =>
        !field.logical && externValue w fuel field.ty)
  | _, _ => false

private def value (w : World) (t : Ty) : Bool := externValue w (w.adts.size + 1) t

/-- What a parameter may lend: with `&` a text, with `&` or `&mut` a slice of
values, and in every mode a value. -/
private def parameter (w : World) : Mode → Ty → Bool
  | .shr, .str => true
  | .shr, .slice t | .mut, .slice t | _, t => value w t

/-- An entry of `needs` that foreign code can lend: a root, with `&`. -/
private def lentRoot (w : World) (s : FnSig) (item : Nat) : Option Ty := do
  let f := w.files[s.file]!.src
  if f.has item "If" then none
  let t ← (f.nodes item).find? (fun t => isType (f.kind t))
  let (mode, ty) := modeTy w { file := s.file, generics := s.generics, selfTy := s.owner } t
  let .adt key [] := ty | none
  if mode == .shr && ["root.abort", "root.heap", "root.globals"].any (isLang w (.item key))
    then some ty else none

/-- First obstruction in a defined extern signature, in declaration order.
A pure gives proposition is a checked postcondition, not an input demand. -/
def externFunctionError (w : World) (s : FnSig) : Option Nat := Id.run do
  let f := w.files[s.file]!.src
  let some kw := f.child s.node "Extern" | return none
  if !f.has s.node "Block" then return none
  if s.logic || !s.generics.isEmpty then return some kw
  for kind in ["Needs", "Gives"] do
    if let some contract := f.child s.node kind then
      if f.has contract "Elided" then return some contract
  if let some needs := f.child s.node "Needs" then
    let mut lent : List Ty := []
    for item in f.nodes needs do
      if f.kind item != "ContractItem" then continue
      let some root := lentRoot w s item | return some item
      if lent.contains root then return some item
      lent := root :: lent
  if let some gives := f.child s.node "Gives" then
    if (f.nodes gives).any (fun n => f.kind n == "ContractItem" && !f.has n "ProofType") then
      return some gives
  if s.retMode != .val then return some kw
  if let some (mode, _) := s.receiver then
    if !parameter w mode (s.owner.getD .unknown) then return some kw
  let ps := ((f.child s.node "Params").map f.nodes).getD #[]
  for p in s.params do
    if !parameter w p.mode p.ty then
      let param := ps.find? (fun n => f.child n "Ident" == some p.decl)
      let ty := param.bind fun n => (f.nodes n).find? (fun t => isType (f.kind t))
      return some (ty.getD p.decl)
  if s.ret != unit && !value w s.ret then
    let ret := (f.child s.node "Ret").bind fun n =>
      (f.child n "NamedRet").orElse fun _ => (f.nodes n).find? (fun t => isType (f.kind t))
    return some (ret.getD kw)
  return none

/-- Annotated types are checked even when no function refers to them. -/
def externTypeErrors (w : World) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for fi in [0:w.files.size] do
    let f := w.files[fi]!.src
    for n in f.nodes 0 do
      if !f.has n "Extern" then continue
      let accepted := match f.kind n with
        | "StructItem" | "EnumItem" | "UnionItem" => value w (.adt (keyOf w.files[fi]! n) [])
        | "TypeItem" =>
          if f.has n "Generics" then false else
          match (f.nodes n).find? (fun t => isType (f.kind t)) with
          | none => false
          | some t => value w (readTy w { file := fi, generics := #[], selfTy := none } t)
        | "PermItem" | "PropItem" => false
        | _ => true
      if !accepted then out := out.push (fi, (f.child n "Ident").getD n)
  return out

end Reference.Types
