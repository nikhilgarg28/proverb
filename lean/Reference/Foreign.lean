import Reference.Types

/-! Conservative foreign interfaces, from `trust.abi.definition`,
`trust.abi.values`, `trust.abi.type` and `trust.abi.checks`. Admission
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
must explicitly request extern representation. Aliases have been resolved. -/
def externValue (w : World) : Nat → Ty → Bool
  | 0, _ => false
  | _ + 1, .int _ | _ + 1, .float _ | _ + 1, .bool => true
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
    if (f.nodes needs).any (fun n => f.kind n == "ContractItem") then return some needs
  if let some gives := f.child s.node "Gives" then
    if (f.nodes gives).any (fun n => f.kind n == "ContractItem" && !f.has n "ProofType") then
      return some gives
  if s.retMode != .val then return some kw
  if let some (mode, _) := s.receiver then
    if mode != .val || !value w (s.owner.getD .unknown) then return some kw
  let ps := ((f.child s.node "Params").map f.nodes).getD #[]
  for p in s.params do
    if p.mode != .val || !value w p.ty then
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

/-! `env.birth`: only the module that declares a permission may say, in a
trusted declaration, that one appears or changes. A declaration whose types
have logical arguments is outside this reference, and with it the rule for
the allocator a `Fresh` goes back to (`env.fresh`). -/

/-- Whether code in file `here` could build an `a`: its module, or one
around it, declares `a`, or it sees every field (`mod.vis`). -/
private def seesFields (w : World) (a : Adt) (here : Nat) : Bool :=
  let (decl, use) := (w.files[a.file]!, w.files[here]!)
  let near := decl.pkg == use.pkg
  let within := near && decl.src.dirs.isPrefixOf use.src.dirs
  let sees (vis : Nat) := vis == 3 || within || (vis == 2 && near)
  sees (visibility decl.src a.node) && a.fields.all (sees ·.vis)

/-- Whether a `t` holds in place a type whose fields `here` does not see.
`around` are the types it is in, so a type that holds itself ends. -/
private partial def holdsSealed (w : World) (here : Nat) (exempt : List String)
    (around : List Ty) (t : Ty) : Bool :=
  let inside := holdsSealed w here exempt (t :: around)
  match t with
  | .tuple ts => ts.any inside
  | .array e _ | .slice e => inside e
  | .adt key args => match w.adts[key]? with
    | none => false
    | some a =>
      if around.contains t || around.length > w.adts.size then false
      else if hasClass w a.file a.node "Logical" ||
        exempt.any (w.lang.get? · == some key) then false
      else if !seesFields w a here then true
      else
        let held := a.fields.toList.map (·.ty) ++ a.variants.toList.flatMap (·.2)
        held.any fun t => inside (t.subst args.toArray)
  | _ => false

/-- The nodes at which a trusted declaration without a body gives or
changes a permission of another module (`P0290`). -/
def foreignPermissions (w : World) (sc : TyScope) (s : FnSig) : Array Nat := Id.run do
  let f := w.files[s.file]!.src
  if !f.has s.node "TrustedNote" || f.has s.node "Block" ||
    (w.lang.get? "start").any (w.fnOf[·]?.any fun i => w.fns[i]!.node == s.node && w.fns[i]!.file == s.file)
  then return #[]
  let roots := ["root.abort", "root.heap", "root.globals", "root.spawn"]
  let given := holdsSealed w s.file ("mem.fresh" :: "share" :: roots) []
  let changed := holdsSealed w s.file ("share" :: "suspend" :: roots) []
  let name := (f.child s.node "Ident").getD s.node
  let written := (f.child s.node "Ret").bind fun n =>
    (f.child n "NamedRet").orElse fun _ => (f.nodes n).find? (isType <| f.kind ·)
  let mut out := #[]
  if given s.ret then out := out.push (written.getD name)
  if let some (.mut, _) := s.receiver then
    if (s.writtenReceiver.orElse fun _ => s.owner).any changed then out := out.push name
  for p in s.params do
    if p.mode == .mut && changed p.ty then out := out.push p.decl
  for kind in ["Needs", "Gives"] do
    for entry in ((f.child s.node kind).map f.nodes).getD #[] do
      let some written := (f.nodes entry).find? (isType <| f.kind ·) | continue
      let (mode, ty) := modeTy w sc written
      if if kind == "Gives" then given ty else mode == .mut && changed ty then
        out := out.push entry
  return out

end Reference.Types
