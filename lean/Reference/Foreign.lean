import Reference.Types

/-! Foreign interfaces, from `trust.abi.definition`, `trust.abi.type`,
`trust.abi.checks`, and `foreign.value`, `foreign.borrow`,
`foreign.borrow.result`, `foreign.object`, `foreign.names` and `foreign.roots`
for what crosses in a defined extern function. Admission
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

/-- A declared struct or enum without parameters that has neither a C layout
nor a class that leaves nothing at run time. C sees its name alone. -/
private def object (w : World) (key : String) : Option Adt := do
  let a ← w.adts[key]?
  let f := w.files[a.file]!.src
  if ["StructItem", "EnumItem"].contains a.kind && !f.has a.node "Extern" &&
      a.generics.isEmpty && a.indices.isEmpty &&
      !hasClass w a.file a.node "Phantom" && !hasClass w a.file a.node "Logical"
    then some a else none

/-- What may cross in a mode, in either direction: by value a plain value;
with `&` a text; with `&` or `&mut` a plain value, a slice of them, or an
object. -/
private def crosses (w : World) : Mode → Ty → Bool
  | .val, t => value w t
  | .shr, .str => true
  | _, .slice t => value w t
  | _, .adt key args => value w (.adt key args) || (args.isEmpty && (object w key).isSome)
  | _, t => value w t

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
  if let some (mode, _) := s.receiver then
    if !crosses w mode (s.owner.getD .unknown) then return some kw
  let ps := ((f.child s.node "Params").map f.nodes).getD #[]
  for p in s.params do
    if !crosses w p.mode p.ty then
      let param := ps.find? (fun n => f.child n "Ident" == some p.decl)
      let ty := param.bind fun n => (f.nodes n).find? (fun t => isType (f.kind t))
      return some (ty.getD p.decl)
  if !s.retPlaces.isEmpty || !(s.retMode == .val && s.ret == unit) && !crosses w s.retMode s.ret then
    let ret := (f.child s.node "Ret").bind fun n =>
      (f.child n "NamedRet").orElse fun _ => (f.nodes n).find? (fun t => isType (f.kind t))
    return some (ret.getD kw)
  return none

/-- `foreign.borrow.result`: a declaration without a body returns `&mut` only if
it borrows something with `&mut`, a parameter or an entry of `needs`. -/
def exclusiveResultError (w : World) (s : FnSig) : Option Nat := do
  let f := w.files[s.file]!.src
  if !f.has s.node "TrustedNote" || f.has s.node "Block" then none
  if s.retMode != .mut && !s.retPlaces.contains .mut then none
  if (s.receiver.map (·.1)) == some .mut || s.params.any (·.mode == .mut) then none
  let needs := ((f.child s.node "Needs").map f.nodes).getD #[]
  let lends := needs.any fun item => f.kind item == "ContractItem" &&
    match (f.nodes item).find? (fun t => isType (f.kind t)) with
    | some t => (modeTy w { file := s.file, generics := s.generics, selfTy := s.owner } t).1 == .mut
    | none => false
  if lends then none
  let ret := (f.child s.node "Ret").bind fun n =>
    (f.child n "NamedRet").orElse fun _ => (f.nodes n).find? (fun t => isType (f.kind t))
  return ret.getD s.node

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

/-- A plain value's type inside a longer C name. The second name also tells
apart two declarations of one name. -/
private partial def cName (w : World) : Ty → String × String
  | .int n => (n, n)
  | .float n => (s!"f{n}", s!"f{n}")
  | .bool => ("bool", "bool")
  | .char => ("char", "char")
  | .ptr t =>
    let (name, which) := if value w t then cName w t else ("void", "void")
    (s!"Ptr_{name}", s!"Ptr_{which}")
  | .adt key _ => (((w.adts[key]?).map (·.name)).getD "", key)
  | _ => ("", "")

/-- `foreign.names`: the declarations whose name the C header already gives to
something else. A type has its tag; one with a layout, and a function, has an
ordinary name as well. -/
def externNameErrors (w : World) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut tags : Std.HashMap String String := {}
  let mut plain : Std.HashMap String String := {}
  for fi in [0:w.files.size] do
    let f := w.files[fi]!.src
    for n in f.nodes 0 do
      if !f.has n "Extern" || visibility f n != 3 then continue
      let ident := (f.child n "Ident").getD n
      let own := s!"{fi}:{n}"
      -- position, C name, what it is, whether it is a type, whether it has
      -- an ordinary name
      let mut taken : Array (Nat × String × String × Bool × Bool) := #[]
      match f.kind n with
      | "StructItem" | "TypeItem" => taken := taken.push (ident, f.text ident, keyOf w.files[fi]! n, true, true)
      | "FnItem" =>
        taken := taken.push (ident, f.text ident, own, false, true)
        let some s := w.fns.find? (fun s => s.file == fi && s.node == n) | continue
        let ps := ((f.child n "Params").map f.nodes).getD #[]
        let at_ (p : Param) : Nat :=
          let param := ps.find? (fun m => f.child m "Ident" == some p.decl)
          (param.bind fun m => (f.nodes m).find? (fun t => isType (f.kind t))).getD p.decl
        let ret := ((f.child n "Ret").bind fun m =>
          (f.child m "NamedRet").orElse fun _ => (f.nodes m).find? (fun t => isType (f.kind t))).getD ident
        for (mode, ty, pos) in s.params.toList.map (fun p => (p.mode, p.ty, at_ p)) ++ [(s.retMode, s.ret, ret)] do
          if mode == .val then continue
          if let .adt key [] := ty then
            if let some a := object w key then taken := taken.push (pos, a.name, key, true, false)
        match s.retMode, s.ret with
        | .shr, .str => taken := taken.push (ret, "Str", "Str", true, true)
        | .val, _ => pure ()
        | mode, .slice t =>
          let slice := if mode == .mut then "SliceMut" else "Slice"
          let (name, which) := cName w t
          taken := taken.push (ret, s!"{slice}_{name}", s!"{slice}_{which}", true, true)
        | _, _ => pure ()
      | _ => pure ()
      for (pos, name, which, isType, ordinary) in taken do
        let tagTaken := isType && (tags[name]?).any (· != which)
        if tagTaken then out := out.push (fi, pos); continue
        if isType then tags := tags.insert name which
        if ordinary then
          if (plain[name]?).any (· != which) then out := out.push (fi, pos)
          else plain := plain.insert name which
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
  let roots := ["root.abort", "root.heap", "root.globals"]
  let given := holdsSealed w s.file ("mem.fresh" :: "share" :: roots) []
  let changed := holdsSealed w s.file ("share" :: roots) []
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
