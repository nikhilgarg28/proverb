import Reference.Types

/-! Foreign interfaces, from `trust.abi.definition`, `trust.abi.type`,
`trust.abi.checks`, and `foreign.value`, `foreign.borrow`,
`foreign.borrow.result`, `foreign.object`, `foreign.callback`, `foreign.names`
and `foreign.roots` for what crosses in a defined extern function. Admission
examines complete source types, before logical components can be erased.
This reference computes a verdict and source location; it inserts no checks.
-/
namespace Reference.Types
open Reference

/-- The item is declared in an `import` block. -/
def isImported (f : SFile) (n : Nat) : Bool :=
  (f.nodes 0).any fun block => f.kind block == "ForeignBlock" &&
    ((f.child block "ItemList").map f.nodes).any (·.contains n)

private def bound (f : SFile) (n : Nat) (name : String) (negative : Bool := false) : Bool :=
  if name == "Logical" && !negative && f.isPermRecord n then true else
  match f.child n "Bounds" with
  | none => false
  | some b => (f.nodes b).any fun bd =>
      f.has bd "Bang" == negative && !f.has bd "Question" &&
      (f.nodes bd).any fun t => f.text t == name

/-- A declared struct or enum without parameters that has neither a C layout
nor a class that leaves nothing at run time. C sees its name alone. -/
private def object (w : World) (key : String) : Option Adt := do
  let a ← w.adts[key]?
  let f := w.files[a.file]!.src
  if ["StructItem", "EnumItem"].contains a.kind && !f.has a.node "Extern" &&
      a.generics.isEmpty && a.indices.isEmpty &&
      !hasClass w a.file a.node "Phantom" && !hasClass w a.file a.node "Logical"
    then some a else none

/-- std's `Foreign`, the right to one object that foreign code made and the duty to
end it (`foreign.own`). -/
def ownsForeign (w : World) (key : String) : Bool := isLang w (.item key) "foreign"

/-- std's `CStr`, text as C writes it, which crosses only behind `&`
(`foreign.borrow.text`). -/
private def cText (w : World) : Ty → Bool
  | .adt key _ => isLang w (.item key) "c.str"
  | _ => false

/-- A `Foreign` of anything but a text, which nobody ends (`foreign.own.cross`). -/
private def heldForeign (w : World) (key : String) (args : List Ty) : Bool :=
  ownsForeign w key && !args.any (cText w)

/-- The mode and the type of a parameter in a function pointer's type. -/
private def lentParam : Ty → Mode × Ty
  | .lent t true => (.mut, t)
  | .lent t false => (.shr, t)
  | t => (.val, t)

mutual
/-- Fuel rejects recursive by-value layouts; all other nominal occurrences
must explicitly request extern representation. Aliases have been resolved.
Standard C has no 128-bit integer. -/
partial def externValue (w : World) : Nat → Ty → Bool
  | 0, _ => false
  | _ + 1, .int name => !name.endsWith "128"
  | _ + 1, .float _ | _ + 1, .bool | _ + 1, .char | _ + 1, .ptr _ => true
  | fuel + 1, .fnPtr ps r true => crossesUnnamed w fuel .val (.fnPtr ps r true)
  | fuel + 1, .adt key _ => match w.adts[key]? with
    | none => false
    | some a =>
      let f := w.files[a.file]!.src
      f.has a.node "Extern" && a.generics.isEmpty &&
      a.copy && !bound f a.node "Discard" true && !bound f a.node "Logical" &&
      match a.kind with
      | "StructItem" => !a.fields.isEmpty && a.fields.all (fun field =>
          !field.logical && externValue w fuel field.ty)
      -- `foreign.value.enum`
      | "EnumItem" =>
        let (si, decl) := w.structSpecs.getD (a.file, a.node) (a.file, a.node)
        (w.files[si]!.src.declaredTag decl).isSome &&
          a.variants.all (·.2.all (externValue w fuel))
      | _ => false
  | _, _ => false

/-- What a callback takes or returns: C has a `void *` for a borrow, a `Box`
and a `Foreign`, whatever each points to (`foreign.callback.type`). -/
partial def crossesUnnamed (w : World) (fuel : Nat) (mode : Mode) (t : Ty) : Bool :=
  let held := match mode, t with
    | .val, .adt key [u] =>
      let pointer := match u with
        | .ptr _ | .fnPtr _ _ true => true
        | .adt k args => isLang w (.item k) "box" || heldForeign w k args
        | _ => false
      if pointer && isLang w (.item key) "option" then u else t
    | _, _ => t
  match mode, held with
  | .val, .fnPtr ps r true =>
    (ps.all fun p => crossesUnnamed w fuel (lentParam p).1 (lentParam p).2) &&
      (r == unit || crossesUnnamed w fuel .val r)
  | .val, .adt key args => isLang w (.item key) "box" || heldForeign w key args ||
      externValue w fuel held
  | .val, _ => externValue w fuel held
  | .shr, .str => true
  | _, .slice u => externValue w fuel u
  | _, .param _ | _, .tuple _ | _, .array .. => true
  | _, .adt key _ => (mode == .shr || !cText w t) && (w.adts[key]?).any fun a =>
      a.kind != "UnionItem" && !hasClass w a.file a.node "Phantom" &&
      !hasClass w a.file a.node "Logical"
  | _, _ => externValue w fuel t
end

private def value (w : World) (t : Ty) : Bool := externValue w (w.adts.size + 1) t

/-- std's `Box` of a plain value or of an object, which C holds as one pointer
(`foreign.own.cross`). -/
private def boxedObject (w : World) (key : String) : List Ty → Bool
  | t :: _ => isLang w (.item key) "box" && (value w t || match t with
    | .adt held [] => (object w held).isSome
    | _ => false)
  | [] => false

/-- What crosses by value as one pointer: a `Foreign`, a `Box`, and an `Option` of
either or of an address, null for `None` (`foreign.value`,
`foreign.own.cross`). -/
private def pointer (w : World) : Ty → Bool
  | .adt key args => heldForeign w key args || boxedObject w key args ||
      isLang w (.item key) "option" && match args with
      | [.ptr _] => true
      | [.fnPtr ps r true] => value w (.fnPtr ps r true)
      | [.adt key args] => heldForeign w key args || boxedObject w key args
      | _ => false
  | _ => false

/-- What may cross in a mode, in either direction: by value a plain value or
what is one pointer; with `&` a text; with `&` or `&mut` a plain value, a slice of them, or an
object. -/
private def crosses (w : World) : Mode → Ty → Bool
  | .val, t => pointer w t || value w t
  | .shr, .str => true
  | _, .slice t => value w t
  | .mut, .adt key args => !cText w (.adt key args) &&
      (value w (.adt key args) || (args.isEmpty && (object w key).isSome))
  | _, .adt key args => value w (.adt key args) || (args.isEmpty && (object w key).isSome)
  | _, t => value w t

/-- The root that an entry of `needs` of a defined extern function lends or
brings, the thread's `Current`, lent with `&`, or its `Suspend`, with `&mut`
(`foreign.roots`). -/
private def lentRoot (w : World) (s : FnSig) (item : Nat) : Option Ty := do
  let f := w.files[s.file]!.src
  if f.has item "If" then none
  let t ← (f.nodes item).find? (fun t => isType (f.kind t))
  let (mode, ty) := modeTy w { file := s.file, generics := s.generics, selfTy := s.owner } t
  let .adt key args := ty | none
  let is (lang : String) := isLang w (.item key) lang
  if is "current" then if mode == .shr then some ty else none
  else if !args.isEmpty then none
  else if is "suspend" then if mode == .mut then some ty else none
  else if mode != .mut && ["root.abort", "root.heap", "root.globals", "root.spawn", "root.deadlock"].any is
    then some ty else none

/-- Whether a parameter is a `ThreadId`, which a foreign caller doesn't write. -/
private def threadId (w : World) (s : FnSig) (g : Generic) : Bool := Id.run do
  if g.kind != .logical then return false
  let f := w.files[s.file]!.src
  let some bound := g.boundNodes[0]? | return false
  let some path := f.child bound "PathType" | return false
  match readTy w { file := s.file, generics := s.generics, selfTy := s.owner } path with
  | .adt key _ => return isLang w (.item key) "thread_id"
  | _ => return false

/-- Whether the type names the parameter `i` in any of its arguments. -/
private partial def names (i : Nat) : Ty → Bool
  | .param j => i == j
  | .adt _ ts | .tuple ts => ts.any (names i)
  | .array t _ | .slice t | .ptr t | .lent t _ => names i t
  | .fnPtr ps r _ => ps.any (names i) || names i r
  | _ => false

/-- First obstruction in a defined extern signature, in declaration order.
A pure gives proposition is a checked postcondition, not an input demand. -/
def externFunctionError (w : World) (s : FnSig) : Option Nat := Id.run do
  let f := w.files[s.file]!.src
  let some kw := f.child s.node "Extern" | return none
  if !f.has s.node "Block" then return none
  -- only a function that C knows by name has a signature in the header
  let exported := visibility f s.node == 3
  if s.logic || s.generics.any (fun g => !threadId w s g && (exported || g.kind != .type)) then
    return some kw
  let crosses := if exported then crosses w else crossesUnnamed w (w.adts.size + 1)
  for kind in ["Needs", "Gives"] do
    if let some contract := f.child s.node kind then
      if f.has contract "Elided" then return some contract
  if let some needs := f.child s.node "Needs" then
    let mut lent : List Ty := []
    let mut current := false
    for item in f.nodes needs do
      if f.kind item != "ContractItem" then continue
      let some root := lentRoot w s item | return some item
      -- a call runs on one thread
      if let .adt key _ := root then
        if isLang w (.item key) "current" then
          if current then return some item
          current := true
      if lent.contains root then return some item
      lent := root :: lent
  if exported then
    let entries := ((f.child s.node "Needs").map f.nodes).getD #[]
    let lent := entries.filterMap fun item =>
      if f.kind item == "ContractItem" then lentRoot w s item else none
    for h : i in [0:s.generics.size] do
      if threadId w s s.generics[i] then
        if !(s.params.any (fun p => names i p.ty) || lent.any (names i)) then return some kw
  if let some gives := f.child s.node "Gives" then
    if (f.nodes gives).any (fun n => f.kind n == "ContractItem" && !f.has n "ProofType") then
      return some gives
  if let some (mode, _) := s.receiver then
    if !crosses mode (s.owner.getD .unknown) then return some kw
  let ps := ((f.child s.node "Params").map f.nodes).getD #[]
  for p in s.params do
    if !crosses p.mode p.ty then
      let param := ps.find? (fun n => f.child n "Ident" == some p.decl)
      let ty := param.bind fun n => (f.nodes n).find? (fun t => isType (f.kind t))
      return some (ty.getD p.decl)
  if s.hasBorrowedGives || !s.retPlaces.isEmpty || !(s.retMode == .val && s.ret == unit) && !crosses s.retMode s.ret then
    let ret := (f.child s.node "Ret").bind fun n =>
      (f.child n "NamedRet").orElse fun _ => (f.nodes n).find? (fun t => isType (f.kind t))
    return some (ret.getD kw)
  return none

/-- The entries of the `extern fn` types in a type, at any depth, through the
fields of the `extern` structs in it. -/
private partial def callbackEntries (w : World) (t : Ty) :
    StateM (List String × List (Mode × Ty)) Unit := do
  match t with
  | .lent t _ | .slice t | .array t _ | .ptr t => callbackEntries w t
  | .tuple ts => ts.forM (callbackEntries w)
  | .adt key args =>
    args.forM (callbackEntries w)
    if let some a := w.adts[key]? then
      if w.files[a.file]!.src.has a.node "Extern" && !(← get).1.contains key then
        modify fun (seen, out) => (key :: seen, out)
        for field in a.fields do callbackEntries w field.ty
  | .fnPtr ps r true =>
    for p in ps do
      match p with
      | .entry t false =>
        let found := lentParam t
        modify fun (seen, out) => (seen, out ++ [found])
      | p => callbackEntries w p
    callbackEntries w r
  | _ => pure ()

/-- `foreign.roots.import`: a declaration that may call a function lists each
root that the function's type lists, in that mode or by value, and `&mut
Suspend`; and a parameter or a `Current` says which thread each of its
`ThreadId` parameters is (`foreign.thread.object`). The place of the first
that is missing. -/
def callbackRootsError (w : World) (s : FnSig) : Option Nat := Id.run do
  let f := w.files[s.file]!.src
  if !isImported f s.node then return none
  let sc : TyScope := { file := s.file, generics := s.generics, selfTy := s.owner }
  let own := (((f.child s.node "Needs").map f.nodes).getD #[]).toList.filterMap fun item =>
    if f.kind item != "ContractItem" then none else
    ((f.nodes item).find? (fun t => isType (f.kind t))).map (modeTy w sc)
  let roots := ["root.abort", "root.heap", "root.globals", "root.spawn", "root.deadlock",
    "suspend"]
  let ps := ((f.child s.node "Params").map f.nodes).getD #[]
  for p in s.params do
    let (_, _, entries) := (callbackEntries w p.ty |>.run ([], []))
    for (mode, t) in entries do
      let .adt key _ := t | continue
      if !roots.any (isLang w (.item key)) then continue
      if !own.any (fun (m, u) => u == t && (m == mode || m == .val)) then
        return some ((ps.find? (fun n => f.child n "Ident" == some p.decl)).getD p.decl)
  for h : i in [0:s.generics.size] do
    if threadId w s s.generics[i] then
      if !(s.params.any (fun p => names i p.ty) || own.any (fun (_, t) => names i t)) then
        return some ((f.child s.node "Ident").getD s.node)
  return none

/-- `foreign.borrow.result`: a declaration without a body returns `&mut` only if
it borrows something with `&mut`, a parameter or an entry of `needs`. -/
def exclusiveResultError (w : World) (s : FnSig) : Option Nat := do
  let f := w.files[s.file]!.src
  if !f.has s.node "TrustedNote" || f.has s.node "Block" then none
  if s.retMode != .mut && !s.retPlaces.contains .mut && !s.giveModes.contains .mut then none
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

/-- What C sees of the type names the type parameter `which`, or any: it sees
nothing of a permission or a logical type. -/
private partial def namesParam (w : World) (which : Option Nat := none) : Ty → Bool
  | .param i => which.all (· == i)
  | .adt key ts => !((w.adts[key]?).any fun a => hasClass w a.file a.node "Phantom" ||
      hasClass w a.file a.node "Logical") && ts.any (namesParam w which)
  | .tuple ts => ts.any (namesParam w which)
  | .array t _ | .slice t | .ptr t | .lent t _ => namesParam w which t
  | .fnPtr ps r _ => ps.any (namesParam w which) || namesParam w which r
  | _ => false

/-- Each type parameter in the type of a parameter is what `&`, `&mut` or a
`Box` points to, also in the type of a callback. -/
private partial def behindPointers (w : World) : Mode → Ty → Bool
  | .val, .adt key (t :: ts) =>
    if !namesParam w none (.adt key (t :: ts)) then true
    else if isLang w (.item key) "box" then
      ((t matches .param _) || !namesParam w none t) && !ts.any (namesParam w)
    else if ts.isEmpty then !(t matches .param _) && behindPointers w .val t
    else !(t :: ts).any (namesParam w)
  | .val, .fnPtr ps r true => !namesParam w none r &&
      ps.all fun p => behindPointers w (lentParam p).1 (lentParam p).2
  | .val, t => !namesParam w none t
  | _, .param _ => true
  | _, t => !namesParam w none t

/-- `foreign.callback`: a type parameter of an imported function stands only
behind a pointer and has no bound but `?Discard`, unless C sees nothing of it. -/
def importedParameterErrors (w : World) (s : FnSig) : Array Nat := Id.run do
  let f := w.files[s.file]!.src
  if s.logic || s.generics.all (·.kind == .logical) || !isImported f s.node then return #[]
  let needs := ((f.child s.node "Needs").map f.nodes).getD #[]
  let lent := needs.filterMap fun item => if f.kind item != "ContractItem" then none else
    ((f.nodes item).find? fun t => isType (f.kind t)).map fun t =>
      (modeTy w { file := s.file, generics := s.generics, selfTy := s.owner } t).2
  let mut out := #[]
  for (g, i) in s.generics.zipIdx do
    if g.kind == .logical then continue
    if g.kind == .const then out := out.push g.decl
    if !((s.params.map (·.ty) ++ lent).push s.ret).any (namesParam w (some i)) then continue
    out := out ++ g.boundNodes.filter fun b => !f.has b "Question"
  for p in s.params do
    if !behindPointers w p.mode p.ty then out := out.push p.decl
  if namesParam w none s.ret || lent.any (namesParam w) then
    out := out.push (((f.child s.node "Ret").orElse fun _ => f.child s.node "Ident").getD s.node)
  return out

/-- The object of foreign code that a type holds where a value stands
(`foreign.object.foreign`): itself or a part. A place of a type may be
borrowed, so `borrowed` asks for a part alone. -/
partial def heldObject (w : World) (borrowed : Bool) : Ty → Option String
  | .adt key args => match w.adts[key]? with
    | some a =>
      if a.foreignObject then if borrowed then none else some key
      else if hasClass w a.file a.node "Logical" then none
      -- it holds where the object is
      else if ownsForeign w key then args.findSome? (heldObject w true)
      else args.findSome? (heldObject w false)
    | none => args.findSome? (heldObject w false)
  | .ptr t | .lent t _ => heldObject w true t
  | .tuple ts => ts.findSome? (heldObject w false)
  | .array t _ | .slice t | .any _ t => heldObject w false t
  | .fnPtr ps r _ => (ps.findSome? (heldObject w false)).orElse fun _ => heldObject w false r
  | _ => none

/-- Whether the function's type parameter `i` may stand for an object of foreign
code: that of `Foreign`, in the implementations for it (`foreign.object.foreign`). -/
def mayStandForObject (w : World) (s : FnSig) (i : Nat) : Bool :=
  match s.owner with
  | some (.adt key args) => ownsForeign w key && args.contains (.param i)
  | _ => false

/-- A value whose snapshot is data (`foreign.object.fields`). -/
partial def isPlain (w : World) : Ty → Bool
  | .int _ | .float _ | .bool | .char | .ptr _ => true
  | .tuple ts => ts.all (isPlain w)
  | .array t _ | .slice t => isPlain w t
  | .adt key _ => (w.adts[key]?).any fun a => w.files[a.file]!.src.has a.node "Extern"
  | _ => false

/-- What a field of an object of foreign code may hold
(`foreign.object.fields`): numbers, snapshots of plain values, and logical
structs, enums and tuples of these. A type inside itself is data when its
other parts are. -/
partial def isData (w : World) (seen : List Ty) (t : Ty) : Bool :=
  if seen.contains t then true else
  let all := fun (ts : List Ty) => ts.all (isData w (t :: seen))
  match t with
  | .nat | .logicInt | .bool | .char | .int _ | .error | .param _ => true
  | .snap u => isPlain w u
  | .tuple ts => all ts
  | .adt key args => (w.adts[key]?).any fun a =>
      hasClass w a.file a.node "Logical" && (a.kind != "EnumItem" || !a.variants.isEmpty) &&
      all args && all (a.fields.toList.map (·.ty)) && a.variants.all (all ·.2)
  | _ => false

/-- Declarations that say more of an object than data for contracts
(`foreign.object.fields`, P0333), and those that need a value of one
(`foreign.object.foreign`, P0263). -/
def objectErrors (w : World) : Array (Nat × String × Nat) := Id.run do
  if !w.foreignObjects then return #[]
  let mut out := #[]
  let holds (borrowed : Bool) (t : Ty) : Bool := (heldObject w borrowed t).isSome
  for (_, a) in w.adts.toList do
    let f := w.files[a.file]!.src
    let names := ((f.child a.node "FieldList").map f.nodes).getD #[]
      |>.filter (f.kind · == "Field") |>.filterMap (f.child · "Ident")
    if a.foreignObject then
      if let some i := a.fields.findIdx? (!·.describes) then
        out := out.push (a.file, "P0333", names[i]?.getD a.node)
      else for (fl, i) in a.fields.zipIdx do
        if !isData w [] fl.ty then
          out := out.push (a.file, "P0333", names[i]?.getD a.node)
    else if hasClass w a.file a.node "Logical" then continue
    else
      for (fl, i) in a.fields.zipIdx do
        if !fl.logical && holds false fl.ty then
          out := out.push (a.file, "P0263", names[i]?.getD a.node)
      let variants := ((f.child a.node "VariantList").map f.nodes).getD #[] |>.filter (f.kind · == "Variant")
      for (v, n) in a.variants.toList.zip variants.toList do
        for t in v.2 do
          if holds false t then out := out.push (a.file, "P0263", n)
  for s in w.fns do
    if s.logic then continue
    let f := w.files[s.file]!.src
    for p in s.params do
      if holds (p.mode != .val) p.ty then out := out.push (s.file, "P0263", p.decl)
    if holds (s.retMode != .val || !s.retPlaces.isEmpty) s.ret then
      out := out.push (s.file, "P0263", (f.child s.node "Ret").getD s.node)
  for i in w.instances do
    let f := w.files[i.file]!.src
    let written := (f.nodes i.node).filter (fun c => isType (f.kind c))
    if holds false i.application.receiver || i.application.arguments.any (holds false) then
      out := out.push (i.file, "P0263", written.back?.getD i.node)
  return out

/-- A `Foreign` of a type that no import declares, or of plain data that no claim
lets every thread end, wherever it is written outside std (`foreign.own`,
`foreign.thread.object`, P0335). -/
def ownErrors (w : World) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for (tf, fi) in w.files.zipIdx do
    if tf.standard then continue
    let f := tf.src
    for n in [0:f.elems.size] do
      if f.kind n != "PathType" then continue
      let (names, arguments) := segments f n
      let owner := match names.back?.bind (tf.names[·]?) with
        | some (.item key) => ownsForeign w key
        | _ => false
      if !owner then continue
      let #[t] := argNodes f arguments | continue
      let declared := match readTy w { file := fi, generics := #[], selfTy := none } t with
        | .adt key _ => (w.adts[key]?).any fun d =>
            d.imported && (d.foreignObject || w.files[d.file]!.src.has d.node "TrustedNote")
        | .error => true
        | _ => false
      if !declared then out := out.push (fi, t)
  return out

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
  | .adt key args =>
    if isLang w (.item key) "box" then
      let (name, which) := behind "Box" (args.headD unit)
      (name, args.tail.foldl (fun s t => s ++ " " ++ (cName w t).2) which)
    else if ownsForeign w key then behind "Foreign" (args.headD unit)
    else if isLang w (.item key) "option" then many "Option" args
    else (((w.adts[key]?).map (·.name)).getD "", key)
  | .fnPtr ps r _ => many "Fn" (ps ++ [r])
  | .lent .str false => ("Str", "Str")
  | .lent (.slice t) exclusive => many (if exclusive then "SliceMut" else "Slice") [t]
  | .lent t exclusive => behind (if exclusive then "RefMut" else "Ref") t
  | t => if t == unit then ("unit", "unit") else ("", "")
where
  many (name : String) (ts : List Ty) : String × String :=
    ts.foldl (fun (n, k) t => let (m, j) := cName w t; (s!"{n}_{m}", s!"{k}_{j}")) (name, name)
  behind (name : String) (t : Ty) : String × String :=
    let named := value w t || match t with
      | .adt key [] => (object w key).isSome
      | _ => false
    if named then many name [t] else (s!"{name}_void", s!"{name}_void")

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
      | "EnumItem" =>
        let key := keyOf w.files[fi]! n
        taken := taken.push (ident, f.text ident, key, true, true)
        for (variant, _) in ((w.adts[key]?).map (·.variants)).getD #[] do
          taken := taken.push (ident, s!"{f.text ident}_{variant}", s!"{key}_{variant}", false, true)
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
          let ty := match ty with
            | .adt key [t] => if isLang w (.item key) "option" then t else ty
            | _ => ty
          -- the object that a box holds is named as a borrowed one
          let (seen, ty) := match ty with
            | .adt key (t :: _) => if isLang w (.item key) "box" then (true, t) else (mode != Mode.val, ty)
            | _ => (mode != Mode.val, ty)
          if !seen then continue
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
  let roots := ["root.abort", "root.heap", "root.globals", "root.spawn", "root.deadlock"]
  let given := holdsSealed w s.file ("mem.fresh" :: "share" :: "foreign" :: "c.str" :: roots) []
  let changed := holdsSealed w s.file ("share" :: "suspend" :: roots) []
  let name := (f.child s.node "Ident").getD s.node
  let written := (f.child s.node "Ret").bind fun n =>
    (f.child n "NamedRet").orElse fun _ => (f.nodes n).find? (isType <| f.kind ·)
  let mut out := #[]
  -- an imported function gives back a `Box` that it was given (`foreign.frame`)
  let imported := isImported f s.node
  let box : Ty → Bool
    | .adt key _ => isLang w (.item key) "box"
    | _ => false
  let boxed := imported && (box s.ret || match s.ret with
    | .adt key [t] => isLang w (.item key) "option" && box t
    | _ => false)
  if given s.ret && !boxed then out := out.push (written.getD name)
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
