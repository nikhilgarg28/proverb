import Reference.Cst

/-!
Name resolution, written from chapter 16 of the specification and the
choices `compiler/crates/resolve/RESOLUTION.md` lists where the
specification is silent. For each name a program uses it says what the
name refers to, and it reports the errors of the rules it covers.

A name is looked for, in order: among the locals in scope, innermost
first; among what the file imports; among the declarations of the file's
module the file can see; among the primitive types; and among the names of
the prelude (`mod.prelude`). A later name of a path is a member of what the
name before it refers to.

This is tooling. It is not part of what is proved, and its functions need
not be total.
-/

namespace Reference.Resolve

open Reference

/-! ## The names of `std` the specification declares -/

/-- `types.primitive`. -/
def primitives : List String :=
  ["i8", "i16", "i32", "i64", "isize", "u8", "u16", "u32", "u64", "usize",
   "bool", "f32", "f64", "char", "str"]

/-- `mod.std.builtin`: a name, and its module of `std`. -/
def builtin : List (String × String) :=
  primitives.map (·, "prim") ++
  [("Ptr", "mem"), ("size_of", "mem"), ("align_of", "mem"),
   ("Copy", "class"), ("Discard", "class"), ("Logical", "class"),
   ("Nat", "logical"), ("Int", "logical"), ("Seq", "logical"), ("Set", "logical"),
   ("Prop", "logical"), ("Snap", "logical"), ("Held", "logical"),
   ("model", "logical"), ("snap", "logical"), ("final", "logical")]

/-- `mod.prelude`: a name, and the module of `std` that declares it. -/
def prelude : List (String × String) :=
  [("Option", "option"), ("Some", "option"), ("None", "option"),
   ("Result", "result"), ("Ok", "result"), ("Err", "result"),
   ("Vec", "vec"), ("String", "text"), ("Box", "boxed"),
   ("Ptr", "mem"), ("size_of", "mem"), ("align_of", "mem"),
   ("Copy", "class"), ("Discard", "class"), ("Drop", "class"), ("Logical", "class"),
   ("PartialEq", "cmp"), ("Eq", "cmp"), ("PartialOrd", "cmp"), ("Ord", "cmp"),
   ("Clone", "clone"), ("Hash", "hash"), ("Debug", "fmt"),
   ("Iterator", "iter"), ("Iterate", "iter"), ("IterateMut", "iter"), ("Consume", "iter"),
   ("assert", "ops"), ("unreachable", "ops"),
   ("Nat", "logical"), ("Int", "logical"), ("Seq", "logical"), ("Set", "logical"),
   ("Prop", "logical"), ("Snap", "logical"), ("Held", "logical"), ("Model", "logical"),
   ("model", "logical"), ("snap", "logical"), ("final", "logical"),
   ("Lifetime", "lifetime")]

/-- The error codes this reference reports. The comparison leaves out the
others. -/
def codes : List String :=
  ["P0100", "P0101", "P0102", "P0103", "P0104", "P0108", "P0110", "P0111"]

def itemKinds : List String :=
  ["FnItem", "StructItem", "EnumItem", "UnionItem", "InterfaceItem", "TypeItem",
   "ConstItem", "StaticItem", "PropItem", "PermItem"]

def patternKinds : List String :=
  ["WildPat", "IdentPat", "LitPat", "RefPat", "TuplePat", "PathPat",
   "TupleStructPat", "StructPat", "RestPat", "WitnessPat"]

def isPattern (k : String) : Bool := patternKinds.contains k

/-! ## The world: packages, modules, files and declarations -/

/-- `mod.vis`. -/
inductive Vis | file | modl | pkg | pub
  deriving BEq, Inhabited

structure Item where
  name : String
  kind : String
  vis : Vis
  file : Nat
  node : Nat
  /-- the token of its name -/
  nameTok : Nat
  module : Nat
  variants : Array String
  /-- whether each variant holds nothing -/
  units : Array Bool
  deriving Inhabited

structure Module where
  pkg : Nat
  path : Array String
  children : Array (String × Nat)
  deriving Inhabited

structure WFile where
  pkg : Nat
  module : Nat
  src : SFile
  deriving Inhabited

structure World where
  pkgs : Array SPackage
  roots : Array Nat
  modules : Array Module
  files : Array WFile
  items : Array Item
  std : Option Nat
  planned : Array (String × String)
  deriving Inhabited

/-- What a name refers to. -/
inductive Def
  | item (i : Nat)
  | variant (i : Nat) (v : Nat)
  | module (m : Nat)
  | loc (decl : Nat) (kind : String)
  | builtin (m n : String)
  | planned (m n : String)
  | selfType
  | member
  | unresolved
  deriving BEq, Inhabited

def visOf (f : SFile) (i : Nat) : Vis :=
  match f.child i "Vis" with
  | none => .file
  | some v =>
    let words := (f.children v).map f.text
    if words.contains "mod" then .modl
    else if words.contains "pkg" then .pkg
    else .pub

/-- The token naming a declaration: its first name, after `perm`, which is
a keyword only there. -/
def nameTokOf (f : SFile) (i : Nat) : Option Nat :=
  let names := (f.children i).filter (fun j => f.kind j == "Ident")
  if f.kind i == "PermItem" then names[1]? else names[0]?

/-- The variants of an enum or union, or the constructors of a
proposition, each with whether it holds nothing. -/
def variantsOf (f : SFile) (i : Nat) : Array (String × Bool) :=
  match f.child i "VariantList" with
  | some l =>
    ((f.children l).filter (fun v => f.kind v == "Variant")).filterMap fun v =>
      (f.child v "Ident").map fun n => (f.text n, !(f.has v "TupleType"))
  | none =>
    ((f.children i).filter (fun c => f.kind c == "PropCtor")).filterMap fun c =>
      (f.child c "Ident").map fun n => (f.text n, !(f.has c "Params"))

/-- The module of a package at a list of directories, made if new
(`mod.no-declaration`). -/
def moduleAt (w : World) (pkg : Nat) (dirs : List String) : World × Nat := Id.run do
  let mut w := w
  let mut m := w.roots[pkg]!
  for d in dirs do
    match w.modules[m]!.children.find? (·.1 == d) with
    | some (_, c) => m := c
    | none =>
      let c := w.modules.size
      let path := w.modules[m]!.path.push d
      let mods := (w.modules.push { pkg, path, children := #[] }).modify m
        (fun md => { md with children := md.children.push (d, c) })
      w := { w with modules := mods }
      m := c
  return (w, m)

def build (pkgs : Array SPackage) (planned : Array (String × String)) : World := Id.run do
  let mut w : World := { pkgs, roots := #[], modules := #[], files := #[], items := #[],
                         std := none, planned }
  for pi in [0:pkgs.size] do
    let p := pkgs[pi]!
    let root : Module := { pkg := pi, path := #[p.name], children := #[] }
    w := { w with roots := w.roots.push w.modules.size, modules := w.modules.push root }
    if p.standard && w.std.isNone then w := { w with std := some pi }
  for pi in [0:pkgs.size] do
    for f in pkgs[pi]!.files do
      let (w', m) := moduleAt w pi f.dirs
      w := w'
      let fi := w.files.size
      let wf : WFile := { pkg := pi, module := m, src := f }
      w := { w with files := w.files.push wf }
      for c in f.nodes 0 do
        if itemKinds.contains (f.kind c) then
          if let some n := nameTokOf f c then
            let vs := variantsOf f c
            let it : Item :=
              { name := f.text n, kind := f.kind c, vis := visOf f c, file := fi, node := c,
                nameTok := n, module := m, variants := vs.map (·.1), units := vs.map (·.2) }
            w := { w with items := w.items.push it }
  return w

namespace World

def stdModule (w : World) (name : String) : Option Nat := do
  let s ← w.std
  (w.modules[w.roots[s]!]!.children.find? (·.1 == name)).map (·.2)

/-- The name of a module of `std`: `mem` for `std::mem`. -/
def stdName (w : World) (m : Nat) : Option String :=
  if w.std == some w.modules[m]!.pkg && w.modules[m]!.path.size == 2 then
    some w.modules[m]!.path[1]!
  else none

/-- A package by the name an import begins with. `std` is the standard
library, whatever else is so named (`mod.std`). -/
def package (w : World) (name : String) : Option Nat :=
  if name == "std" && w.std.isSome then w.std
  else (List.range w.pkgs.size).find? (fun i => w.pkgs[i]!.name == name)

/-- Whether a declaration can be seen from a file (`mod.vis`). -/
def visible (w : World) (it : Item) (file : Nat) : Bool :=
  let fm := w.files[file]!.module
  match it.vis with
  | .file => it.file == file
  | .modl => it.module == fm
  | .pkg => w.modules[it.module]!.pkg == w.modules[fm]!.pkg
  | .pub => true

/-- The declarations of a module with a name. -/
def named (w : World) (m : Nat) (name : String) : List Nat :=
  (List.range w.items.size).filter fun i => w.items[i]!.module == m && w.items[i]!.name == name

/-- A name of a module of `std` declared with no source: by the
specification, or still to be written. -/
def byRule (w : World) (m : Nat) (name : String) : Option Def := do
  let sm ← w.stdName m
  if builtin.contains (name, sm) then some (.builtin sm name)
  else if w.planned.contains (name, sm) then some (.planned sm name)
  else none

/-- What each name of the prelude refers to: a declaration of its module, a
variant of an enum of its module, or a name declared by rule. -/
def preludeDefs (w : World) : List (String × Def) :=
  prelude.filterMap fun (name, m) => do
    let sm ← w.stdModule m
    match w.named sm name with
    | i :: _ => some (name, .item i)
    | [] =>
      let inModule := (List.range w.items.size).filter (fun i => w.items[i]!.module == sm)
      let variant := inModule.findSome? fun i =>
        let it := w.items[i]!
        if it.kind == "EnumItem" then (it.variants.findIdx? (· == name)).map (Def.variant i)
        else none
      match variant with
      | some d => some (name, d)
      | none => (w.byRule sm name).map (name, ·)

/-- A declaration, as the comparison writes it. -/
def itemKey (w : World) (i : Nat) : String :=
  let it := w.items[i]!
  let f := w.files[it.file]!
  s!"{w.pkgs[f.pkg]!.name}/{f.src.path}#{it.node}"

def render (w : World) : Def → String
  | .item i => s!"item {w.itemKey i}"
  | .variant i v => s!"variant {w.itemKey i}#{v}"
  | .module m => s!"module {"::".intercalate w.modules[m]!.path.toList}"
  | .loc d k => s!"local {d} {k}"
  | .builtin m n => s!"builtin {m}::{n}"
  | .planned m n => s!"planned {m}::{n}"
  | .selfType => "Self"
  | .member => "member"
  | .unresolved => "unresolved"

end World

/-! ## Walking a file -/

structure Ctx where
  w : World
  fi : Nat
  f : SFile
  prelude : List (String × Def)
  deriving Inhabited

structure St where
  /-- whether `Self` means something: inside an interface or an
  implementation -/
  selfType : Bool := false
  /-- the scopes, innermost first; in each, the latest last -/
  scopes : List (Array (String × Def)) := [#[]]
  imports : Array (String × Def) := #[]
  uses : Array (Nat × Def) := #[]
  errors : Array (String × Nat) := #[]
  /-- the names not found, each with its first use -/
  missing : Array (String × Nat) := #[]
  unsupported : Array String := #[]

abbrev M := ReaderT Ctx (StateM St)

def report (code : String) (tok : Nat) : M Unit := do
  let f := (← read).f
  modify fun s => { s with errors := s.errors.push (code, f.line tok) }

def unsupported (what : String) : M Unit :=
  modify fun s => if s.unsupported.contains what then s
    else { s with unsupported := s.unsupported.push what }

def use (tok : Nat) (d : Def) : M Unit :=
  modify fun s => { s with uses := s.uses.push (tok, d) }

def push : M Unit := modify fun s => { s with scopes := #[] :: s.scopes }

def pop : M Unit := modify fun s => { s with scopes := s.scopes.tail }

def declare (name : String) (d : Def) : M Unit :=
  modify fun s => match s.scopes with
    | sc :: rest => { s with scopes := sc.push (name, d) :: rest }
    | [] => { s with scopes := [#[(name, d)]] }

/-- Declare the names of one list: the parameters of a function, the
generic parameters of a declaration, the names of one pattern. A name may
not repeat in it (`P0101`). -/
def declareAll (names : Array (String × Nat × String)) : M Unit := do
  let mut seen : Array String := #[]
  for (n, tok, kind) in names do
    if n != "_" then
      if seen.contains n then report "P0101" tok
      seen := seen.push n
      declare n (.loc tok kind)

/-- A name that is not found (`P0100`): reported once in the file, at its
first use. -/
def notFound (name : String) (tok : Nat) : M Unit :=
  modify fun s => match s.missing.findIdx? (·.1 == name) with
    | some i => if tok < s.missing[i]!.2 then { s with missing := s.missing.set! i (name, tok) } else s
    | none => { s with missing := s.missing.push (name, tok) }

def lookupLocal (name : String) : M (Option Def) := do
  for sc in (← get).scopes do
    if let some (_, d) := sc.reverse.find? (·.1 == name) then return some d
  return none

/-- A declaration of a module by name, as the file sees it: the first it
can see. -/
def inModule (m : Nat) (name : String) : M (Option Def) := do
  let c ← read
  return ((c.w.named m name).find? (fun i => c.w.visible c.w.items[i]! c.fi)).map Def.item

/-- A declaration of a module the file cannot see. -/
def hidden (m : Nat) (name : String) : M (Option Nat) := do
  let c ← read
  return (c.w.named m name).head?

/-- The first name of a path. A declaration of the module hides a standard
name even where the file cannot see it (`mod.prelude`), and is then not
visible (`P0102`). In a pattern (`quiet`) a declaration the file cannot see
is passed over. -/
def lookup (name : String) (tok : Nat) (quiet : Bool := false) : M (Option Def) := do
  if let some d ← lookupLocal name then return some d
  if let some (_, d) := (← get).imports.find? (·.1 == name) then return some d
  let c ← read
  let here := c.w.files[c.fi]!.module
  if let some d ← inModule here name then return some d
  if !quiet then
    if let some i ← hidden here name then
      report "P0102" tok
      return some (.item i)
  if primitives.contains name then return some (.builtin "prim" name)
  if let some (_, d) := c.prelude.find? (·.1 == name) then return some d
  return none

/-- A later name of a path: a member of what the name before it refers to. -/
def memberOf (prev : Def) (name : String) (tok : Nat) : M Def := do
  let c ← read
  match prev with
  | .module m =>
    if let some d ← inModule m name then return d
    if let some d := c.w.byRule m name then return d
    if let some (_, cm) := c.w.modules[m]!.children.find? (·.1 == name) then return .module cm
    if let some i ← hidden m name then
      report "P0102" tok
      return .item i
    notFound name tok
    return .unresolved
  | .item i =>
    let it := c.w.items[i]!
    if it.kind == "EnumItem" || it.kind == "UnionItem" || it.kind == "PropItem" then
      match it.variants.findIdx? (· == name) with
      | some v => return .variant i v
      | none => return .member
    else return .member
  | .unresolved => return .unresolved
  | _ => return .member

/-- A path, given the tokens of its names. -/
def path (segs : Array Nat) : M Def := do
  let f := (← read).f
  let mut prev : Def := .unresolved
  for k in [0:segs.size] do
    let tok := segs[k]!
    let name := f.text tok
    let d ← if k == 0 then do
        if f.kind tok == "SelfUpper" then do
          if (← get).selfType then pure Def.selfType
          else do
            -- reported at each use, not once in the file
            report "P0100" tok
            pure Def.unresolved
        else match (← lookup name tok) with
          | some d => pure d
          | none => do
            notFound name tok
            pure Def.unresolved
      else memberOf prev name tok
    use tok d
    prev := d
  return prev

/-- A name that is a value or a type, not a module (`P0108`). -/
def notModule (d : Def) (tok : Nat) : M Unit := do
  if let .module _ := d then report "P0108" tok

/-- The names of a pattern written as bare tokens: `Shape::Square`. -/
def patPath (n : Nat) : M Unit := do
  let f := (← read).f
  let toks := (f.children n).toList.takeWhile
    (fun t => ["Ident", "SelfUpper", "ColonColon"].contains (f.kind t))
  let segs := (toks.filter (fun t => f.kind t != "ColonColon")).toArray
  if segs.isEmpty then return
  notModule (← path segs) segs.back!

/-- A pattern: the names it binds, with their tokens. The names it matches
against are recorded as uses (choice 4). -/
partial def pattern (n : Nat) (kind : String) : M (Array (String × Nat × String)) := do
  let c ← read
  let f := c.f
  let sub : M (Array (String × Nat × String)) := do
    let mut out := #[]
    for x in f.nodes n do out := out ++ (← pattern x kind)
    return out
  match f.kind n with
  | "IdentPat" =>
    let some tok := f.child n "Ident" | sub
    let name := f.text tok
    let matched ← do
      match (← lookup name tok (quiet := true)) with
      | some (.item i) =>
        let k := c.w.items[i]!.kind
        pure (if k == "ConstItem" || k == "StaticItem" then some (Def.item i) else none)
      | some (.variant i v) =>
        pure (if c.w.items[i]!.units[v]! then some (Def.variant i v) else none)
      | _ => pure none
    match matched with
    | some d =>
      use tok d
      return #[]
    | none => return #[(name, tok, kind)] ++ (← sub)
  | "PathPat" =>
    patPath n
    return #[]
  | "TupleStructPat" =>
    patPath n
    sub
  | "StructPat" =>
    patPath n
    let mut out := #[]
    for fp in f.nodes n do
      if f.kind fp == "FieldPat" then
        match (f.nodes fp)[0]? with
        | some p => out := out ++ (← pattern p kind)
        | none =>
          if let some tok := f.child fp "Ident" then out := out.push (f.text tok, tok, kind)
    return out
  | "WitnessPat" =>
    let mut out ← sub
    for t in f.children n do
      if f.kind t == "Ident" then out := out.push (f.text t, t, "held")
    return out
  | _ => sub

mutual

/-- A path written as `PathSeg` nodes, in an expression or a type. -/
partial def segPath (n : Nat) : M Unit := do
  let f := (← read).f
  let mut segs := #[]
  let mut extra := #[]
  for c in f.children n do
    if f.kind c == "PathSeg" then
      for t in f.children c do
        if ["Ident", "SelfUpper", "SelfLower"].contains (f.kind t) then segs := segs.push t
        else if !f.isToken t then extra := extra.push t
    else if !f.isToken c then extra := extra.push c
  if segs.size == 1 && f.kind segs[0]! == "SelfLower" then
    match (← lookupLocal "self") with
    | some d => use segs[0]! d
    | none =>
      report "P0100" segs[0]!
      use segs[0]! .unresolved
  else if !segs.isEmpty then
    notModule (← path segs) segs.back!
  for x in extra do visit x

/-- The names declared directly in a block: in scope throughout it
(choice 5). -/
partial def nestedItems (n : Nat) : M Unit := do
  let f := (← read).f
  for c in f.nodes n do
    if itemKinds.contains (f.kind c) then
      if let some tok := nameTokOf f c then declare (f.text tok) (.loc tok "nested")

/-- Generic parameters: all in scope in each other's bounds (choice 6). -/
partial def generics (n : Nat) : M Unit := do
  let f := (← read).f
  let some g := f.child n "Generics" | return
  let mut names := #[]
  for p in f.nodes g do
    if let some tok := f.child p "Ident" then names := names.push (f.text tok, tok, "generic")
  declareAll names
  for p in f.nodes g do
    for x in f.nodes p do visit x

/-- Parameters in order: each type sees the parameters before it, and a
name may not repeat (`P0101`). -/
partial def params (ps : Nat) (kind : String) : M Unit := do
  let f := (← read).f
  let mut seen : Array String := #[]
  for p in f.nodes ps do
    for x in f.nodes p do visit x
    let named := if f.kind p == "SelfParam" then (f.child p "SelfLower").map ("self", ·, "self")
      else (f.child p "Ident").map (fun t => (f.text t, t, kind))
    if let some (nm, tok, k) := named then
      if seen.contains nm then report "P0101" tok
      seen := seen.push nm
      declare nm (.loc tok k)

/-- The items of a contract: each names what it binds after its type. -/
partial def contract (n : Nat) (kind : String) : M Unit := do
  let f := (← read).f
  for item in f.nodes n do
    if f.kind item == "ContractItem" then
      for x in f.nodes item do visit x
      if let some tok := f.child item "Ident" then declare (f.text tok) (.loc tok kind)
    else visit item

partial def function (n : Nat) : M Unit := do
  let c ← read
  let f := c.f
  push
  generics n
  if let some ps := f.child n "Params" then params ps "param"
  let mut results := #[]
  if let some r := f.child n "Ret" then
    match f.child r "NamedRet" with
    | some nr =>
      for p in f.nodes nr do
        for x in f.nodes p do visit x
        if let some tok := f.child p "Ident" then results := results.push (f.text tok, tok, "result")
    | none => for x in f.nodes r do visit x
  if let some wc := f.child n "WhereClause" then visit wc
  -- choice 7: what `needs` binds is in scope for the rest
  if let some nd := f.child n "Needs" then contract nd "held"
  if let some gv := f.child n "Gives" then
    push
    declareAll results
    contract gv "held"
    pop
  if let some b := f.child n "Block" then
    if !c.w.pkgs[c.w.files[c.fi]!.pkg]!.standard && toCome f b then report "P0111" b
    visit b
  pop

/-- A body written `{ .. }` (`mod.std.pending`). -/
partial def toCome (f : SFile) (b : Nat) : Bool :=
  match (f.nodes b).toList with
  | [s] =>
    let e := if f.kind s == "ExprStmt" then (f.nodes s)[0]? else some s
    match e with
    | some e => f.kind e == "RangeExpr" && (f.nodes e).isEmpty
    | none => false
  | _ => false

/-- The items of an interface or an implementation, with its associated
names in scope for all of them. -/
partial def itemList (n : Nat) : M Unit := do
  let f := (← read).f
  let some l := f.child n "ItemList" | return
  for c in f.nodes l do
    if f.kind c == "TypeItem" || f.kind c == "ConstItem" then
      if let some tok := nameTokOf f c then declare (f.text tok) (.loc tok "associated")
  for c in f.nodes l do visit c

partial def item (n : Nat) : M Unit := do
  let f := (← read).f
  let skip := ["Generics", "Vis", "Attr"]
  match f.kind n with
  | "FnItem" => function n
  | "StructItem" =>
    push
    generics n
    for c in f.nodes n do
      if skip.contains (f.kind c) then continue
      if f.kind c == "FieldList" then
        -- a field's type sees the fields before it (`types.struct.dependent`)
        for fld in f.nodes c do
          for x in f.nodes fld do
            if !skip.contains (f.kind x) then visit x
          if let some tok := f.child fld "Ident" then declare (f.text tok) (.loc tok "field")
      else visit c
    pop
  | "InterfaceItem" | "ImplItem" =>
    let outer := (← get).selfType
    modify fun s => { s with selfType := true }
    push
    generics n
    for c in f.nodes n do
      if !skip.contains (f.kind c) && f.kind c != "ItemList" then visit c
    itemList n
    pop
    modify fun s => { s with selfType := outer }
  | "PropItem" | "PermItem" =>
    push
    generics n
    if let some ps := f.child n "Params" then params ps "param"
    for c in f.nodes n do
      if f.kind c == "PropCtor" then
        push
        if let some ps := f.child c "Params" then params ps "param"
        for x in f.nodes c do if f.kind x != "Params" then visit x
        pop
      else if !skip.contains (f.kind c) && f.kind c != "Params" then visit c
    pop
  | "ForeignBlock" => unsupported "an import of a C header"
  | "ImportItem" => pure ()
  | _ =>
    push
    generics n
    for c in f.nodes n do
      if !skip.contains (f.kind c) then visit c
    pop

/-- `let p = e;`: the value and the type first, then the names bound. -/
partial def letStmt (n : Nat) : M Unit := do
  let f := (← read).f
  let mut held := #[]
  let mut pat := none
  for c in f.nodes n do
    if isPattern (f.kind c) && pat.isNone then pat := some c
    else if f.kind c == "PermBinds" then
      for t in f.children c do
        if f.kind t == "Ident" then held := held.push (f.text t, t, "held")
    else visit c
  if let some p := pat then declareAll (← pattern p "let")
  for (nm, t, k) in held do declare nm (.loc t k)

/-- `using p = scope`: the scope first, then the names bound, for the
rest of the block or for the block that follows. -/
partial def usingIn (n : Nat) (inBlock : Bool) : M Unit := do
  let f := (← read).f
  let parts := f.nodes n
  let pat := parts.find? (fun c => isPattern (f.kind c))
  for c in parts do
    if some c != pat && f.kind c != "Block" then visit c
  if inBlock then push
  if let some p := pat then declareAll (← pattern p "let")
  for c in parts do if f.kind c == "Block" then visit c
  if inBlock then pop

/-- A closure or a quantifier: its parameters in scope in its body. Their
names are bound as a `let` binds. -/
partial def closure (n : Nat) : M Unit := do
  let f := (← read).f
  push
  for c in f.nodes n do
    if f.kind c == "Params" then
      let mut names := #[]
      for p in f.nodes c do
        for x in f.nodes p do
          if isPattern (f.kind x) then names := names ++ (← pattern x "let")
          else visit x
      declareAll names
    else visit c
  pop

partial def visit (n : Nat) : M Unit := do
  let f := (← read).f
  match f.kind n with
  | "PathExpr" | "PathType" => segPath n
  | "Block" =>
    push
    nestedItems n
    for c in f.nodes n do visit c
    pop
  | "LetStmt" => letStmt n
  | "UsingStmt" => usingIn n false
  | "UsingExpr" => usingIn n true
  | "ClosureExpr" | "QuantExpr" => closure n
  | "FieldInit" =>
    match (f.nodes n).toList with
    | [] =>
      -- `Point { x }`: the field's name is also a value
      if let some tok := f.child n "Ident" then
        match (← lookup (f.text tok) tok) with
        | some d => use tok d
        | none =>
          notFound (f.text tok) tok
          use tok .unresolved
    | xs => for x in xs do visit x
  | "WitnessExpr" =>
    for c in f.nodes n do visit c
    for t in f.children n do
      if f.kind t == "Ident" then
        match (← lookup (f.text t) t) with
        | some d => use t d
        | none =>
          notFound (f.text t) t
          use t .unresolved
  | "MatchArm" =>
    push
    let parts := f.nodes n
    if let some p := parts[0]? then
      if isPattern (f.kind p) then declareAll (← pattern p "let") else visit p
    for c in parts.extract 1 parts.size do visit c
    pop
  | "ForExpr" =>
    let parts := f.nodes n
    let pat := parts.find? (fun c => isPattern (f.kind c))
    for c in parts do
      if some c != pat && f.kind c != "Block" then visit c
    push
    if let some p := pat then declareAll (← pattern p "let")
    for c in parts do if f.kind c == "Block" then visit c
    pop
  | k =>
    if itemKinds.contains k || k == "ImplItem" || k == "ImportItem" || k == "ForeignBlock" then item n
    else for c in f.nodes n do visit c

end

/-! ## Imports (`mod.import`) -/

def imports : M Unit := do
  let c ← read
  let f := c.f
  let fm := c.w.files[c.fi]!.module
  for it in f.nodes 0 do
    if f.kind it != "ImportItem" then continue
    let toks := f.children it
    let list := f.child it "ImportList"
    let mut segs := #[]
    let mut alias := none
    let mut afterAs := false
    for t in toks do
      if f.kind t == "As" then afterAs := true
      else if f.kind t == "Ident" then
        if afterAs then alias := some t else segs := segs.push t
    -- the package, then modules
    let mut m : Option Nat := none
    let mut ok := true
    for i in [0:segs.size] do
      let t := segs[i]!
      if !ok then continue
      let next := if i == 0 then (c.w.package (f.text t)).map (c.w.roots[·]!)
        else (c.w.modules[m.get!]!.children.find? (·.1 == f.text t)).map (·.2)
      match next with
      | some nm =>
        use t (.module nm)
        m := some nm
      | none =>
        report "P0103" t
        ok := false
    let some mod := m | continue
    if !ok then continue
    -- `mod.import.clash`, with choice 12: a name brought in by another
    -- import of the file, or a declaration of the module the file can see
    -- and that is not the one imported. The name is then not brought in.
    let bring (name : String) (tok : Nat) (d : Def) : M Unit := do
      let declared := (c.w.named fm name).any fun i =>
        c.w.visible c.w.items[i]! c.fi && Def.item i != d
      if (← get).imports.any (·.1 == name) || declared then report "P0104" tok
      else modify fun s => { s with imports := s.imports.push (name, d) }
    match list with
    | some l =>
      for t in f.children l do
        if f.kind t != "Ident" then continue
        let d ← memberOf (.module mod) (f.text t) t
        use t d
        if d != .unresolved then bring (f.text t) t d
      if let some a := alias then bring (f.text a) a (.module mod)
    | none =>
      match alias with
      | some a => bring (f.text a) a (.module mod)
      | none => bring (f.text segs.back!) segs.back! (.module mod)

/-! ## The rules about packages and modules -/

/-- `mod.std`: a package of the program named `std`, at its first
declaration or the start of its first file. -/
def namedStd (w : World) : Array (Nat × String × Nat) := Id.run do
  let mut out := #[]
  for pi in [0:w.pkgs.size] do
    if w.pkgs[pi]!.name == "std" && w.std != some pi then
      let files := (List.range w.files.size).filter (fun fi => w.files[fi]!.pkg == pi)
      let first := files.findSome? fun fi =>
        let src := w.files[fi]!.src
        ((src.nodes 0).find? (fun c => itemKinds.contains (src.kind c) || src.kind c == "ImplItem"))
          |>.map fun c => (fi, (nameTokOf src c).getD c)
      match first with
      | some (fi, tok) => out := out.push (fi, "P0110", tok)
      | none => if let some fi := files.head? then out := out.push (fi, "P0110", 0)
  return out

/-- `P0101`: two declarations of one module with one name, where some file
can see both (choice 2), reported at the later. -/
def duplicates (w : World) : Array (Nat × String × Nat) := Id.run do
  let mut out := #[]
  for i in [0:w.items.size] do
    let a := w.items[i]!
    let clash := (List.range i).any fun j =>
      let b := w.items[j]!
      b.module == a.module && b.name == a.name &&
      (a.vis != .file || b.vis != .file || a.file == b.file)
    if clash then out := out.push (a.file, "P0101", a.nameTok)
  return out

structure FileResult where
  pkg : String
  path : String
  uses : Array (Nat × String)
  errors : Array (String × Nat)

def resolveFile (w : World) (pre : List (String × Def)) (fi : Nat) : FileResult × Array String :=
  let f := w.files[fi]!.src
  let ctx : Ctx := { w, fi, f, prelude := pre }
  let run : M Unit := do
    imports
    for c in f.nodes 0 do visit c
    let s ← get
    for (_, tok) in s.missing do report "P0100" tok
  let ((), st) := (run ctx).run {}
  ({ pkg := w.pkgs[w.files[fi]!.pkg]!.name, path := f.path,
     uses := st.uses.map (fun (t, d) => (t, w.render d)),
     errors := st.errors }, st.unsupported)

/-- Resolve every file. The result is for each file of the packages that
are not `std`, or of `std` when it is the only package. -/
def resolveAll (pkgs : Array SPackage) (planned : Array (String × String)) :
    Array FileResult × Array String := Id.run do
  let w := build pkgs planned
  let pre := w.preludeDefs
  let alone := pkgs.size == 1
  let mut out := #[]
  let mut unsup := #[]
  let extra := namedStd w ++ duplicates w
  for fi in [0:w.files.size] do
    if w.std == some w.files[fi]!.pkg && !alone then continue
    let (r, u) := resolveFile w pre fi
    unsup := unsup ++ u
    let f := w.files[fi]!.src
    let more := (extra.filter (·.1 == fi)).map fun (_, code, tok) => (code, f.line tok)
    out := out.push { r with errors := r.errors ++ more }
  return (out, unsup)

end Reference.Resolve
