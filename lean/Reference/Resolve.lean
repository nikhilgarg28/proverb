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
  ["i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize",
   "bool", "f32", "f64", "char", "str"]

/-- `mod.std.builtin`: a name, and its module of `std`. -/
def builtin : List (String × String) :=
  primitives.map (·, "prim") ++
  [("Ptr", "mem"), ("Static", "mem"),
   ("Copy", "marker"), ("Discard", "marker"), ("Send", "marker"), ("Logical", "marker"),
   ("Literal", "marker"), ("Phantom", "marker"), ("Ambient", "marker"),
   ("Nat", "logical"), ("Int", "logical"), ("Set", "logical"),
   ("Prop", "logical"), ("Snap", "logical"), ("Held", "logical"),
   ("snap", "logical"), ("final", "logical"),
   ("Any", "any"), ("Closed", "marker"), ("Some", "any")]

/-- `mod.prelude`: a name, and the module of `std` that declares it. -/
def prelude : List (String × String) :=
  [("Option", "option"), ("Some", "option"), ("None", "option"),
   ("Result", "result"), ("Ok", "result"), ("Err", "result"),
   ("Vec", "vec"), ("String", "text"), ("Box", "boxed"),
   ("Malloc", "alloc"), ("Ptr", "mem"), ("Static", "mem"), ("size_of", "mem"), ("align_of", "mem"),
   ("Copy", "marker"), ("Discard", "marker"), ("Send", "marker"), ("Drop", "marker"), ("Logical", "marker"),
   ("Literal", "marker"), ("Phantom", "marker"), ("Closed", "marker"),
   ("PartialEq", "cmp"), ("Eq", "cmp"), ("PartialOrd", "cmp"), ("Ord", "cmp"),
   ("Clone", "clone"), ("Hash", "hash"), ("Debug", "fmt"),
   ("Iterator", "iter"), ("Iterate", "iter"), ("IterateMut", "iter"), ("Consume", "iter"),
   ("assert", "ops"), ("unreachable", "ops"),
   ("Nat", "logical"), ("Int", "logical"), ("Seq", "logical"), ("Set", "logical"),
   ("Prop", "logical"), ("Snap", "logical"), ("Held", "logical"), ("Model", "logical"),
   ("Or", "logical"), ("Exists", "logical"),
   ("snap", "logical"), ("final", "logical"),
   ("check", "proof"), ("compute", "proof"), ("linear", "proof"), ("search", "proof"),
   ("Lifetime", "lifetime"), ("Abort", "perm"), ("Heap", "perm"), ("Globals", "perm"),
   ("Spawn", "thread"), ("Suspend", "thread"),
   ("Deadlock", "thread"),
   ("Any", "any"), ("Some", "any")]

/-- The error codes this reference reports. The comparison leaves out the
others. -/
def codes : List String :=
  ["P0100", "P0101", "P0102", "P0103", "P0104", "P0105", "P0106", "P0107", "P0108", "P0109", "P0110", "P0111", "P0112", "P0114", "P0115", "P0116", "P0119", "P0120", "P0129", "P0130", "P0132", "P0133"]

def itemKinds : List String :=
  ["FnItem", "StructItem", "EnumItem", "UnionItem", "TraitItem", "TypeItem",
   "ConstItem", "StaticItem", "PropItem", "PermItem"]

def patternKinds : List String :=
  ["WildPat", "IdentPat", "LitPat", "RefPat", "TuplePat", "PathPat",
   "TupleStructPat", "StructPat", "RestPat", "WitnessPat", "BindPat", "OrPat", "RangePat",
   "SlicePat", "ParenPat"]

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
  /-- a tuple struct: its name is also its constructor, a value
  (`mod.names.struct`) -/
  ctor : Bool := false
  /-- for an implementation's copy of an open declaration of a spec, the
  spec's declaration, which writes its classes and attributes (`mod.spec`,
  `mod.spec.fields`): its file and node -/
  spec : Option (Nat × Nat) := none
  /-- a constant or a static that a block declares, which only its block
  sees: no name of its module (`const.local`) -/
  isLocal : Bool := false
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

structure World where
  pkgs : Array SPackage
  roots : Array Nat
  modules : Array Module
  files : Array WFile
  items : Array Item
  std : Option Nat
  /-- the crate below it, `foundation` (RFC 0082), loaded with it -/
  foundation : Option Nat := none
  planned : Array (String × String)
  /-- the `pub use` re-exports of a standard crate loaded without its
  module roots (RFC 0085 `mod.foundation.basics`): module, name, target -/
  reexports : Array (Nat × String × Def) := #[]
  deriving Inhabited


/-- The declaration that writes an item's classes and attributes: for an
implementation's copy of a spec's open declaration, the spec's; else its
own (`mod.spec.fields`). -/
def Item.attributed (it : Item) : Nat × Nat := it.spec.getD (it.file, it.node)

/-- A declaration belongs to exactly one source namespace. Proposition and
permission families name types; their constructors are values. -/
def typeKind (k : String) : Bool :=
  !["FnItem", "ConstItem", "StaticItem", "PropItem"].contains k

/-- Whether a declaration is in the type namespace (`ty`) or the value
namespace; a tuple struct is in both. -/
def Item.inNs (it : Item) (ty : Bool) : Bool :=
  it.ctor || typeKind it.kind == ty

/-- Whether two declarations share a namespace, so one name cannot have
both. -/
def Item.shareNs (a b : Item) : Bool :=
  [true, false].any fun ty => a.inNs ty && b.inNs ty

def builtinType (n : String) : Bool :=
  !["size_of", "align_of", "snap", "final", "assert", "unreachable",
    "cell_ref", "cell_mut", "init", "take", "free", "leak", "swap", "replace",
    "as_bytes", "as_cells", "range_at", "range_at_mut", "range_slice", "range_slice_mut",
    "move_range", "offset", "cast", "with_cell", "aligned_alloc", "sym", "trans",
    "congr", "subst", "False", "Dead"].contains n

/-- Namespace recorded separately from a local's stable declaration identity. -/
def inNamespace (w : World) (locals : Array (Nat × Bool)) (d : Def) (ty : Bool) : Bool :=
  match d with
  | .item i => w.items[i]!.inNs ty
  | .variant .. => !ty
  | .module _ | .selfType => ty
  -- a name in a pattern's `::<..>`: types decide which it is
  | .loc _ "hidden" => true
  | .loc n _ => (locals.find? (·.1 == n)).map (·.2) |>.getD false |> fun b => b == ty
  -- `Any` is a type, and its own constructor and pattern
  | .builtin "any" "Any" => true
  | .builtin _ n | .planned _ n => builtinType n == ty
  | _ => true

def visOf (f : SFile) (i : Nat) : Vis :=
  match f.child i "Vis" with
  | none => .file
  | some v =>
    let words := (f.children v).map f.text
    if words.contains "mod" then .modl
    else if words.contains "pkg" || words.contains "crate" then .pkg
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

/-- Whether a declaration of a spec is open (`mod.spec`): a function
without a body, a struct whose fields end `..`. The implementation
completes it. -/
def openDecl (f : SFile) (i : Nat) : Bool :=
  (f.nodes 0).contains i &&
  match f.kind i with
  | "FnItem" => !f.has i "Block"
  | "StructItem" => (f.child i "FieldList").any (fun l => f.has l "Elided")
  | _ => false

/-- The constants and statics that blocks declare (`const.local`). -/
def localItems (w : World) : Array Item := Id.run do
  let mut out := #[]
  for fi in [0:w.files.size] do
    let file := w.files[fi]!
    let f := file.src
    for n in f.localConstants do
      if let some tok := nameTokOf f n then
        out := out.push
          { name := f.text tok, kind := f.kind n, vis := .file, file := fi, node := n,
            nameTok := tok, module := file.module, variants := #[], units := #[],
            isLocal := true }
  return out

def build (pkgs : Array SPackage) (planned : Array (String × String)) : World := Id.run do
  let mut w : World := { pkgs, roots := #[], modules := #[], files := #[], items := #[],
                         std := none, planned }
  -- the spec declarations an implementation completed (`mod.spec`)
  let mut completed : Array Nat := #[]
  for pi in [0:pkgs.size] do
    let p := pkgs[pi]!
    let root : Module := { pkg := pi, path := #[p.name], children := #[] }
    w := { w with roots := w.roots.push w.modules.size, modules := w.modules.push root }
    if p.standard && p.name == "foundation" && w.foundation.isNone then
      w := { w with foundation := some pi }
    else if p.standard && w.std.isNone then w := { w with std := some pi }
  for pi in [0:pkgs.size] do
    for f in pkgs[pi]!.files do
      let (w', m) := moduleAt w pi f.dirs
      w := w'
      let fi := w.files.size
      let wf : WFile := { pkg := pi, module := m, src := f }
      w := { w with files := w.files.push wf }
      for c in fileDecls f 0 do
        if itemKinds.contains (f.kind c) then
          if let some n := nameTokOf f c then
            -- `mod.spec`: an implementation's copy of an open declaration
            -- of the module's spec completes it, so the module has one
            -- declaration, the copy, with the spec's visibility; any other
            -- declaration of a name the spec declares is written again and
            -- is not a name of the module (`mod.spec.final`)
            if f.block == some "impl" then
              let name := f.text n
              let fromSpec (it : Item) : Bool :=
                it.module == m && it.name == name && w.files[it.file]!.src.block == some "spec"
              let open_ := (List.range w.items.size).find? fun i =>
                let it := w.items[i]!
                fromSpec it && it.kind == f.kind c && !completed.contains i &&
                  openDecl w.files[it.file]!.src it.node
              match open_ with
              | some i =>
                completed := completed.push i
                w := { w with items := w.items.modify i fun it =>
                  { it with file := fi, node := c, nameTok := n, ctor := false,
                            spec := some (it.file, it.node) } }
                continue
              | none =>
                if w.items.any (fun it => fromSpec it) ||
                    completed.any (fun i => w.items[i]!.module == m && w.items[i]!.name == name) then
                  continue
            let vs := variantsOf f c
            let it : Item :=
              { name := f.text n, kind := f.kind c, vis := visOf f c, file := fi, node := c,
                nameTok := n, module := m, variants := vs.map (·.1), units := vs.map (·.2),
                ctor := f.kind c == "StructItem" && (f.child c "TupleFieldList").isSome }
            w := { w with items := w.items.push it }
  -- Pair declarations independently of block order. An open signature
  -- contributes visibility and the completing declaration supplies identity.
  let mut items := #[]
  for it in w.items do
    let src := w.files[it.file]!.src
    let paired (other : Item) := other.module == it.module && other.name == it.name && other.kind == it.kind
    if src.block == some "spec" && src.has it.node "Semi" &&
        w.items.any (fun other => paired other && w.files[other.file]!.src.block == some "impl") then
      continue
    let mut vis := it.vis
    if src.block == some "impl" then
      if let some decl := w.items.find? (fun other => paired other &&
          w.files[other.file]!.src.block == some "spec" && w.files[other.file]!.src.has other.node "Semi") then
        vis := decl.vis
    if src.block.isSome && vis == .file then vis := .modl
    items := items.push { it with vis }
  return { w with items := items ++ localItems w }

namespace World

/-- Whether a package is one of the libraries loaded with every program:
`std` or `foundation`. -/
def isLibrary (w : World) (pi : Nat) : Bool :=
  w.std == some pi || w.foundation == some pi

def stdModule (w : World) (name : String) : Option Nat := do
  let s ← w.std
  (w.modules[w.roots[s]!]!.children.find? (·.1 == name)).map (·.2)

/-- The module `foundation::<name>`, if the crate below `std` is loaded and
has it. -/
def foundationModule (w : World) (name : String) : Option Nat := do
  let f ← w.foundation
  (w.modules[w.roots[f]!]!.children.find? (·.1 == name)).map (·.2)

/-- The name of a module of `std` or `foundation`: `mem` for `std::mem`. -/
def stdName (w : World) (m : Nat) : Option String :=
  if w.isLibrary w.modules[m]!.pkg && w.modules[m]!.path.size == 2 then
    some w.modules[m]!.path[1]!
  else none

/-- A package by the name an import begins with. `std` is the standard
library and `foundation` the crate below it, whatever else is so named
(`mod.std`). -/
def package (w : World) (name : String) : Option Nat :=
  if name == "std" && w.std.isSome then w.std
  else if name == "foundation" && w.foundation.isSome then w.foundation
  else (List.range w.pkgs.size).find? (fun i => w.pkgs[i]!.name == name)

/-- Whether the module `m` is below the module `above`. -/
def below (w : World) (m above : Nat) : Bool :=
  let a := w.modules[above]!
  let b := w.modules[m]!
  a.pkg == b.pkg && a.path.size < b.path.size && a.path.isPrefixOf b.path

/-- Whether a declaration can be seen from a file (`mod.vis`). A private one
is seen in the modules below its own too (`mod.vis.default`), also where the
module is written as two blocks. -/
def visible (w : World) (it : Item) (file : Nat) : Bool :=
  let fm := w.files[file]!.module
  match it.vis with
  -- A completed declaration remains visible in the spec that declares it.
  | .file => it.file == file || it.spec.any (·.1 == file) || w.below fm it.module
  | .modl => it.module == fm || (w.files[it.file]!.src.block.isSome && w.below fm it.module)
  | .pkg => w.modules[it.module]!.pkg == w.modules[fm]!.pkg
  | .pub => true

/-- The declarations of a module with a name. -/
def named (w : World) (m : Nat) (name : String) : List Nat :=
  (List.range w.items.size).filter fun i =>
    w.items[i]!.module == m && w.items[i]!.name == name && !w.items[i]!.isLocal

/-- The constant or static that a block declares with the name `tok`. -/
def localItem (w : World) (fi tok : Nat) : Option Nat :=
  w.items.findIdx? fun it => it.isLocal && it.file == fi && it.nameTok == tok

/-- A name of a module of `std` declared with no source: by the
specification, or still to be written. -/
def byRule (w : World) (m : Nat) (name : String) : Option Def := do
  let sm ← w.stdName m
  if builtin.contains (name, sm) then some (.builtin sm name)
  else if w.planned.contains (name, sm) then some (.planned sm name)
  else none

/-- A prelude name declared in module `m`: an item, a variant of an enum
there, or (when `byRule`) a built-in the module provides by rule. -/
def preludeIn (w : World) (m : Nat) (name : String) (byRule : Bool) : Option Def :=
  match w.named m name with
  | i :: _ => some (.item i)
  | [] =>
    let inModule := (List.range w.items.size).filter (fun i => w.items[i]!.module == m)
    let variant := inModule.findSome? fun i =>
      let it := w.items[i]!
      if it.kind == "EnumItem" then (it.variants.findIdx? (· == name)).map (Def.variant i)
      else none
    match variant with
    | some d => some d
    | none => if byRule then w.byRule m name else none

/-- A standard crate's re-export of `name` from module `m`. -/
def reexport (w : World) (m : Nat) (name : String) : Option Def :=
  (w.reexports.find? (fun (m', n, _) => m' == m && n == name)).map (·.2.2)

/-- What each name of the prelude refers to: a declaration of its module, a
variant of an enum of its module, or a name declared by rule. -/
def preludeDefs (w : World) : List (String × Def) :=
  prelude.filterMap fun (name, m) =>
    -- a basic `foundation` declares is found there; `std` re-exports it
    -- (RFC 0085 `mod.foundation.basics`)
    let found := ((w.foundationModule m).bind (w.preludeIn · name true)) <|>
      ((w.stdModule m).bind fun mod => w.preludeIn mod name true <|> w.reexport mod name)
    found.map (name, ·)

/-- An import's path from a crate root: `self::` names the module the
import is in (`mod.use`). -/
def absolute (w : World) (m : Nat) (segs : List String) : List String :=
  match segs with
  | "self" :: rest => w.modules[m]!.path.toList ++ rest
  | _ => segs

/-- The leaves of a standard crate's `pub use` items: the module, the path
from a crate root, and the bound name (`as` included). -/
def reexportSites (w : World) : Array (Nat × List String × String) := Id.run do
  let mut out := #[]
  for wf in w.files do
    if !w.isLibrary wf.pkg then continue
    let f := wf.src
    for it in f.nodes 0 do
      if f.kind it != "UseItem" || (f.child it "Vis").isNone then continue
      let u := f.useParts it
      let segs := w.absolute wf.module (u.segs.toList.map f.text)
      match u.list with
      | none =>
        if let some last := segs.getLast? then
          out := out.push (wf.module, segs, (u.alias.map f.text).getD last)
      | some es =>
        for (t, a) in es do
          if f.kind t == "SelfLower" then
            if let some last := segs.getLast? then
              out := out.push (wf.module, segs, (a.map f.text).getD last)
          else out := out.push (wf.module, segs ++ [f.text t], (a.getD t) |> f.text)
  return out

/-- The enum that a module declares by this name. -/
def enumNamed (w : World) (m : Nat) (name : String) : Option Nat :=
  (w.named m name).find? fun i => w.items[i]!.kind == "EnumItem"

def variantNamed (w : World) (i : Nat) (name : String) : Option Def :=
  (w.items[i]!.variants.findIdx? (· == name)).map (Def.variant i)

/-- Settle the re-exports in rounds: a target may itself be re-exported. -/
def withReexports (w : World) : World := Id.run do
  let sites := w.reexportSites
  let mut w := w
  for _ in [0:sites.size + 1] do
    let before := w.reexports.size
    for (m, path, name) in sites do
      if (w.reexport m name).isSome then continue
      let some last := path.getLast? | continue
      let some first := path.head? | continue
      let some pkg := w.package first | continue
      let mods := (path.drop 1).dropLast
      let target := mods.foldlM (fun mi seg =>
        (w.modules[mi]!.children.find? (·.1 == seg)).map (·.2)) w.roots[pkg]!
      -- a variant, through its enum
      if let some enum := mods.getLast? then
        let holder := mods.dropLast.foldlM (fun mi seg =>
          (w.modules[mi]!.children.find? (·.1 == seg)).map (·.2)) w.roots[pkg]!
        if let some d := (holder.bind (w.enumNamed · enum)).bind (w.variantNamed · last) then
          w := { w with reexports := w.reexports.push (m, name, d) }
      if let some tm := target then
        if let some d := w.preludeIn tm last true <|> w.reexport tm last then
          w := { w with reexports := w.reexports.push (m, name, d) }
    if w.reexports.size == before then break
  return w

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

/-- Type paths in declaration headers, read without resolving any body. -/
def headerSegments (f : SFile) (n : Nat) : List String :=
  ((f.nodes n).filter (fun c => f.kind c == "PathSeg")).toList.filterMap fun seg =>
    ((f.children seg).find? (fun t => ["Ident", "SelfUpper"].contains (f.kind t))).map f.text

def moduleMember (w : World) (fi m : Nat) (name : String) : Option Def :=
  ((w.named m name).find? (fun i => w.items[i]!.inNs true && w.visible w.items[i]! fi)).map Def.item
    <|> ((w.modules[m]!.children.find? (·.1 == name)).map (fun (_, m) => Def.module m))
    <|> w.reexport m name
    <|> w.byRule m name

def follow (w : World) (fi : Nat) (start : Def) (rest : List String) : Option Def :=
  rest.foldlM (fun d name => match d with
    | .module m => w.moduleMember fi m name
    | _ => none) start

def packagePath (w : World) (fi : Nat) (words : List String) : Option Def := do
  let first ← words.head?
  let pi ← w.package first
  w.follow fi (.module w.roots[pi]!) words.tail

/-- The module that directly holds `m`, where one does. -/
def parentModule (w : World) (m : Nat) : Option Nat :=
  (List.range w.modules.size).find? fun p => w.modules[p]!.children.any (·.2 == m)

/-- What the leading words `self`, `super` and `crate` of a path in the
module `m` name, and the words after them. -/
def anchored (w : World) (m : Nat) : List String → Option (Nat × List String)
  | "self" :: rest => some (m, rest)
  | "crate" :: rest => some (w.roots[w.modules[m]!.pkg]!, rest)
  | words@("super" :: _) => climb m words
  | _ => none
where
  climb (m : Nat) : List String → Option (Nat × List String)
    | "super" :: rest => do climb (← w.parentModule m) rest
    | rest => some (m, rest)

def headerName (w : World) (fi : Nat) (words : List String) : Option Def := do
  let name ← words.head?
  let wf := w.files[fi]!
  -- the file's imports, then its module's other files': the two blocks of
  -- a module share theirs (`mod.spec.items`), and so do the files of one
  -- loaded from its module roots (`moduleImports`)
  let sources := #[fi] ++ ((List.range w.files.size).filter fun j =>
    j != fi && w.files[j]!.module == wf.module &&
      (w.isLibrary wf.pkg || (wf.src.block.isSome && w.files[j]!.src.block.isSome))).toArray
  let imported := sources.toList.findSome? fun j =>
    let f := w.files[j]!.src
    (f.nodes 0).toList.findSome? fun n => Id.run do
    if f.kind n != "UseItem" then return none
    let u := f.useParts n
    let source := u.segs.toList.map f.text
    let target := fun (path : List String) => match w.anchored w.files[j]!.module path with
      | some (m, rest) => w.follow fi (.module m) rest
      | none => w.packagePath fi path
    match u.list with
    | some es =>
      for (t, a) in es do
        -- `self` is the module before the list, under that module's name
        let own := f.kind t == "SelfLower"
        let dest := if own then source.getLast?.getD "" else f.text t
        if (a.map f.text).getD dest == name then
          return target (if own then source else source ++ [f.text t])
      return none
    | none =>
      if ((u.alias.map f.text).getD (source.getLast?.getD "")) == name then return target source
      else return none
  let outer := imported <|> w.moduleMember fi wf.module name <|>
    (if primitives.contains name then some (.builtin "prim" name) else none) <|>
    ((w.preludeDefs.find? (·.1 == name)).map (·.2))
  let d ← outer
  w.follow fi d words.tail

def canonical (w : World) (d : Def) (fuel : Nat := w.items.size + 1) : Def :=
  match fuel, d with
  | fuel + 1, .item i =>
    let it := w.items[i]!
    if it.kind != "TypeItem" then d else
      let f := w.files[it.file]!.src
      match f.child it.node "PathType" with
      | none => d
      | some p => match w.headerName it.file (headerSegments f p) with
        | none => d
        | some target => w.canonical target fuel
  | _, _ => d

/-- Whether a declaration is the prelude's `Any` itself, whose type
argument is the form of `syntax.any.type`. -/
def anyBuiltin : Def → Bool
  | .builtin "any" "Any" => true
  | _ => false

/-- Both builtins require a binder list in type position. -/
def traitValueFormer (d : Def) : Bool := anyBuiltin d || d == .builtin "any" "Some"

/-- Whether a declaration names a trait value type: `Any`, or an alias of
it. -/
def isAny (w : World) (d : Def) : Bool := anyBuiltin (w.canonical d)

def logicalType (w : World) (d : Def) : Bool :=
  match w.canonical d with
  | .builtin _ n | .planned _ n =>
    ["Nat", "Int", "Prop", "Set", "Seq", "Snap", "Lifetime", "AllocId", "Addr", "Asset", "Bool"].contains n
  | .item i =>
    let it := w.items[i]!
    if it.kind == "TraitItem" then false else
    let f := w.files[it.file]!.src
    -- its classes, where its declaration writes them
    let (cf, cn) := it.attributed
    let g := w.files[cf]!.src
    f.isPermRecord it.node ||
    ((g.child cn "Bounds").map fun bs => (g.nodes bs).any fun b =>
      (g.nodes b).any fun p => w.headerName cf (headerSegments g p) == some (.builtin "marker" "Logical")).getD false
  | .loc _ "generic" => true
  | _ => false

def genericType (w : World) (fi g p : Nat) (outer : Array String := #[]) : Bool :=
  let f := w.files[fi]!.src
  if f.kind p == "ConstParam" then false else
  let names := outer ++ (f.nodes g).filterMap (fun n => (f.child n "Ident").map f.text)
  !((f.child p "Bounds").map fun bs => (f.nodes bs).any fun b =>
    f.isTypeBound b || (f.nodes b).any fun path =>
      let words := headerSegments f path
      match words with
      | [n] => names.contains n || ((w.headerName fi words).map w.logicalType).getD false
      -- `Self::Key` or `T::Key`: an associated type, never a trait, so a
      -- parameter it bounds is a value of it
      | n :: _ :: _ => n == "Self" || names.contains n ||
          ((w.headerName fi words).map w.logicalType).getD false
      | _ => ((w.headerName fi words).map w.logicalType).getD false).getD false

def argumentSpaces (w : World) (d : Def) : Array Bool :=
  -- an alias with parameters of its own takes their arguments; one without
  -- passes its arguments to what it names
  let own := match d with
    | .item i =>
      let it := w.items[i]!
      it.kind == "TypeItem" && (w.files[it.file]!.src.child it.node "Generics").isSome
    | _ => false
  match if own then d else w.canonical d with
  | .item i =>
    let it := w.items[i]!
    let f := w.files[it.file]!.src
    match f.child it.node "Generics" with
    | none => #[]
    | some g => (f.nodes g).map (fun p => w.genericType it.file g p)
  | .builtin _ "Ptr" | .builtin _ "Static" | .builtin _ "Snap" | .planned _ "ModelOf" => #[true]
  | .planned _ "Ref" | .planned _ "RefMut" | .planned _ "VecIn" => #[false, true]
  | .planned _ "Lent" | .planned _ "Alive" | .planned _ "Dead" | .planned _ "Allocator" | .planned _ "Raw" | .planned _ "StringIn" => #[false]
  | _ => #[]

def qualifiedArgumentSpaces (w : World) (interface : Def) (name kind : String) : Array Bool := Id.run do
  let .item i := w.canonical interface | return #[]
  let item := w.items[i]!
  if item.kind != "TraitItem" then return #[]
  let f := w.files[item.file]!.src
  let some items := f.child item.node "ItemList" | return #[]
  let some member := (f.nodes items).find? (fun member =>
    f.kind member == kind && ((f.child member "Ident").map f.text) == some name)
    | return #[]
  let some g := f.child member "Generics" | return #[]
  let outer := (f.child item.node "Generics").map (fun group =>
    (f.nodes group).filterMap (fun p => (f.child p "Ident").map f.text))
  return (f.nodes g).map (fun p => w.genericType item.file g p (outer.getD #[]))

/-- The argument namespaces of `Self::Name<..>` inside the trait or `impl`
block `container` of file `fi` that declares the associated type `Name`. -/
def ownArgumentSpaces (w : World) (fi container : Nat) (name : String) : Option (Array Bool) := do
  let f := w.files[fi]!.src
  let items ← f.child container "ItemList"
  let member ← (f.nodes items).find? (fun m =>
    f.kind m == "TypeItem" && ((f.child m "Ident").map f.text) == some name)
  let some g := f.child member "Generics" | return #[]
  let outer := (f.child container "Generics").map (fun group =>
    (f.nodes group).filterMap (fun p => (f.child p "Ident").map f.text))
  return (f.nodes g).map (fun p => w.genericType fi g p (outer.getD #[]))

end World

/-! ## The names of asm code (`asm.arch`, `asm.reg`) -/

def asmArches : List String := ["x86_64", "aarch64", "riscv64"]

def numbered (letters : String) (from_ count : Nat) : List String :=
  (List.range count).map fun i => letters ++ toString (from_ + i)

/-- The registers that have a name in asm code, and `flags`, the place of
the flags. -/
def registers : String → List String
  | "x86_64" =>
    ["flags", "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp"]
      ++ numbered "r" 8 8 ++ numbered "xmm" 0 32 ++ numbered "k" 0 8
  | "aarch64" =>
    -- without `x18`, which platforms reserve
    "flags" :: numbered "x" 0 18 ++ numbered "x" 19 12 ++ numbered "v" 0 32
  | "riscv64" => "ra" :: numbered "t" 0 7 ++ numbered "a" 0 8 ++ numbered "s" 0 12
  | _ => []

def stackPointers : String → List String
  | "x86_64" => ["rsp", "esp"]
  | "aarch64" => ["sp", "wsp"]
  | "riscv64" => ["sp"]
  | _ => []

/-- A name that reads as a register and is none for this architecture. -/
def noRegisterHere (arch name : String) : Bool :=
  !(registers arch).contains name &&
    ((stackPointers arch).contains name || asmArches.any fun a => (registers a).contains name)

/-! ## Walking a file -/

structure Ctx where
  w : World
  fi : Nat
  f : SFile
  prelude : List (String × Def)
  inHeader : Bool := false
  deriving Inhabited

structure St where
  /-- whether `Self` means something: inside an interface or an
  implementation -/
  selfType : Bool := false
  /-- the trait or `impl` block being walked, whose members `Self::Name` names -/
  container : Option Nat := none
  /-- the scopes, innermost first; in each, the latest last -/
  scopes : List (Array (String × Def)) := [#[]]
  localTypes : Array (Nat × Bool) := #[]
  fieldVis : Array (Nat × Vis) := #[]
  signature : Option Vis := none
  memberVis : Option Vis := none
  /-- The declaration and marker of this body in the current file's tree. -/
  trustedBody : Option (Nat × Nat) := none
  ownedAssumptions : Array (Array Nat) := #[]
  /-- P0115 sites and the byte offset of the marker that owns each assumption. -/
  trustSites : Array (Nat × Option Nat) := #[]
  imports : Array (String × Def) := #[]
  uses : Array (Nat × Def) := #[]
  errors : Array (String × Nat) := #[]
  /-- the names not found, each with its first use -/
  missing : Array (String × Nat) := #[]
  unsupported : Array String := #[]
  /-- the names one condition binds so far, `if h:` and `(h: c)` alike,
  from where the condition began (`logic.facts.flow.named`) -/
  condNames : Array String := #[]
  condStart : Option Nat := none
  /-- the architecture of the asm code being read (`asm.reg`) -/
  asmCode : Option String := none
  /-- the architecture of the block whose inputs are being read
  (`asm.input`) -/
  asmInput : Option String := none
  /-- in a constant or a static of a block, how many scopes stand outside it
  (`const.local`) -/
  constant : Option Nat := none

abbrev M := ReaderT Ctx (StateM St)

def report (code : String) (tok : Nat) : M Unit := do
  let f := (← read).f
  modify fun s => { s with errors := s.errors.push (code, f.line tok) }

def trustError (site : Nat) (owner : Option Nat := none) : M Unit := do
  let f := (← read).f
  let start := fun (n : Nat) => f.elems[n]!.start
  report "P0115" site
  modify fun s => { s with trustSites := s.trustSites.push (start site, owner.map start) }

/-- Unicode White_Space used when trimming a decoded trust reason. -/
def reasonSpace (n : Nat) : Bool :=
  (9 ≤ n && n ≤ 13) || (0x2000 ≤ n && n ≤ 0x200a) ||
    [32, 0x85, 0xa0, 0x1680, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000].contains n

/-- Hex digits in a lexer-validated literal escape. -/
def reasonHex (cs : List Char) : Nat :=
  cs.foldl (fun n c => if c == '_' then n else
    16 * n + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0

/-- This reference takes well-formed parse trees. Raw string contents are
literal; an ordinary reason is tested after decoding its escapes. -/
partial def reasonHasText : List Char → Bool
  | [] => false
  | '\\' :: 'x' :: a :: b :: rest =>
    !reasonSpace (reasonHex [a, b]) || reasonHasText rest
  | '\\' :: 'u' :: '{' :: rest =>
    let digits := rest.takeWhile (· != '}')
    !reasonSpace (reasonHex digits) || reasonHasText (rest.drop (digits.length + 1))
  | '\\' :: c :: rest => !['n', 'r', 't'].contains c || reasonHasText rest
  | c :: rest => !reasonSpace c.toNat || reasonHasText rest

def validTrustReason (s : String) : Bool :=
  match s.toList with
  | 'r' :: '"' :: cs => cs.dropLast.any fun c => !reasonSpace c.toNat
  | '"' :: cs => reasonHasText cs.dropLast
  | _ => false

def unsupported (what : String) : M Unit :=
  modify fun s => if s.unsupported.contains what then s
    else { s with unsupported := s.unsupported.push what }

def visRank : Vis → Nat
  | .file => 0 | .modl => 1 | .pkg => 2 | .pub => 3

def use (tok : Nat) (d : Def) : M Unit := do
  let c ← read
  let s ← get
  if let some v := s.signature then
    let dep := match d with
      | .item i | .variant i _ => some c.w.items[i]!.vis
      | .loc n "field" => (s.fieldVis.find? (·.1 == n)).map (·.2)
      | _ => none
    if let some dv := dep then
      if visRank dv < visRank v then report "P0105" tok
  modify fun st => { st with uses := st.uses.push (tok, d) }

def push : M Unit := modify fun s => { s with scopes := #[] :: s.scopes }

def pop : M Unit := modify fun s => { s with scopes := s.scopes.tail }

def declare (name : String) (d : Def) : M Unit :=
  modify fun s => match s.scopes with
    | sc :: rest => { s with scopes := sc.push (name, d) :: rest }
    | [] => { s with scopes := [#[(name, d)]] }

/-- A name's scope ends before the scope it was declared in does: the name
of an operand, at the end of its chain (`logic.facts.flow.named`). -/
def forget (d : Def) : M Unit :=
  modify fun s => { s with scopes := s.scopes.map (·.filter (·.2 != d)) }

/-- Begin the names of one condition; what `endCondition` takes back. -/
def beginCondition : M (Option Nat) := do
  let s ← get
  set { s with condStart := some s.condNames.size }
  return s.condStart

def endCondition (outer : Option Nat) : M Unit :=
  modify fun s =>
    let names := match s.condStart with
      | some start => s.condNames.extract 0 start
      | none => s.condNames
    { s with condNames := names, condStart := outer }

/-- A name one condition binds: once only (`logic.facts.flow.named`). -/
def conditionName (tok : Nat) : M Unit := do
  let f := (← read).f
  let s ← get
  let start := s.condStart.getD s.condNames.size
  if (s.condNames.extract start s.condNames.size).contains (f.text tok) then report "P0101" tok
  modify fun st => { st with condNames := st.condNames.push (f.text tok) }

/-- The operator of a chain whose operands may be named: `&&`, `||` or
`==>` (`logic.facts.flow`). -/
def chainOp (f : SFile) (n : Nat) : Option String :=
  let op := ((f.children n).filter (f.isToken ·)).foldl (fun acc t => acc ++ f.text t) ""
  if ["&&", "||", "==>"].contains op then some op else none

/-- The operands of a chain of one operator, read without regard to
associativity; a parenthesized operand is a chain of its own. -/
partial def chainOperands (f : SFile) (n : Nat) (op : String) : Array Nat :=
  (f.nodes n).foldl (fun acc c =>
    if f.kind c == "BinExpr" && chainOp f c == some op then acc ++ chainOperands f c op
    else acc.push c) #[]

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

def fits (d : Def) (ty : Bool) : M Bool := do
  return inNamespace (← read).w (← get).localTypes d ty

def typeLocal (tok : Nat) (ty : Bool) : M Unit :=
  modify fun s => { s with localTypes := s.localTypes.push (tok, ty) }

def lookupLocal (name : String) (ty : Bool := false) : M (Option Def) := do
  for sc in (← get).scopes do
    for (nm, d) in sc.reverse do
      if nm == name && (← fits d ty) then return some d
  return none

/-- A declaration of a module by name, as the file sees it: the first it
can see. -/
def inModule (m : Nat) (name : String) (ty : Bool := false) : M (Option Def) := do
  let c ← read
  return ((c.w.named m name).find? (fun i => c.w.visible c.w.items[i]! c.fi && c.w.items[i]!.inNs ty)).map Def.item

/-- A declaration of a module the file cannot see. -/
def hidden (m : Nat) (name : String) (ty : Bool := false) : M (Option Nat) := do
  let c ← read
  return ((c.w.named m name).filter (fun i => c.w.items[i]!.inNs ty)).head?

/-- The first name of a path. A declaration of the module hides a standard
name even where the file cannot see it (`mod.prelude`), and is then not
visible (`P0102`). In a pattern (`quiet`) a declaration the file cannot see
is passed over. -/
def lookup (name : String) (tok : Nat) (quiet : Bool := false) (ty : Bool := false) : M (Option Def) := do
  if let some d ← lookupLocal name ty then return some d
  for (nm, d) in (← get).imports do
    if nm == name && (← fits d ty) then return some d
  let c ← read
  let here := c.w.files[c.fi]!.module
  if let some d ← inModule here name ty then return some d
  -- a child module is a declaration of the module, in the namespace of types
  -- alone: a function of the same name does not hide it (`mod.names.module`)
  if ty then
    if let some (_, m) := c.w.modules[here]!.children.find? (·.1 == name) then
      return some (.module m)
  if !quiet then
    if let some i ← hidden here name ty then
      report "P0102" tok
      return some (.item i)
  -- a module of `std` has the names it declares with no source
  if let some d := c.w.byRule here name then
    if ← fits d ty then return some d
  if ty && primitives.contains name then return some (.builtin "prim" name)
  for (nm, d) in c.prelude do
    if nm == name then
      if ← fits d ty then return some d
  if let some (_, d) := (← get).imports.find? (fun (nm, d) => nm == name && match d with | .module _ => true | _ => false) then return some d
  return none

/-- What a name means by the rules of asm code alone: `Set` and `Unset`, whose
union types say, and where nothing in scope has it, the errors for a name that
is a register somewhere else. -/
def asmName (name : String) (tok : Nat) (ty : Bool) : M (Option Def) := do
  if ty then return none
  let st ← get
  if st.asmCode.isNone && st.asmInput.isNone then return none
  if st.asmCode.isSome && (name == "Set" || name == "Unset") then return some .member
  if (← lookup name tok (quiet := true)).isSome then return none
  let bad := st.asmCode.any (noRegisterHere · name) ||
    st.asmInput.any (fun a => (registers a).contains name)
  if bad then
    report "P0100" tok
    return some .unresolved
  return none

/-- A later name of a path: a member of what the name before it refers to. -/
def memberOf (prev : Def) (name : String) (tok : Nat) (ty : Bool := false) : M Def := do
  let c ← read
  match prev with
  | .module m =>
    if let some d ← inModule m name ty then return d
    if let some d := c.w.reexport m name then
      if ← fits d ty then return d
    if let some d := c.w.byRule m name then
      if ← fits d ty then return d
    if ty then
      if let some (_, cm) := c.w.modules[m]!.children.find? (·.1 == name) then return .module cm
    if let some i ← hidden m name ty then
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

def proposition (w : World) : Def → Bool
  | .item i => w.items[i]!.kind == "PropItem"
  | .planned _ n => ["False", "Dead"].contains n
  | _ => false

/-- `P0132`: a constant or a static in a function has one value, so it can't
name what the function around it binds, nor a `Self` that depends on
parameters (`const.local`). -/
def inConstant (tok : Nat) (d : Def) : M Def := do
  let f := (← read).f
  let s ← get
  let some outside := s.constant | return d
  let refused := match d with
    | .loc _ "nested" => false
    | .loc .. => (s.scopes.drop (s.scopes.length - outside)).any (·.any (·.2 == d))
    | .selfType => s.container.any fun n => f.kind n == "TraitItem" || f.has n "Generics"
    | _ => false
  if refused then
    report "P0132" tok
    return .unresolved
  return d

/-- A path, given the tokens of its names. -/
def path (segs : Array Nat) (ty : Bool := false) (absolute : Bool := false) : M Def := do
  let f := (← read).f
  let mut prev : Def := .unresolved
  for k in [0:segs.size] do
    let tok := segs[k]!
    let name := f.text tok
    let d ← if k == 0 then do
        if absolute then do
          let w := (← read).w
          match w.package name with
          | some pi => pure (.module w.roots[pi]!)
          | none => report "P0100" tok; pure .unresolved
        else if f.kind tok == "SelfUpper" then do
          if (← get).selfType then pure Def.selfType
          else do
            -- reported at each use, not once in the file
            report "P0100" tok
            pure Def.unresolved
        else if let some d ← asmName name tok (ty || segs.size > 1) then pure d
        else do
          let candidate ← lookup name tok (quiet := true)
          if segs.size > 1 && candidate.any (proposition (← read).w) then
            if (← lookup name tok (quiet := true) (ty := true)).isSome then
              report "P0114" tok
              pure Def.unresolved
            else pure candidate.get!
          else match (← lookup name tok (ty := ty || segs.size > 1)) with
            | some d => pure d
            | none => do
              -- Organized library files can qualify a path by its package
              -- without a leading ::. Preserve local names and never let a
              -- library reach into a client package through this fallback.
              let c ← read
              let pi := c.w.package name
              if segs.size > 1 && c.w.isLibrary c.w.files[c.fi]!.pkg &&
                  pi.any (c.w.isLibrary ·) then
                pure (.module c.w.roots[pi.get!]!)
              else
                notFound name tok
                pure Def.unresolved
      else memberOf prev name tok (ty || k + 1 < segs.size)
    let d ← if k == 0 then inConstant tok d else pure d
    use tok d
    prev := d
  return prev

/-- A name that is a value or a type, not a module (`P0108`). -/
def notModule (d : Def) (tok : Nat) : M Unit := do
  if let .module _ := d then report "P0108" tok

/-- The names of a pattern's path: `Shape::Square`, `Opt<T>::Some`. -/
def patSegs (f : SFile) (n : Nat) : Array Nat :=
  ((f.children n).toList.takeWhile (fun t => !["LParen", "LBrace"].contains (f.kind t))
    |>.filter (fun t => ["Ident", "SelfUpper", "SelfLower"].contains (f.kind t))).toArray

/-- What a single name in a pattern is matched against: a constant or a
variant (`ops.pat.const`); `none` when the name binds. -/
def matchedName (tok : Nat) : M (Option Def) := do
  let c ← read
  let name := c.f.text tok
  if (← get).asmCode.isSome && (name == "Set" || name == "Unset") then return some .member
  match (← lookup name tok (quiet := true)) with
  | some (.item i) =>
    let k := c.w.items[i]!.kind
    if k == "StaticItem" then report "P0108" tok
    pure (if k == "ConstItem" || k == "StaticItem" then some (Def.item i) else none)
  | some (.variant i v) =>
    if !c.w.items[i]!.units[v]! then report "P0108" tok
    pure (some (Def.variant i v))
  | _ => pure none

inductive DeclarationOrigin where
  | source | header | localHeader
  deriving BEq, Inhabited

/-- The default a generic parameter declares after `=`. -/
def genericDefault (f : SFile) (p : Nat) : Option Nat :=
  if f.kind p != "GenericParam" && f.kind p != "ConstParam" then none else
  let after := (f.children p).toList.dropWhile (fun c => f.kind c != "Eq")
  after.find? (fun c => !f.isToken c)

/-- `gen.param.default`: a list whose parameters take no default. -/
def noDefaults (g : Nat) : M Unit := do
  let f := (← read).f
  for p in f.nodes g do
    if let some d := genericDefault f p then report "P0116" d

/-- The paths of the bounds of an entry between a closure type's bars: one
type alone, or bounds (`syntax.any.type`). -/
def entryBoundPaths (f : SFile) (p : Nat) : Array Nat :=
  let listed := match f.child p "Bounds" with
    | some bs => (f.nodes bs).foldl (fun acc b => acc ++ (f.nodes b).filter (f.kind · == "PathType")) #[]
    | none => #[]
  (f.child p "PathType").toArray ++ listed

/-- Whether an entry between a closure type's bars says more than one type:
a second bound, `?` or `!` before a path, or a binding. -/
def entryHasBounds (f : SFile) (p : Nat) : Bool :=
  (f.child p "Bounds").isSome ||
  ((f.child p "PathType").map fun t => (f.nodes t).any fun seg =>
    f.kind seg == "PathSeg" && (f.nodes seg).any fun a =>
      f.kind a == "GenericArgs" && (f.child a "TypeBinding").isSome).getD false

/-- Whether a list of type arguments is the form of a trait value type's. -/
def closureForm (f : SFile) (n : Nat) : Bool :=
  let args := f.nodes n
  args.size == 1 && f.kind args[0]! == "ClosureType"

/-- Whether a parameter with these bound paths is a type: unless one of them
is a logical type, which makes it a value. -/
def boundsType (paths : Array Nat) : M Bool := do
  let c ← read
  let f := c.f
  for bound in paths do
    let segs := (f.nodes bound).filter (fun s => f.kind s == "PathSeg")
    let heads := segs.filterMap fun s =>
      (f.children s).find? (fun t => ["Ident", "SelfUpper"].contains (f.kind t))
    let saved ← get
    let d ← path heads true
    set saved
    if c.w.logicalType d then return false
  return true

/-- What a path refers to in one namespace, with nothing recorded. -/
def probe (segs : Array Nat) (ty : Bool) : M Def := do
  let saved ← get
  let d ← path segs ty
  set saved
  return d

/-- The architecture a block names, if this build has its module
(`asm.arch`). -/
def asmArch (name : String) (tok : Nat) : M (Option String) := do
  let w := (← read).w
  let built := (w.foundation.map (w.roots[·]!)).any fun root =>
    (w.modules[root]!.children.find? (·.1 == "arch")).any fun (_, m) =>
      w.modules[m]!.children.any (·.1 == name)
  if asmArches.contains name && built then return some name
  report "P0100" tok
  return none

/-- The names of registers that stand alone as an expression in asm code, in
the order written. -/
def registerMentions (f : SFile) (body : Nat) (arch : String) : Array (String × Nat) := Id.run do
  let mut out := #[]
  for i in [body:f.elems[body]!.next] do
    if f.kind i == "PathExpr" then
      let segs := (f.children i).filter (f.kind · == "PathSeg")
      if segs.size == 1 then
        if let some tok := f.child segs[0]! "Ident" then
          if (registers arch).contains (f.text tok) then out := out.push (f.text tok, tok)
  return out

/-- The language of an `import` is `c`, the one there is a provider for
(`mod.import.language`). -/
def provider (block : Nat) : M Unit := do
  let f := (← read).f
  if let some language := f.child block "Ident" then
    if f.text language != "c" then report "P0133" language

mutual

/-- A path written as `PathSeg` nodes, in an expression or a type. -/
partial def segPath (n : Nat) (ty : Bool := false) : M Unit := do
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
    let d ← path segs ty ((f.children n)[0]?.any (f.kind · == "ColonColon"))
    notModule d segs.back!
    if ty && f.kind n == "PathType" && World.traitValueFormer d &&
        !(extra.any (fun x => x > segs.back! && f.kind x == "GenericArgs")) then
      report "P0129" segs.back!
  for x in extra do
    if f.kind x == "GenericArgs" then
      let st ← get
      let owner := segs.toList.reverse.find? (fun t => t < x)
      let d := owner.bind (fun t => (st.uses.toList.reverse.find? (·.1 == t)).map (·.2))
      let c ← read
      let own := match d, st.container with
        | some .member, some k =>
          if segs.size == 2 && f.kind segs[0]! == "SelfUpper" && owner == some segs[1]! then
            c.w.ownArgumentSpaces c.fi k (f.text segs[1]!)
          else none
        | _, _ => none
      if d.any World.traitValueFormer then anyArgument x
      else
        let spaces := own.getD (d.map c.w.argumentSpaces |>.getD #[])
        genericArguments x spaces
    else visit x

/-- A called path: a value, or an alias of a trait value type, which is
that type's constructor though no value has its name (`gen.any.construct`):
found as a type when no value has the name. -/
partial def calleePath (n : Nat) : M Unit := do
  let c ← read
  let f := c.f
  let segs := ((f.nodes n).filter (fun s => f.kind s == "PathSeg")).filterMap fun s =>
    (f.children s).find? (fun t => ["Ident", "SelfUpper", "SelfLower"].contains (f.kind t))
  let alias ← if segs.isEmpty || f.kind segs[0]! == "SelfLower" then pure false else do
    let value ← probe segs false
    if value != .unresolved then pure false else do
      let ty ← probe segs true
      pure (c.w.isAny ty)
  segPath n alias

partial def genericArguments (n : Nat) (spaces : Array Bool) : M Unit := do
  let f := (← read).f
  for (arg, index) in (f.nodes n).zipIdx do
    if f.kind arg == "PathType" then
      let ty ← match spaces[index]? with
        | some space => pure space
        -- a member only types can find: one name that is a value and no
        -- type is a logical argument (`types.param.index`)
        | none => do
          let segs := ((f.nodes arg).filter (fun s => f.kind s == "PathSeg")).filterMap fun s =>
            (f.children s).find? (fun t => ["Ident", "SelfUpper", "SelfLower"].contains (f.kind t))
          if segs.size != 1 then pure true else
          pure ((← probe segs true) != .unresolved || (← probe segs false) == .unresolved)
      segPath arg ty
    else visit arg

/-- The one type argument of `Any` or `Some`: `<|S: B, ..| -> Body>`
(`syntax.any.type`). Its names are in scope in every bound and the body. -/
partial def anyArgument (n : Nat) : M Unit := do
  let c ← read
  let f := c.f
  if !closureForm f n then
    report "P0129" n
    genericArguments n #[]
    return
  let form := (f.nodes n)[0]!
  let ps := (f.nodes form).filter (fun p => f.kind p == "Param")
  if ps.isEmpty then report "P0129" form
  if (f.child form "Arrow").isNone then report "P0129" form
  push
  let first := (← get).localTypes.size
  let mut names := #[]
  for p in ps do
    match f.child p "Ident" with
    | some tok =>
      names := names.push (f.text tok, tok, "binder")
      typeLocal tok true
    | none => report "P0129" p
  declareAll names
  -- a bound by a logical type makes a logical value
  let named := ps.filter (fun p => (f.child p "Ident").isSome)
  for i in [:named.size] do
    let ty ← boundsType (entryBoundPaths f named[i]!)
    modify fun s => { s with localTypes := s.localTypes.set! (first + i) (names[i]!.2.1, ty) }
  for x in f.nodes form do
    if f.kind x == "Param" then
      for y in f.nodes x do visit y
    else visit x
  pop

/-- The type arguments in a pattern's path, each after its segment
(`syntax.any.pattern`): never new names. -/
partial def patternArguments (n : Nat) (last : Def) : M Unit := do
  let c ← read
  let f := c.f
  let mut owner : Option Nat := none
  for x in f.children n do
    if ["Ident", "SelfUpper", "SelfLower"].contains (f.kind x) then owner := some x
    else if f.kind x == "GenericArgs" then
      let st ← get
      let d := (owner.bind fun t => (st.uses.toList.reverse.find? (·.1 == t)).map (·.2)).getD last
      if World.anyBuiltin d then
        if closureForm f x then anyArgument x else report "P0130" x
      else genericArguments x (c.w.argumentSpaces d)

/-- The path of a pattern, its type arguments and the names in its
`::<..>`. An alias of a trait value type is found as a type when no value
has the name (`gen.any.destructure`). -/
partial def patternPath (n : Nat) : M (Array (String × Nat × String)) := do
  let c ← read
  let f := c.f
  let segs := patSegs f n
  if segs.isEmpty then return #[]
  let saved ← get
  let mut d ← path segs (f.kind n == "StructPat")
  if d == .unresolved && f.kind n == "TupleStructPat" then
    let ty ← probe segs true
    if c.w.isAny ty || ((f.child n "AnyNames").isSome && ty != .unresolved) then
      set saved
      d ← path segs true
  notModule d segs.back!
  patternArguments n d
  let some hidden := f.child n "AnyNames" | return #[]
  if d != .unresolved && !c.w.isAny d then
    report "P0130" hidden
    return #[]
  let mut out := #[]
  for tok in f.children hidden do
    if f.kind tok != "Ident" then continue
    let name := f.text tok
    -- a name repeated in the list is declared twice, not a clash
    if out.any (·.1 == name) then
      out := out.push (name, tok, "hidden")
      continue
    let ty ← probe #[tok] true
    let value ← probe #[tok] false
    let logical := match value with
      | .loc _ "generic" | .loc _ "binder" | .loc _ "hidden" => true
      | _ => false
    if ty != .unresolved || logical then report "P0130" tok
    out := out.push (name, tok, "hidden")
  return out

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
    -- a const generic parameter is not a pattern (`ops.pat.const`)
    if let some (.loc g "generic") ← lookupLocal name then
      use tok (.loc g "generic")
      report "P0108" tok
      return #[]
    match ← matchedName tok with
    | some d =>
      use tok d
      return #[]
    | none => return #[(name, tok, kind)] ++ (← sub)
  | "BindPat" =>
    -- `x @ p` (`ops.pat.bind`), or a proof pattern `Arm @ h` when the name
    -- before `@` is a constructor
    let parts := f.nodes n
    let some first := parts[0]? | sub
    let some tok := f.child first "Ident" | sub
    let after := parts[1]?
    match ← matchedName tok with
    | some d =>
      use tok d
      match after with
      | some a =>
        if f.kind a == "IdentPat" then
          if let some h := f.child a "Ident" then return #[(f.text h, h, "held")]
        pattern a kind
      | none => return #[]
    | none =>
      let own := #[(f.text tok, tok, kind)]
      let some a := after | return own
      if f.kind a == "IdentPat" then
        if let some second := f.child a "Ident" then
          if (← matchedName second).isNone then
            report "P0119" n
            return own
      return own ++ (← pattern a kind)
  | "OrPat" =>
    -- every alternative binds the names of the first (`ops.pat.or`)
    let alts := f.nodes n
    let some a0 := alts[0]? | return #[]
    let first ← pattern a0 kind
    -- one error, at the first name an alternative leaves out or adds
    let mut problem : Option Nat := none
    for alt in alts.extract 1 alts.size do
      let bound ← pattern alt kind
      for (nm, _, _) in first do
        if problem.isNone && !bound.any (·.1 == nm) then problem := some alt
      let mut seen : Array String := #[]
      for (nm, tok, _) in bound do
        if nm != "_" then
          if seen.contains nm then report "P0101" tok
          seen := seen.push nm
        match first.find? (·.1 == nm) with
        | some (_, ftok, fk) => use tok (.loc ftok fk)
        | none => if problem.isNone then problem := some tok
    if let some at_ := problem then report "P0119" at_
    return first
  | "RangePat" =>
    -- each end is a literal or a constant (`ops.pat.range`)
    for e in f.nodes n do
      if f.kind e == "IdentPat" then
        if let some tok := f.child e "Ident" then
          match ← matchedName tok with
          | some d => use tok d
          | none =>
            match ← lookup (f.text tok) tok with
            | some d =>
              use tok d
              if let .loc .. := d then report "P0108" tok
            | none =>
              notFound (f.text tok) tok
              use tok .unresolved
      else
        let _ ← pattern e kind
    return #[]
  | "PathPat" => patternPath n
  | "TupleStructPat" =>
    let hidden ← patternPath n
    return hidden ++ (← sub)
  | "StructPat" =>
    let mut out ← patternPath n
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

/-- The names declared directly in a block: in scope throughout it
(choice 5). -/
partial def nestedItems (n : Nat) : M Unit := do
  let f := (← read).f
  let mut seen : Array (String × Bool) := #[]
  for c in f.nodes n do
    if itemKinds.contains (f.kind c) then
      if let some tok := nameTokOf f c then
        -- `P0101`: two of one block with one name in one namespace
        let named := (f.text tok, typeKind (f.kind c))
        if seen.contains named then report "P0101" tok
        seen := seen.push named
        match (← read).w.localItem (← read).fi tok with
        | some i => declare (f.text tok) (.item i)
        | none =>
          declare (f.text tok) (.loc tok "nested")
          typeLocal tok (typeKind (f.kind c))

/-- Generic parameters: all in scope in each other's bounds (choice 6). -/
partial def generics (n : Nat) : M Unit := do
  let c ← read
  let f := c.f
  let some g := f.child n "Generics" | return
  let first := (← get).localTypes.size
  let mut names := #[]
  for p in f.nodes g do
    if let some tok := f.child p "Ident" then
      names := names.push (f.text tok, tok, "generic")
      typeLocal tok (f.kind p != "ConstParam")
  declareAll names
  -- Bounds can refer to type parameters of an enclosing impl or trait.
  -- Probe their heads in the lexical type namespace before walking uses.
  let params := (f.nodes g).filter (fun p => (f.child p "Ident").isSome)
  for i in [:params.size] do
    let p := params[i]!
    let some bs := f.child p "Bounds" | continue
    let mut ty := f.kind p != "ConstParam"
    for b in f.nodes bs do
      for bound in f.nodes b do
        if !ty || f.kind bound != "PathType" then continue
        let segs := (f.nodes bound).filter (fun s => f.kind s == "PathSeg")
        let heads := segs.filterMap fun s =>
          (f.children s).find? (fun t => ["Ident", "SelfUpper"].contains (f.kind t))
        let saved ← get
        let d ← path heads true
        set saved
        -- `Self`, or `Self::Key` or `T::Key`, an associated type: never a
        -- trait, so a parameter it bounds is a value of it
        ty := !(c.w.logicalType d || match d with | .member | .selfType => true | _ => false)
    modify fun s => { s with localTypes := s.localTypes.set! (first + i) (names[i]!.2.1, ty) }
  -- `gen.param.default.order`: no default mentions its own parameter or a
  -- later one, and none is missing after the first. No list of arguments
  -- writes the type of a closure, so its hidden parameter needs none.
  let decls := params.filterMap (fun p => f.child p "Ident")
  let mut defaulted := false
  for p in f.nodes g do
    let before := (← get).uses.size
    for x in f.nodes p do visit x
    let some i := params.findIdx? (· == p) | continue
    match genericDefault f p with
    | some d =>
      let stop := f.elems[d]!.next
      let us := (← get).uses
      let later := (us.extract before us.size).find? fun (tok, df) =>
        d ≤ tok && tok < stop && match df with
          | .loc t "generic" => (decls.extract i decls.size).contains t
          | _ => false
      if let some (tok, _) := later then report "P0116" tok
      defaulted := true
    | none =>
      let closure := (f.child p "Ident").any (isClosureGeneric <| f.text ·)
      if defaulted && !closure then report "P0116" p

/-- Parameters in order: each type sees the parameters before it, and a
name may not repeat (`P0101`). -/
partial def params (ps : Nat) (kind : String) : M Unit := do
  let f := (← read).f
  let mut seen : Array String := #[]
  for p in f.nodes ps do
    let mut bindings := #[]
    match f.kind p with
    | "ClosureParam" =>
      for x in f.nodes p do
        if !isPattern (f.kind x) then visit x
      for x in f.nodes p do
        if isPattern (f.kind x) then bindings := bindings ++ (← pattern x "let")
    | "Param" | "SelfParam" =>
      for x in f.nodes p do visit x
      if f.kind p == "SelfParam" then
        if let some t := f.child p "SelfLower" then bindings := #[("self", t, "self")]
      else if let some t := f.child p "Ident" then bindings := #[(f.text t, t, kind)]
    | _ => visit p
    for (nm, tok, k) in bindings do
      if nm != "_" then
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

partial def function (n : Nat) (origin : DeclarationOrigin) : M Unit := do
  let c ← read
  let f := c.f
  let mut owner := none
  let note := f.child n "TrustedNote"
  let standard := c.w.pkgs[c.w.files[c.fi]!.pkg]!.standard
  if let some t := note then
    let hasBody := f.has n "Block"
    let invalid := match origin with
      | .source => if hasBody then c.inHeader else !standard
      | .header => hasBody || f.has n "Logic"
      | .localHeader => hasBody || f.has n "Logic" || !standard
    if invalid ||
        !((f.child t "Str").any fun tok => validTrustReason (f.text tok)) then
      trustError t
    else if f.has n "Block" then owner := some (n,t)
  push
  generics n
  if let some ps := f.child n "Params" then params ps "param"
  -- `#[decreases(e)]`: the measure is over the parameters
  -- (`logic.fn.total`); `#[decidable(p)]` names a function
  -- (`logic.decide.fn.proof`). No other attribute holds a node.
  for a in f.nodes n do
    if f.kind a == "Attr" then
      for m in f.nodes a do
        if f.kind m == "Decidable" then for p in f.nodes m do visit p
        else visit m
  let mut results := #[]
  if let some r := f.child n "Ret" then
    match f.child r "NamedRet" with
    | some nr =>
      push
      for p in f.nodes nr do
        for x in f.nodes p do visit x
        if let some tok := f.child p "Ident" then
          results := results.push (f.text tok, tok, "result")
          declare (f.text tok) (.loc tok "result")
      pop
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
    if !standard && toCome f b then report "P0111" b
    let sig := (← get).signature
    modify fun s => { s with signature := none, trustedBody := owner }
    visit b
    modify fun s => { s with signature := sig, trustedBody := none }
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
      if let some tok := nameTokOf f c then
        declare (f.text tok) (.loc tok "associated")
        typeLocal tok (f.kind c == "TypeItem")
  for c in f.nodes l do visit c

partial def item (n : Nat) (origin : DeclarationOrigin := .source) : M Unit := do
  let f := (← read).f
  let old := (← get).signature
  let surroundingBody := (← get).trustedBody
  let inherited := (← get).memberVis
  let vis := inherited.getD (visOf f n)
  modify fun s => { s with signature := if vis == .file then none else some vis, memberVis := none, trustedBody := none }
  if inherited.isSome && f.has n "Vis" then report "P0112" ((f.child n "Vis").get!)
  withReader (fun c => {c with inHeader := c.inHeader || origin != .source}) (itemContents n vis origin)
  modify fun s => { s with signature := old, memberVis := inherited, trustedBody := surroundingBody }

partial def itemContents (n : Nat) (vis : Vis) (origin : DeclarationOrigin) : M Unit := do
  let c ← read
  let f := c.f
  let skip := ["Generics", "Vis", "Attr", "TrustedNote"]
  match f.kind n with
  | "FnItem" => function n origin
  | "StructItem" =>
    -- `trusted ".." struct x` is a claim about foreign code
    -- (`foreign.thread.object`)
    if let some t := f.child n "TrustedNote" then
      let reason := (f.child t "Str").any fun tok => validTrustReason (f.text tok)
      if origin matches .source || !reason then trustError t
    push
    generics n
    -- `#[repr(align(e))]` is over the const parameters (`layout.repr.align`)
    if let some align := f.declaredAlign n then visit align
    for c in f.nodes n do
      if skip.contains (f.kind c) then continue
      if f.kind c == "FieldList" then
        -- a field's type sees the fields before it (`types.struct.dependent`)
        for fld in f.nodes c do
          let fv := visOf f fld
          if visRank fv > visRank vis then report "P0106" ((f.child fld "Vis").getD fld)
          modify fun s => { s with signature := if fv == .file then none else some fv }
          for x in f.nodes fld do
            if let some guard_ := f.child x "FieldCheck" then
              for expr in f.nodes guard_ do visit expr
            if !skip.contains (f.kind x) then visit x
          if let some tok := f.child fld "Ident" then
            declare (f.text tok) (.loc tok "field")
            modify fun s => { s with fieldVis := s.fieldVis.push (tok, fv) }
      else if f.kind c == "Params" then params c "param"
      else visit c
    pop
  | "TraitItem" | "ImplItem" =>
    let outer := (← get).selfType
    let outerContainer := (← get).container
    modify fun s => { s with selfType := true, container := some n }
    push
    if f.kind n == "ImplItem" then
      if let some g := f.child n "Generics" then noDefaults g
    if let some l := f.child n "ItemList" then
      for m in f.nodes l do
        if let some g := f.child m "Generics" then
          if f.kind m == "TypeItem" then noDefaults g
          else if f.kind n == "ImplItem" && f.has n "For" then noDefaults g
    generics n
    let mut heads := #[]
    for x in f.nodes n do
      if !skip.contains (f.kind x) && f.kind x != "ItemList" then
        visit x
        if f.kind x == "PathType" then
          let toks := (f.nodes x).filter (fun t => f.kind t == "PathSeg")
          if let some seg := toks.back? then
            if let some tok := (f.children seg).find? (fun t => ["Ident", "SelfUpper"].contains (f.kind t)) then
              let ds := (← get).uses
              if let some (_, d) := ds.reverse.find? (·.1 == tok) then heads := heads.push (x, d)
    let mut interface : Option Nat := none
    if f.kind n == "ImplItem" then
      let here := c.w.files[c.fi]!.module
      let origin := fun d => match c.w.canonical d with
        | Def.item i => some c.w.items[i]!.module
        | Def.builtin m _ | Def.planned m _ => c.w.stdModule m
        | _ => none
      if f.has n "For" then
        if let (some (ip, id), some (tp, td)) := (heads[0]?, heads[1]?) then
          if let Def.item i := id then interface := some i
          -- A structural model belongs to the modeled type (RFC 0072).
          let mut owner := td
          if let .planned "logical" "ModelOf" := c.w.canonical td then
            let args := (f.nodes tp).filterMap (fun seg => f.child seg "GenericArgs")
            if let some inner := args.back?.bind (fun a => f.child a "PathType") then
              if let some seg := ((f.nodes inner).filter (fun t => f.kind t == "PathSeg")).back? then
                if let some tok := (f.children seg).find? (fun t => ["Ident", "SelfUpper"].contains (f.kind t)) then
                  if let some (_, d) := (← get).uses.reverse.find? (·.1 == tok) then owner := d
          -- a crate loaded from its module roots is checked whole, by the
          -- types (`mod.coherence`): the standard crates
          if let (some im, some tm) := (origin id, origin owner) then
            if im != here && tm != here && !c.w.isLibrary c.w.files[c.fi]!.pkg then
              report "P0109" ip
      else if let some (tp, td) := heads[0]? then
        match c.w.canonical td with
        | .builtin "prim" _ =>
          if c.w.stdModule "prim" != some here then report "P0109" tp
        | .item i =>
          if c.w.modules[c.w.items[i]!.module]!.pkg != c.w.files[c.fi]!.pkg then report "P0109" tp
        | _ => pure ()
    let inherited := if f.kind n == "TraitItem" then some vis
      else interface.map (fun i => c.w.items[i]!.vis)
    modify fun s => { s with memberVis := inherited }
    if let some i := interface then
      let it := c.w.items[i]!
      let source := c.w.files[it.file]!.src
      let members := ((source.child it.node "ItemList").map source.nodes).getD #[]
      let allowed := members.filterMap (fun m => (nameTokOf source m).map source.text)
      if let some l := f.child n "ItemList" then
        for m in f.nodes l do
          if let some t := nameTokOf f m then
            if !allowed.contains (f.text t) then report "P0112" t
    itemList n
    modify fun s => { s with memberVis := none }
    pop
    modify fun s => { s with selfType := outer, container := outerContainer }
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
  | "ConstItem" | "StaticItem" =>
    let around := (← get).constant
    if (nameTokOf f n).any fun tok => (c.w.localItem c.fi tok).isSome then
      modify fun s => { s with constant := some s.scopes.length }
      if let some mark := f.child n "Mut" then report "P0132" mark
    for x in f.children n do
      if f.kind x == "Eq" then modify fun s => { s with signature := none }
      else if !f.isToken x then visit x
    modify fun s => { s with constant := around }
  | "ForeignBlock" =>
    provider n
    if let some list := f.child n "ItemList" then
      for decl in fileDecls f list do
        if itemKinds.contains (f.kind decl) || f.kind decl == "ImplItem" then
          item decl .localHeader
  | "UseItem" => pure ()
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
    else if f.kind c == "PermBinds" then held := held ++ permBindNames f c
    else visit c
  -- `h: let p = e else { .. };` (`ops.match.named.let`)
  if let some h := f.child n "Ident" then declare (f.text h) (.loc h "held")
  if let some p := pat then declareAll (← pattern p "let")
  for (nm, t, k) in held do declare nm (.loc t k)

/-- The names `# (..)` or `# {..}` binds after a `let`, a `let` link or a
`for` pattern (`fn.contract.explicit`). -/
partial def permBindNames (f : SFile) (c : Nat) : Array (String × Nat × String) := Id.run do
  let mut held := #[]
  for t in f.children c do
    if f.kind t == "Ident" then held := held.push (f.text t, t, "held")
  if let some named := f.child c "NamedPerms" then
    for entry in f.nodes named do
      let names := (f.children entry).filter (fun t => f.kind t == "Ident")
      if let some binding := names[1]? then
        held := held.push (f.text binding, binding, "held")
  return held

/-- Whether a condition has a `let` link (`ops.match.let-chain`). -/
partial def hasLetLink (f : SFile) (c : Nat) : Bool :=
  match f.kind c with
  | "LetExpr" => true
  | "BinExpr" => (f.nodes c).any (hasLetLink f)
  | _ => false

/-- `(h: c) && d`: `h` is in scope in the later operands of its chain
only (`logic.facts.flow.named`). -/
partial def chain (n : Nat) (op : String) : M Unit := do
  let f := (← read).f
  let operands := chainOperands f n op
  let outer := (← get).condStart
  let opened := outer.isNone
  if opened then discard beginCondition
  let mut named := #[]
  for i in [0:operands.size] do
    let o := operands[i]!
    if f.kind o != "NamedCond" then
      visit o
    else
      for c in f.nodes o do visit c
      match f.child o "Ident" with
      | some h =>
        if i + 1 < operands.size then
          conditionName h
          declare (f.text h) (.loc h "held")
          named := named.push h
        else report "P0120" o
      | none => report "P0120" o
  if opened then endCondition outer
  -- the names end with the chain; a `let` link's names do not
  for h in named do forget (.loc h "held")

/-- `if c { a } else { b }` and `while c { a }`: the `let` links of `c`
bind in the links after them and in `a`, not in `b` (`ops.match.if-let`);
`if h: c` binds `h` in `a` and `b`, not in `c` (`ops.match.named`). -/
partial def conditional (n : Nat) : M Unit := do
  let f := (← read).f
  -- a loop's `gives` stands between the condition and the body, and sees
  -- only what is in scope before the loop (`ops.loop.gives`)
  let parts := (f.nodes n).filter (fun c => f.kind c != "Gives")
  let (some cond, some first) := (parts[0]?, parts[1]?) | for c in parts do visit c
  if let some g := f.child n "Gives" then visit g
  let name := f.child n "Ident"
  push
  let outer ← beginCondition
  if let some h := name then conditionName h
  visit cond
  endCondition outer
  if let some h := name then declare (f.text h) (.loc h "held")
  visit first
  pop
  if let some e := parts[2]? then
    push
    -- the `else` of a condition with a `let` knows no name (`ops.match.named.let`)
    if let some h := name then
      if !hasLetLink f cond then declare (f.text h) (.loc h "held")
    visit e
    pop

/-- Resolve the head of a for or using before declaring its pattern. A head
may itself be a block. A using statement binds for the enclosing block. -/
partial def bindAfterHead (n : Nat) (inBlock : Bool) : M Unit := do
  let f := (← read).f
  let parts := f.nodes n
  let pat := parts.find? (fun c => isPattern (f.kind c))
  -- a `using` block's key: `using<k> ..`, bound with the pattern
  let key := parts.find? (fun c => f.kind c == "UsingKey")
  -- `for x # (st) in ..` binds the step's proof in the body and the
  -- `else` block (`ops.for.place`); a loop's `gives` sees only what is in
  -- scope before the loop (`ops.loop.gives`)
  let binds := parts.find? (fun c => f.kind c == "PermBinds")
  let gives := parts.find? (fun c => f.kind c == "Gives")
  let expressions := parts.filter (fun c =>
    some c != pat && some c != key && some c != binds && some c != gives)
  if let some head := expressions[0]? then visit head
  if let some g := gives then visit g
  if inBlock then push
  if let some k := key then
    for p in (f.nodes k).filter (fun c => isPattern (f.kind c)) do
      declareAll (← pattern p "let")
  if let some p := pat then declareAll (← pattern p "let")
  if let some b := binds then
    for (nm, t, k) in permBindNames f b do declare nm (.loc t k)
  for body in expressions.extract 1 expressions.size do visit body
  if inBlock then pop

/-- A closure or a quantifier: its parameters in scope in its body. Their
names are bound as a `let` binds. -/
partial def closure (n : Nat) : M Unit := do
  let f := (← read).f
  push
  for c in f.nodes n do
    if f.kind c == "Params" then params c "param"
    -- what each call supplies (`fn.closure.needs`)
    else if f.kind c == "Needs" then contract c "held"
    else visit c
  pop

partial def visit (n : Nat) : M Unit := do
  let f := (← read).f
  match f.kind n with
  | "PathExpr" => segPath n
  | "PathType" => segPath n true
  | "CallExpr" =>
    for c in f.nodes n do
      if f.kind c == "PathExpr" then calleePath c else visit c
  | "MethodCall" =>
    for c in f.nodes n do
      if f.kind c == "GenericArgs" then genericArguments c #[] else visit c
  | "QualifiedExpr" | "QualifiedType" =>
    let mut interface := Def.unresolved
    let mut member := none
    let mut afterAs := false
    for c in f.children n do
      match f.kind c with
      | "As" => afterAs := true
      | "PathType" =>
        segPath c true
        if afterAs then
          if let some last := ((f.nodes c).filter (fun seg => f.kind seg == "PathSeg")).back? then
            if let some name := (f.children last).find? (fun tok => ["Ident", "SelfUpper"].contains (f.kind tok)) then
              let state ← get
              interface := ((state.uses.toList.reverse.find? (·.1 == name)).map (·.2)).getD .unresolved
          afterAs := false
      | "Ident" =>
        use c .member
        member := some (f.text c)
      | "GenericArgs" =>
        let kind := if f.kind n == "QualifiedExpr" then "FnItem" else "TypeItem"
        let w := (← read).w
        let spaces := member.map (fun name => w.qualifiedArgumentSpaces interface name kind)
        genericArguments c (spaces.getD #[])
      | _ => if !f.isToken c then visit c
  | "TakeExpr" =>
    for child in f.nodes n do
      if f.kind child == "CallExpr" then
        for part in f.nodes child do
          if f.kind part == "PathExpr" then segPath part true else visit part
      else if f.kind child == "PathExpr" then segPath child true
      else visit child
  -- a dependent tuple type (RFC 0081): a named component is seen by the
  -- types after it, and nowhere else (`types.tuple.dependent`)
  | "TupleType" =>
    if (f.child n "Param").isSome then
      push
      params n "component"
      pop
    else for c in f.nodes n do visit c
  -- a pointer type: only its `gives` sees the names of the result (`fn.pointer`)
  | "FnType" =>
    let mut arrow := false
    let mut result := none
    let mut given := none
    for c in f.children n do
      if f.kind c == "Arrow" then arrow := true
      else if f.kind c == "Gives" then given := some c
      else if arrow && f.kind c == "TupleType" && (f.child c "Param").isSome then result := some c
      else if !f.isToken c then visit c
    push
    if let some c := result then params c "component"
    if let some c := given then visit c
    pop
  | "ProofType" =>
    for c in f.nodes n do
      if f.kind c == "PathType" then segPath c false else visit c
  | "StructExpr" =>
    for c in f.nodes n do
      if f.kind c == "PathExpr" then segPath c true else visit c
  | "Block" =>
    push
    nestedItems n
    for c in f.nodes n do visit c
    pop
  | "LetStmt" => letStmt n
  | "IfExpr" | "WhileExpr" => conditional n
  | "BinExpr" =>
    match chainOp f n with
    | some op => chain n op
    | none => for c in f.nodes n do visit c
  | "NamedCond" =>
    -- a name anywhere but on a non-last operand of a chain
    report "P0120" n
    for c in f.nodes n do visit c
  | "LetExpr" =>
    -- a `let` link: its value sees what the links before it bind; its
    -- pattern binds for those after it
    for c in f.nodes n do
      if !isPattern (f.kind c) && f.kind c != "PermBinds" then visit c
    for c in f.nodes n do
      if isPattern (f.kind c) then declareAll (← pattern c "let")
    -- `let p # (st) = e`: its call's proofs (`ops.for.place`)
    if let some b := f.child n "PermBinds" then
      for (nm, t, k) in permBindNames f b do declare nm (.loc t k)
  | "UsingExpr" | "ForExpr" => bindAfterHead n true
  | "AsmExpr" =>
    -- The compiler's P0300 for the block is a limit of the compiler and no
    -- rule, so it is not modelled.
    let named := f.child n "Ident"
    let arch ← match named with
      | none => pure none
      | some tok => asmArch (f.text tok) tok
    let inputs := match f.child n "AsmInputs" with
      | some l => (f.nodes l).filter (f.kind · == "AsmInput")
      | none => #[]
    let outer ← get
    -- nothing in code for another architecture is looked up (`asm.arch`)
    if let some arch := arch then
      modify fun s => { s with asmInput := some arch }
      for i in inputs do
        for c in f.nodes i do visit c
      modify fun s => { s with asmInput := outer.asmInput }
      push
      let mut seen : Array String := #[]
      for i in inputs do
        if let some tok := f.child i "Ident" then
          let name := f.text tok
          if seen.contains name then report "P0101" tok
          else if name != "flags" && (registers arch).contains name then
            seen := seen.push name
            declare name (.loc tok "register")
          else report "P0100" tok
      if let some body := f.child n "Block" then
        for (name, tok) in registerMentions f body arch do
          if !seen.contains name then
            seen := seen.push name
            if (← lookup name tok (quiet := true)).isSome then report "P0101" tok
            declare name (.loc tok "register")
        -- the labels are in scope in all of the block (`asm.label`)
        let mut labels : Array String := #[]
        for l in f.nodes body do
          if f.kind l == "LabelStmt" then
            if let some tok := f.child l "Label" then
              let name := f.text tok
              if labels.contains name then report "P0101" tok
              else
                labels := labels.push name
                declare name (.loc tok "label")
        modify fun s => { s with asmCode := some arch }
        visit body
        modify fun s => { s with asmCode := outer.asmCode }
      pop
  | "LabelStmt" =>
    if let some needs := f.child n "Needs" then contract needs "held"
  | "LabelExpr" =>
    if let some tok := f.child n "Label" then
      match ← lookupLocal (f.text tok) with
      | some d => use tok d
      | none => report "P0100" tok; use tok .unresolved
  | "AssumeExpr" =>
    let owner := (← get).trustedBody
    if let some (decl,marker) := owner then
      modify fun s => {s with ownedAssumptions := s.ownedAssumptions.push #[n,decl,marker]}
    trustError n (owner.map Prod.snd)
    for c in f.nodes n do visit c
  | "ClosureExpr" =>
    let owner := (← get).trustedBody
    modify fun s => { s with trustedBody := none }
    closure n
    modify fun s => { s with trustedBody := owner }
  | "ClosureType" =>
    -- after any name but `Any`, each entry is one type (`syntax.any.type`)
    for p in f.nodes n do
      if f.kind p == "Param" && entryHasBounds f p then report "P0129" p
    push
    params n "param"
    pop
  | "QuantExpr" => closure n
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
    -- `h: p if g =>`: `h` proves the guard too, so it is in scope in the
    -- body only (`ops.match.named`)
    push
    let outer ← beginCondition
    if let some h := f.child n "Ident" then conditionName h
    let parts := f.nodes n
    -- the arm's name and its pattern's names are one group: none repeats
    -- (`P0101`)
    let mut bound : Array String := #[]
    if let some p := parts[0]? then
      if isPattern (f.kind p) then
        let names ← pattern p "let"
        declareAll names
        bound := names.map (·.1)
      else visit p
    let rest := parts.extract 1 parts.size
    for i in [0:rest.size] do
      if i + 1 == rest.size then
        endCondition outer
        if let some h := f.child n "Ident" then
          if bound.contains (f.text h) then report "P0101" h
          declare (f.text h) (.loc h "held")
      visit rest[i]!
    if rest.isEmpty then endCondition outer
    pop
  | "MatchesExpr" =>
    -- `matches!(e, p if g)`: `p`'s names are in scope in the guard only
    let parts := f.nodes n
    if let some e := parts[0]? then visit e
    push
    if let some p := parts[1]? then
      if isPattern (f.kind p) then declareAll (← pattern p "let") else visit p
    for c in parts.extract 2 parts.size do visit c
    pop
  | k =>
    if itemKinds.contains k || k == "ImplItem" || k == "UseItem" || k == "ForeignBlock" then item n
    else for c in f.nodes n do visit c

end

/-! ## Imports (`mod.use`) -/

/-- All visible bindings of a selected import name, independently per namespace. -/
def importTargets (m : Nat) (tok : Nat) : M (Array Def) := do
  let c ← read
  let name := c.f.text tok
  let mut ds := #[]
  for ty in [true, false] do
    if let some d ← inModule m name ty then ds := ds.push d
    else if ty then
      if let some (_, cm) := c.w.modules[m]!.children.find? (·.1 == name) then
        ds := ds.push (.module cm)
      else if let some d := c.w.reexport m name <|> c.w.byRule m name then
        if ← fits d ty then ds := ds.push d
    else if let some d := c.w.reexport m name <|> c.w.byRule m name then
      if ← fits d ty then ds := ds.push d
  if ds.isEmpty then
    if let some i := (c.w.named m name).head? then
      report "P0102" tok
      ds := ds.push (.item i)
    else
      notFound name tok
      use tok .unresolved
  let unique := ds.foldl (fun acc d => if acc.contains d then acc else acc.push d) #[]
  for d in unique do use tok d
  return unique

def bring (tok : Nat) (d : Def) : M Unit := do
  let c ← read
  let s ← get
  let name := c.f.text tok
  let share (a b : Def) : Bool :=
    [true, false].any fun ty => inNamespace c.w s.localTypes a ty && inNamespace c.w s.localTypes b ty
  let fm := c.w.files[c.fi]!.module
  let declared := (c.w.named fm name).any fun i =>
    c.w.visible c.w.items[i]! c.fi && share (.item i) d
  let imported := s.imports.any fun (nm, old) =>
    nm == name && share old d
  if declared || imported then report "P0104" tok
  else modify fun st => { st with imports := st.imports.push (name, d) }

def imports : M Unit := do
  let c ← read
  let f := c.f
  for it in f.nodes 0 do
    if f.kind it != "UseItem" then continue
    let u := f.useParts it
    let list := u.list
    let segs := u.segs
    let alias := u.alias
    if segs.isEmpty then continue
    let mut mod := c.w.files[c.fi]!.module
    match c.w.anchored mod [f.text segs[0]!] with
    | some (m, _) => mod := m
    | none =>
      let some pkg := c.w.package (f.text segs[0]!) | report "P0103" segs[0]!; continue
      mod := c.w.roots[pkg]!
    use segs[0]! (.module mod)
    if list.isSome && alias.isSome then
      report "P0103" alias.get!
      continue
    let count := if list.isSome then segs.size else segs.size - 1
    let mut ok := true
    -- the enum that ends the path, whose variants are named
    let mut enum : Option Nat := none
    for k in [1:count] do
      let t := segs[k]!
      if !ok then continue
      -- only `super` repeats: `super::super::name`
      if f.text t == "super" && f.text segs[k-1]! == "super" then
        match c.w.parentModule mod with
        | some m => mod := m; use t (.module m)
        | none => report "P0103" t; ok := false
        continue
      match c.w.modules[mod]!.children.find? (·.1 == f.text t) with
      | some (_, m) => mod := m; use t (.module m)
      | none =>
        enum := if k + 1 == count then c.w.enumNamed mod (f.text t) else none
        match enum with
        | some i => use t (.item i)
        | none => report "P0103" t; ok := false
    if !ok then continue
    let targets := fun (t : Nat) => match enum with
      | none => importTargets mod t
      | some i => do
        match c.w.variantNamed i (f.text t) with
        | some d => use t d; return #[d]
        | none => report "P0103" t; return #[]
    match list with
    | none =>
      let tok := alias.getD segs.back!
      if segs.size == 1 then bring tok (.module mod)
      else for d in (← targets segs.back!) do bring tok d
    | some es =>
      -- each entry, `name [as alias]`; `self` is the module itself
      for (t, a) in es do
        if f.kind t == "SelfLower" then bring (a.getD segs.back!) (.module mod)
        else for d in (← targets t) do bring (a.getD t) d

/-- A module loaded from its module roots imports for all its files: a
file there sees the imports its module's other files write (`mod.use`),
as a spec's implementation sees the spec's (`mod.spec`). The standard
crates are loaded so. Each is resolved where it is written, and reported
there. -/
def moduleImports : M Unit := do
  let c ← read
  let wf := c.w.files[c.fi]!
  if !c.w.isLibrary wf.pkg then return
  for (other, j) in c.w.files.zipIdx do
    if j == c.fi || other.module != wf.module then continue
    let s ← get
    let (_, s') := (imports.run { c with fi := j, f := other.src }).run
      { s with uses := #[], errors := #[], missing := #[] }
    set { s with imports := s'.imports }

/-! ## The rules about packages and modules -/

/-- Directed package imports; modules in the same package do not form edges. -/
def packageCycles (w : World) : Array (Nat × String × Nat) := Id.run do
  let mut edges : Array (Array (Nat × Nat × Nat)) := Array.replicate w.pkgs.size #[]
  for fi in [0:w.files.size] do
    let wf := w.files[fi]!
    for n in wf.src.nodes 0 do
      if wf.src.kind n != "UseItem" then continue
      if let some t := (wf.src.useParts n).segs[0]? then
        if let some p := w.package (wf.src.text t) then
          if p != wf.pkg then edges := edges.modify wf.pkg (·.push (p, fi, t))
  let mut out := #[]
  for start in [0:edges.size] do
    let rec search (fuel : Nat) (current : Nat) (seen : List Nat) : Option (List Nat) :=
      match fuel with
      | 0 => none
      | fuel + 1 => (edges[current]!).toList.findSome? fun (dest, _, _) =>
        if dest == start then some seen
        else if seen.contains dest then none
        else search fuel dest (seen ++ [dest])
    if let some cycle := search (w.pkgs.size + 1) start [start] then
      if cycle.all (start ≤ ·) then
        let next := (cycle[1]?).getD start
        if let some (_, fi, tok) := edges[start]!.find? (·.1 == next) then
          out := out.push (fi, "P0107", tok)
  return out

/-- `mod.std`: a package of the program named `std`, at its first
declaration or the start of its first file. -/
def namedStd (w : World) : Array (Nat × String × Nat) := Id.run do
  let mut out := #[]
  for pi in [0:w.pkgs.size] do
    if (w.pkgs[pi]!.name == "std" || w.pkgs[pi]!.name == "foundation") && !w.isLibrary pi then
      let files := (List.range w.files.size).filter (fun fi => w.files[fi]!.pkg == pi)
      let first := files.findSome? fun fi =>
        let src := w.files[fi]!.src
        ((fileDecls src 0).find? (fun c => itemKinds.contains (src.kind c) || src.kind c == "ImplItem"))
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
      b.module == a.module && b.name == a.name && a.shareNs b && !a.isLocal && !b.isLocal &&
      (a.vis != .file || b.vis != .file || a.file == b.file)
    if clash then out := out.push (a.file, "P0101", a.nameTok)
  return out

structure FileResult where
  ownedAssumptions : Array (Array Nat)
  trustSites : Array (Nat × Option Nat)
  pkg : String
  path : String
  uses : Array (Nat × String)
  errors : Array (String × Nat)

def resolveFile (w : World) (pre : List (String × Def)) (fi : Nat) : FileResult × Array String :=
  let f := w.files[fi]!.src
  let ctx : Ctx := { w, fi, f, prelude := pre }
  let run : M Unit := do
    -- Both blocks share the module's imports. Only record the tokens
    -- and diagnostics that belong to the file being compared.
    if f.block.isSome then
      for sibling in [0:w.files.size] do
        let other := w.files[sibling]!
        if sibling != fi && other.module == w.files[fi]!.module && other.src.block.isSome then
          let (_, inherited) := (imports { ctx with fi := sibling, f := other.src }).run {}
          modify fun st => { st with imports := st.imports ++ inherited.imports }
    imports
    moduleImports
    for c in f.nodes 0 do
      if f.kind c == "ForeignBlock" then
        provider c
        if let some l := f.child c "ItemList" then
          for d in fileDecls f l do
            if itemKinds.contains (f.kind d) || f.kind d == "ImplItem" then item d .header
      else visit c
    let s ← get
    for (_, tok) in s.missing do report "P0100" tok
  let ((), st) := (run ctx).run {}
  ({ pkg := w.pkgs[w.files[fi]!.pkg]!.name, path := f.path,
     uses := st.uses.map (fun (t, d) => (t, w.render d)),
     errors := st.errors, trustSites := st.trustSites, ownedAssumptions := st.ownedAssumptions }, st.unsupported)

/-- Resolve every file. The result is for each file of the packages that
are not `std`, or of `std` when it is the only package. -/
def resolveAll (pkgs : Array SPackage) (planned : Array (String × String)) :
    Array FileResult × Array String := Id.run do
  let w := (build pkgs planned).withReexports
  let pre := w.preludeDefs
  let alone := pkgs.all (·.standard)
  let mut out := #[]
  let mut unsup := #[]
  let extra := namedStd w ++ duplicates w ++ packageCycles w
  for fi in [0:w.files.size] do
    if w.isLibrary w.files[fi]!.pkg && !alone then continue
    let (r, u) := resolveFile w pre fi
    unsup := unsup ++ u
    let f := w.files[fi]!.src
    let more := (extra.filter (·.1 == fi)).map fun (_, code, tok) => (code, f.line tok)
    out := out.push { r with errors := r.errors ++ more }
  return (out, unsup)

end Reference.Resolve
