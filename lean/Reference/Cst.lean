import Lean.Data.Json

/-!
The syntax trees the reference stages read, as the compiler's parser makes
them and `cargo xtask lean-compare` writes them (`design/lean-references.md`).

A tree is one array of elements in the order of the source: a node is
followed by everything inside it, and each element records the index of the
first element after it and its contents. The children of a node are found by
hopping from one to the next.
-/

namespace Reference

open Lean

/-- One element of a tree: a node, or a token. -/
structure Elem where
  kind : String
  token : Bool
  start : Nat
  stop : Nat
  /-- the first element that is not this one or inside it -/
  next : Nat
  deriving Inhabited

/-- A source file of a package: its path from the package's root, its text,
and its tree. -/
structure SFile where
  path : String
  bytes : ByteArray
  elems : Array Elem
  /-- the byte offset at which each line starts -/
  lines : Array Nat
  /-- The block of a module with a spec that the file holds (`mod.spec`):
  `spec` or `impl`; none for a plain module's file. -/
  block : Option String := none
  /-- Start of the suffix added by derive expansion. -/
  generatedFrom : Option Nat := none
  /-- Generated range and the start of the derive request that emitted
  it. Code copied from a field test
  has the test as its origin instead and has no extra visibility. -/
  deriveItems : Array ((Nat × Nat) × Nat) := #[]
  /-- Traits in lexical scope, as resolved before type checking. -/
  methodScopes : Array ((Nat × Nat) × String) := #[]
  deriving Inhabited

structure SPackage where
  name : String
  standard : Bool
  files : Array SFile
  deriving Inhabited

namespace SFile

def kind (f : SFile) (i : Nat) : String := f.elems[i]!.kind

def isToken (f : SFile) (i : Nat) : Bool := f.elems[i]!.token

/-- The children of a node, in order. -/
def children (f : SFile) (i : Nat) : Array Nat := Id.run do
  let stop := f.elems[i]!.next
  let mut out := #[]
  let mut j := i + 1
  let mut fuel := f.elems.size
  while j < stop && fuel > 0 do
    out := out.push j
    j := f.elems[j]!.next
    fuel := fuel - 1
  return out

/-- The children that are nodes, not tokens. -/
def nodes (f : SFile) (i : Nat) : Array Nat :=
  (f.children i).filter (fun j => !f.isToken j)

/-- The first child of a kind. -/
def child (f : SFile) (i : Nat) (k : String) : Option Nat :=
  (f.children i).find? (fun j => f.kind j == k)

def has (f : SFile) (i : Nat) (k : String) : Bool := (f.child i k).isSome

/-- Whether the element `i` is `of` or inside it. -/
def within (f : SFile) (i of : Nat) : Bool := of ≤ i && i < f.elems[of]!.next

/-- Whether an element of the kind `k` is among those within `i`. -/
def holds (f : SFile) (i : Nat) (k : String) : Bool :=
  (List.range' i (f.elems[i]!.next - i)).any (f.kind · == k)

/-- The alignment that a declaration asks for with `#[repr(align(e))]`
(`layout.repr.align`). -/
def declaredAlign (f : SFile) (n : Nat) : Option Nat :=
  ((f.nodes n).filter (f.kind · == "Attr")).findSome? fun a =>
    (f.child a "ReprAlign").bind fun r => (f.nodes r)[0]?

/-- A permission record, `perm Name(indices) { fields }`: a struct in the
tree whose declaration begins with the word `perm`. It is always `Logical`. -/
def isPermRecord (f : SFile) (n : Nat) : Bool :=
  f.kind n == "StructItem" && f.has n "PermWord"

/-- The `const N: T` whose name is the token `decl`. -/
def constParam (f : SFile) (decl : Nat) : Option Nat :=
  (List.range decl).reverse.find? fun j => f.kind j == "ConstParam" && f.elems[j]!.next > decl

/-- The type a parenthesized type `(T)` stands for; any other type is
itself. -/
partial def unparenthesized (f : SFile) (n : Nat) : Nat :=
  if f.kind n != "TupleType" || f.has n "Comma" then n else
  match f.nodes n with
  | #[only] => if f.kind only == "Param" then n else f.unparenthesized only
  | _ => n

/-- Whether a parameter's bound can only be a type, never a trait:
`<S as Scope>::Key`, or a tuple type such as `()`. The parameter is a
logical value of that type (`types.param.logical`). -/
def isTypeBound (f : SFile) (bound : Nat) : Bool :=
  (f.nodes bound).any fun c =>
    f.kind c == "QualifiedType" ||
    (f.kind c == "TupleType" && f.kind (f.unparenthesized c) != "PathType")

/-- The text of an element. -/
def text (f : SFile) (i : Nat) : String :=
  let e := f.elems[i]!
  String.fromUTF8! (f.bytes.extract e.start e.stop)

/-- Name and source location of a fixed representation after selection. -/
def fixedRepr (f : SFile) (decl : Nat) : Option (String × Nat) :=
  ((f.nodes decl).filter (f.kind · == "Attr")).findSome? fun a => do
    let names := (f.children a).filter (f.kind · == "Ident")
    guard (names.size >= 2 && f.text names[0]! == "repr")
    let name := f.text names[1]!
    guard (name == "C" || name == "transparent")
    return (name, a)

/-- The type that an enum names for its tag, and whether `C` is before it, in
`#[repr(u8)]` and `#[repr(C, u8)]` (`layout.repr.tag`). -/
def declaredTag (f : SFile) (n : Nat) : Option (Bool × Nat) :=
  ((f.nodes n).filter (f.kind · == "Attr")).findSome? fun a =>
    match ((f.children a).filter (f.kind · == "Ident")).toList with
    | word :: rest => if f.text word != "repr" then none else match rest with
      | [_, ty] => some (true, ty)
      | [ty] => some (false, ty)
      | _ => none
    | [] => none

/-- The line, from 1, of an element's start. -/
def line (f : SFile) (i : Nat) : Nat := Id.run do
  let pos := f.elems[i]!.start
  let mut n := 0
  for s in f.lines do
    if s ≤ pos then n := n + 1 else break
  return n

/-- The directories of the file's path: the module it is in. -/
def dirs (f : SFile) : List String :=
  let parts := f.path.splitOn "/"
  parts.take (parts.length - 1)

/-- The name of the file. -/
def base (f : SFile) : String := (f.path.splitOn "/").getLast!

/-- The constants and statics that the blocks of a file declare
(`const.local`). -/
def localConstants (f : SFile) : Array Nat :=
  ((Array.range f.elems.size).filter (f.kind · == "Block")).flatMap fun b =>
    (f.nodes b).filter (["ConstItem", "StaticItem"].contains <| f.kind ·)

/-- The implementation of the file that the node `n` stands in. -/
def implAround? (f : SFile) (n : Nat) : Option Nat :=
  (f.nodes 0).find? fun i => f.kind i == "ImplItem" && i < n && n < f.elems[i]!.next

/-- The item a declaration's `#[attr(Lang { item: ".." })]` names. -/
def langAttr (f : SFile) (n : Nat) : Option String := Id.run do
  for a in f.nodes n do
    if f.kind a != "Attr" then continue
    let t := String.ofList ((f.text a).toList.filter (fun c => !c.isWhitespace))
    -- Explicit module trees place the brackets outside the Attr span.
    let t := if t.startsWith "#[" && t.endsWith "]" then
      ((t.drop 2).dropEnd 1).toString else t
    let pre := "attr(Lang{item:\""
    let post := "\"})"
    if t.startsWith pre && t.endsWith post then
      return some ((t.drop pre.length).dropEnd post.length).toString
  return none

/-- Whether an attribute of a declaration has this text in it. -/
def attrHas (f : SFile) (n : Nat) (part : String) : Bool :=
  (f.nodes n).any fun a => f.kind a == "Attr" && ((f.text a).splitOn part).length > 1

/-- Whether a declaration has an attribute that begins with this text, such
as `instruction(`. -/
def attrStarts (f : SFile) (n : Nat) (pre : String) : Bool :=
  (f.nodes n).any fun a => f.kind a == "Attr" &&
    let t := String.ofList ((f.text a).toList.filter (fun c => !c.isWhitespace))
    ((if t.startsWith "#[" then (t.drop 2).toString else t)).startsWith pre

/-- An import's parts (`mod.use`): its path's name tokens, its `as` name,
and its list's entries, each a name token and that entry's `as` name. A
file read without module declarations writes these as the item's own tokens;
one read with them (a standard crate's module) as a use tree. -/
structure UseParts where
  segs : Array Nat := #[]
  alias : Option Nat := none
  list : Option (Array (Nat × Option Nat)) := none

/-- The parts of the import `it` ([`UseParts`]). -/
def useParts (f : SFile) (it : Nat) : UseParts := Id.run do
  let tree := f.child it "UseTree"
  let top := tree.getD it
  let mut out : UseParts := {}
  let mut afterAs := false
  for t in f.children top do
    if f.kind t == "As" then afterAs := true
    else if f.kind t == "Ident" || (tree.isSome && f.kind t == "SelfLower") then
      if afterAs then out := { out with alias := some t } else out := { out with segs := out.segs.push t }
  if let some l := f.child top "ImportList" then
    let mut entries := #[]
    if tree.isSome then
      for e in f.nodes l do
        if f.kind e != "UseTree" then continue
        let ts := f.children e
        -- `self` is the prefix the list follows (`mod.use`)
        let names := ts.filter (fun t => f.kind t == "Ident" || f.kind t == "SelfLower")
        let as := ts.any (fun t => f.kind t == "As")
        match names[0]? with
        | some n => entries := entries.push (n, if as then names[1]? else none)
        | none => pure ()
    else
      let ts := f.children l
      let mut i := 0
      while i < ts.size do
        let t := ts[i]!
        i := i + 1
        if f.kind t != "Ident" then continue
        if i + 1 < ts.size && f.kind ts[i]! == "As" then
          entries := entries.push (t, some ts[i+1]!)
          i := i + 2
        else entries := entries.push (t, none)
    out := { out with list := some entries }
  return out

end SFile

/-- The relations on models that a derive writes, by their language items
(`gen.derive.model.relations`, `gen.derive.decidable-eq`). -/
def modelRelations : List String := 
  ["logic.partial_equiv", "logic.equiv", "logic.exact_equiv", "logic.decidable_eq"]

/-- The byte offsets at which lines start. -/
def lineStarts (b : ByteArray) : Array Nat := Id.run do
  let mut out := #[0]
  for i in [0:b.size] do
    if b[i]! == 10 then out := out.push (i + 1)
  return out

def fileOfJson (kinds : Array String) (tokens : Array Bool) (j : Json) : Except String SFile := do
  let path ← j.getObjValAs? String "path"
  let text ← j.getObjValAs? String "text"
  let raw ← (← j.getObjVal? "elems").getArr?
  let mut elems : Array Elem := Array.mkEmpty (raw.size / 4)
  let mut i := 0
  while i + 3 < raw.size do
    let k ← raw[i]!.getNat?
    let s ← raw[i+1]!.getNat?
    let e ← raw[i+2]!.getNat?
    let n ← raw[i+3]!.getNat?
    elems := elems.push { kind := kinds[k]!, token := tokens[k]!, start := s, stop := e, next := n }
    i := i + 4
  let bytes := text.toUTF8
  let block := (j.getObjValAs? String "block").toOption
  let generatedFrom := (j.getObjValAs? Nat "generatedFrom").toOption
  let deriveItems := (j.getObjValAs? (Array ((Nat × Nat) × Nat)) "deriveItems").toOption.getD #[]
  let methodScopes := (j.getObjValAs? (Array ((Nat × Nat) × String)) "methodScopes").toOption.getD #[]
  return { path, bytes, elems, block, generatedFrom, deriveItems, methodScopes, lines := lineStarts bytes }

def packageOfJson (kinds : Array String) (tokens : Array Bool) (j : Json) : Except String SPackage := do
  let name ← j.getObjValAs? String "name"
  let standard ← j.getObjValAs? Bool "standard"
  let files ← (← j.getObjVal? "files").getArr?
  let files ← files.mapM (fileOfJson kinds tokens)
  return { name, standard, files }

/-- Whether a type parameter is the hidden one that stands for the type of a
closure parameter. No list of arguments writes it. -/
def isClosureGeneric (name : String) : Bool := name.startsWith "$Closure"

/-- Imported C declarations belong to the surrounding module. The header
itself introduces neither a module nor a source function body. -/
partial def fileDecls (f : SFile) (root : Nat) : Array Nat := Id.run do
  let nodes := f.nodes root
  if !nodes.any (fun n => f.kind n == "ForeignBlock") then return nodes
  let mut out := #[]
  for n in nodes do
    if f.kind n == "ForeignBlock" then
      if let some l := f.child n "ItemList" then out := out ++ fileDecls f l
    else out := out.push n
  return out

end Reference
