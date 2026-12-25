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
  block : Option String := none
  bytes : ByteArray
  elems : Array Elem
  /-- the byte offset at which each line starts -/
  lines : Array Nat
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

/-- A permission record, `perm Name(indices) { fields }`: a struct in the
tree whose declaration begins with the word `perm`. It is always `Logical`. -/
def isPermRecord (f : SFile) (n : Nat) : Bool :=
  f.kind n == "StructItem" && f.has n "PermWord"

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

end SFile

/-- The relations on models that a derive writes, by their language items
(`gen.derive.model.relations`, `gen.derive.decidable-eq`). -/
def modelRelations : List String := 
  ["logic.partial_equiv", "logic.equiv", "logic.exact_equiv", "logic.decidable_eq"]

/-- The traits of the standard library that a type implements for its own
model, by their language items. -/
def ownModelTraits : List String := modelRelations ++ ["logic.total_order"]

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
  return { path, bytes, elems, block, lines := lineStarts bytes }

def packageOfJson (kinds : Array String) (tokens : Array Bool) (j : Json) : Except String SPackage := do
  let name ← j.getObjValAs? String "name"
  let standard ← j.getObjValAs? Bool "standard"
  let files ← (← j.getObjVal? "files").getArr?
  let files ← files.mapM (fileOfJson kinds tokens)
  return { name, standard, files }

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
