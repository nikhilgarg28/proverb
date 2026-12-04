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

end SFile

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
  return { path, bytes, elems, lines := lineStarts bytes }

def packageOfJson (kinds : Array String) (tokens : Array Bool) (j : Json) : Except String SPackage := do
  let name ← j.getObjValAs? String "name"
  let standard ← j.getObjValAs? Bool "standard"
  let files ← (← j.getObjVal? "files").getArr?
  let files ← files.mapM (fileOfJson kinds tokens)
  return { name, standard, files }

/-- The expression of `ꞏtypeof(e)`, the type of an expression a macro
places: one path segment of that name with one value argument. -/
def typeofOperand (f : SFile) (n : Nat) : Option Nat :=
  if f.kind n != "PathType" then none else
  match (f.children n).filter (fun c => f.kind c == "PathSeg") with
  | #[seg] =>
    match f.child seg "Ident", f.child n "ValueArgs" with
    | some id, some args =>
      if f.text id != "\uA78Ftypeof" then none else
      match f.nodes args with
      | #[e] => some e
      | _ => none
    | _, _ => none
  | _ => none

end Reference
