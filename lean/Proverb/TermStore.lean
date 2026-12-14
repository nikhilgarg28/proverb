import Std.Data.HashMap
import Proverb.ProofKernel

/-!
The stored form of kernel terms: a hash-consed store of nodes, and the
bytes it is written as and read back from. This is the model of the Rust
crate `proverb-store` (`terms.rs`) and of `proof_kernel::stored` in
`proverb-core`; `cargo xtask diff-store` compares the two.

A term is a number, the id of its node. A node is a tag and three
operands. A node's children are ids made before it, so every id names one
finite term, and a store holds every distinct subterm once. Names and
numerals are interned strings, universe level lists interned lists.

What a store holds depends on the order terms are put in, so the order is
fixed: a term's parts before the term, left to right as the fields of
`Term` are written, and a constant's name before its levels.

The stored form (all numbers little-endian `u32`): a header of eight words
(names, name bytes, lists, list items, nodes, and the base-2 logarithms of
the node, name and list indexes' sizes), then, each at a multiple of 16
and zero-padded: the end of each name in the name bytes; the name bytes;
the end of each list in the list items; the list items; the nodes, four
words each; and three open-addressing indexes, `0xFFFFFFFF` for an empty
slot, from the 64-bit FNV-1a hash of a node's 16 bytes, a name's bytes and
a list's items' bytes, probing linearly. An index has the least power of
two of slots above twice what it indexes, and its entries are where
inserting everything in id order puts them.

Reading accepts exactly the bytes that writing some store gives, and gives
that store back.
-/
namespace Proverb.ProofKernel.Store
open Proverb.ProofKernel (Term)

def tagSort : UInt32 := 1
def tagBound : UInt32 := 2
def tagConstant : UInt32 := 3
def tagApp : UInt32 := 4
def tagLam : UInt32 := 5
def tagPi : UInt32 := 6
def tagLetE : UInt32 := 7
def tagNat : UInt32 := 8
-- Core terms
def tagVar : UInt32 := 32
def tagField : UInt32 := 33
def tagSetField : UInt32 := 34
def tagRecord : UInt32 := 35
def tagVariant : UInt32 := 36
def tagIsBool : UInt32 := 37
def tagShapeTy : UInt32 := 38
def tagCases : UInt32 := 39
def tagModel : UInt32 := 40
def tagUnrepresented : UInt32 := 41
def tagHole : UInt32 := 42
def tagNow : UInt32 := 43
-- shapes, and a shape's named part
def tagShapeScalar : UInt32 := 48
def tagShapeRecord : UInt32 := 49
def tagShapeEnum : UInt32 := 50
def tagShapePart : UInt32 := 51
def tagShapeProof : UInt32 := 52
def tagShapeFamily : UInt32 := 53

/-- What a node is: a term, a shape, or a shape's named part. -/
inductive NodeSort where
  | term | shape | part
  deriving BEq

def sortOf (tag : UInt32) : Option NodeSort :=
  if (1 ≤ tag && tag ≤ 8) || (32 ≤ tag && tag ≤ 43) then some .term
  else if (48 ≤ tag && tag ≤ 50) || tag == tagShapeProof || tag == tagShapeFamily then some .shape
  else if tag == 51 then some .part
  else none

/-- What an operand of a node is: `id s` a node made before it of sort
`s`, `ids s` a list of such nodes, `list` a list of numbers. -/
inductive Op where
  | unused | num | bool | id (s : NodeSort) | sym | list | ids (s : NodeSort)
  deriving BEq

def ops (tag : UInt32) : Option (List Op) :=
  let T := Op.id .term
  let S := Op.id .shape
  if tag == tagSort || tag == tagBound then some [.num, .unused, .unused]
  else if tag == tagConstant then some [.sym, .list, .unused]
  else if tag == tagApp || tag == tagLam || tag == tagPi then some [T, T, .unused]
  else if tag == tagLetE then some [T, T, T]
  else if tag == tagNat then some [.sym, .unused, .unused]
  else if tag == tagVar || tag == tagUnrepresented then some [.sym, .unused, .unused]
  else if tag == tagField then some [T, .sym, .unused]
  else if tag == tagSetField then some [T, .sym, T]
  else if tag == tagRecord then some [S, .ids .term, .unused]
  else if tag == tagVariant then some [S, .sym, .ids .term]
  else if tag == tagIsBool then some [T, .bool, .unused]
  else if tag == tagShapeTy then some [S, .unused, .unused]
  else if tag == tagShapeScalar || tag == tagShapeProof || tag == tagShapeFamily then some [T, .unused, .unused]
  else if tag == tagCases then some [S, T, .ids .term]
  else if tag == tagModel then some [T, T, .unused]
  else if tag == tagHole then some [.num, .unused, .unused]
  else if tag == tagNow then some [.num, .sym, .unused]
  else if tag == tagShapeRecord || tag == tagShapeEnum then some [.sym, .ids .part, .unused]
  else if tag == tagShapePart then some [.sym, S, .unused]
  else none

structure Node where
  tag : UInt32
  a : UInt32 := 0
  b : UInt32 := 0
  c : UInt32 := 0
  deriving BEq, Hashable, Repr, Inhabited

structure Store where
  names : Array String := #[]
  lists : Array (Array UInt32) := #[]
  nodes : Array Node := #[]
  nameIx : Std.HashMap String UInt32 := {}
  listIx : Std.HashMap (Array UInt32) UInt32 := {}
  nodeIx : Std.HashMap Node UInt32 := {}

def limit : Nat := 4294967296

/-- A numeral as stored: decimal digits, as written. -/
def numeral (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit

abbrev M := StateT Store (Except String)

def small (n : Nat) : M UInt32 :=
  if n < limit then pure n.toUInt32 else throw "a number past 32 bits"

def sym (s : String) : M UInt32 := do
  let st ← get
  match st.nameIx.get? s with
  | some i => pure i
  | none =>
    let i ← small st.names.size
    set { st with names := st.names.push s, nameIx := st.nameIx.insert s i }
    pure i

def list (l : Array UInt32) : M UInt32 := do
  let st ← get
  match st.listIx.get? l with
  | some i => pure i
  | none =>
    let i ← small st.lists.size
    set { st with lists := st.lists.push l, listIx := st.listIx.insert l i }
    pure i

def mk (n : Node) : M UInt32 := do
  let st ← get
  match st.nodeIx.get? n with
  | some i => pure i
  | none =>
    let i ← small st.nodes.size
    set { st with nodes := st.nodes.push n, nodeIx := st.nodeIx.insert n i }
    pure i

/-- The id of a term, putting in what the store lacks. A numeral that is
not decimal digits is refused, as the kernel refuses it. -/
def intern : Term → M UInt32
  | .sort l => do mk { tag := tagSort, a := ← small l }
  | .bound i => do mk { tag := tagBound, a := ← small i }
  | .constant name levels => do
    let n ← sym name
    let ls ← levels.toArray.mapM small
    let l ← list ls
    mk { tag := tagConstant, a := n, b := l }
  | .app f x => do
    let f ← intern f; let x ← intern x
    mk { tag := tagApp, a := f, b := x }
  | .lam d b => do
    let d ← intern d; let b ← intern b
    mk { tag := tagLam, a := d, b := b }
  | .pi d b => do
    let d ← intern d; let b ← intern b
    mk { tag := tagPi, a := d, b := b }
  | .letE t v b => do
    let t ← intern t; let v ← intern v; let b ← intern b
    mk { tag := tagLetE, a := t, b := v, c := b }
  | .nat v =>
    if numeral v then do mk { tag := tagNat, a := ← sym v }
    else throw "invalid natural literal"

/-- The term an id names, as a tree. The fuel is the id plus one: every
child is a smaller id. -/
def unfoldF (s : Store) : Nat → Nat → Option Term
  | 0, _ => none
  | fuel + 1, i => do
    let n ← s.nodes[i]?
    let sub (j : UInt32) : Option Term :=
      if j.toNat < i then unfoldF s fuel j.toNat else none
    if n.tag == tagSort then pure (.sort n.a.toNat)
    else if n.tag == tagBound then pure (.bound n.a.toNat)
    else if n.tag == tagConstant then do
      let name ← s.names[n.a.toNat]?
      let levels ← s.lists[n.b.toNat]?
      pure (.constant name (levels.toList.map UInt32.toNat))
    else if n.tag == tagApp then pure (.app (← sub n.a) (← sub n.b))
    else if n.tag == tagLam then pure (.lam (← sub n.a) (← sub n.b))
    else if n.tag == tagPi then pure (.pi (← sub n.a) (← sub n.b))
    else if n.tag == tagLetE then pure (.letE (← sub n.a) (← sub n.b) (← sub n.c))
    else if n.tag == tagNat then pure (.nat (← s.names[n.a.toNat]?))
    else none

def unfold (s : Store) (i : Nat) : Option Term := unfoldF s (i + 1) i

/-! ## Bytes -/

def empty : UInt32 := 0xFFFFFFFF
def header : Nat := 32

def putU32 (out : ByteArray) (w : UInt32) : ByteArray :=
  out.push (w &&& 0xFF).toUInt8 |>.push ((w >>> 8) &&& 0xFF).toUInt8
    |>.push ((w >>> 16) &&& 0xFF).toUInt8 |>.push ((w >>> 24) &&& 0xFF).toUInt8

def pad16 (out : ByteArray) : ByteArray := Id.run do
  let mut out := out
  while out.size % 16 != 0 do
    out := out.push 0
  out

def u32At (b : ByteArray) (at_ : Nat) : Option UInt32 :=
  if at_ + 4 ≤ b.size then
    some (b[at_]!.toUInt32 ||| (b[at_ + 1]!.toUInt32 <<< 8)
      ||| (b[at_ + 2]!.toUInt32 <<< 16) ||| (b[at_ + 3]!.toUInt32 <<< 24))
  else none

def fnv (bytes : ByteArray) : UInt64 :=
  bytes.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def nodeBytes (n : Node) : ByteArray :=
  [n.tag, n.a, n.b, n.c].foldl putU32 .empty

def listBytes (l : Array UInt32) : ByteArray :=
  l.foldl putU32 .empty

/-- The base-2 logarithm of an index's size for `n` entries: the least
power of two above `2n`. -/
def indexBits (n : Nat) : Nat := Id.run do
  let mut bits : Nat := 0
  while 2 ^ bits ≤ 2 * n do
    bits := bits + 1
  bits

/-- An index: each entry inserted in order at the first empty slot from
its hash. -/
def table (bits : Nat) (hashes : Array UInt64) : Array UInt32 := Id.run do
  let size := 2 ^ bits
  let mut t := Array.replicate size empty
  for i in [0:hashes.size] do
    let mut slot := hashes[i]!.toNat % size
    while t[slot]! != empty do
      slot := (slot + 1) % size
    t := t.set! slot i.toUInt32
  t

def write (s : Store) : ByteArray := Id.run do
  let nameBytes := s.names.map String.toUTF8
  let bits := [indexBits s.nodes.size, indexBits s.names.size, indexBits s.lists.size]
  let counts := [s.names.size, nameBytes.foldl (· + ·.size) 0, s.lists.size,
    s.lists.foldl (· + ·.size) 0, s.nodes.size]
  let mut out := (counts ++ bits).foldl (fun o w => putU32 o w.toUInt32) .empty
  let mut end_ : Nat := 0
  for n in nameBytes do
    end_ := end_ + n.size
    out := putU32 out end_.toUInt32
  out := pad16 out
  for n in nameBytes do
    out := out ++ n
  out := pad16 out
  end_ := 0
  for l in s.lists do
    end_ := end_ + l.size
    out := putU32 out end_.toUInt32
  out := pad16 out
  for l in s.lists do
    out := out ++ listBytes l
  out := pad16 out
  for n in s.nodes do
    out := out ++ nodeBytes n
  out := pad16 out
  let hashes := [s.nodes.map (fnv ∘ nodeBytes), nameBytes.map fnv,
    s.lists.map (fnv ∘ listBytes)]
  for (b, hs) in bits.zip hashes do
    out := (table b hs).foldl putU32 out
    out := pad16 out
  out

/-- Where each part of a stored store lies: the start of the name ends,
name bytes, list ends, list items, nodes and three indexes, and the end. -/
def layout (counts : Array Nat) (bits : Array Nat) : Array Nat := Id.run do
  let up (x : Nat) := (x + 15) / 16 * 16
  let lens := #[4 * counts[0]!, counts[1]!, 4 * counts[2]!, 4 * counts[3]!,
    16 * counts[4]!] ++ bits.map (4 * 2 ^ ·)
  let mut at_ : Nat := header
  let mut starts := #[]
  for len in lens do
    starts := starts.push at_
    at_ := up (at_ + len)
  starts.push at_

/-- The store a stored form holds, or why it is refused: what Rust's
`Frozen::open` accepts. -/
def read (b : ByteArray) : Except String Store := do
  let w (i : Nat) : Except String Nat :=
    match u32At b (4 * i) with
    | some x => pure x.toNat
    | none => throw "the store's header is cut short"
  let counts ← [0, 1, 2, 3, 4].toArray.mapM w
  let bits ← [5, 6, 7].toArray.mapM w
  if bits.any (· > 31) then throw "the store's sizes are out of range"
  let p := layout counts bits
  let lens := #[4 * counts[0]!, counts[1]!, 4 * counts[2]!, 4 * counts[3]!,
    16 * counts[4]!] ++ bits.map (4 * 2 ^ ·)
  if p[8]! != b.size then throw "the store's length is not what its header says"
  let indexed := #[counts[4]!, counts[0]!, counts[2]!]
  for i in [0:3] do
    if bits[i]! != indexBits indexed[i]! then throw "an index of the store is not of its size"
  -- padding
  let ends := #[header] ++ (List.range 8).toArray.map (fun i => p[i]! + lens[i]!)
  let nexts := p
  for i in [0:9] do
    for k in [ends[i]!:nexts[i]!] do
      if b[k]! != 0 then throw "the store's padding is not zero"
  let word (at_ : Nat) : UInt32 := (u32At b at_).getD 0
  -- names
  let mut names := #[]
  let mut prev := 0
  for i in [0:counts[0]!] do
    let e := (word (p[0]! + 4 * i)).toNat
    if e < prev || e > counts[1]! then throw "a name lies outside the name bytes"
    match String.fromUTF8? (b.extract (p[1]! + prev) (p[1]! + e)) with
    | some s => names := names.push s
    | none => throw "a name is not UTF-8"
    prev := e
  if prev != counts[1]! then throw "the name bytes hold more than the names"
  -- lists
  let mut lists := #[]
  prev := 0
  for i in [0:counts[2]!] do
    let e := (word (p[2]! + 4 * i)).toNat
    if e < prev || e > counts[3]! then throw "a list lies outside the list items"
    lists := lists.push ((List.range (e - prev)).toArray.map (fun k => word (p[3]! + 4 * (prev + k))))
    prev := e
  if prev != counts[3]! then throw "the list items hold more than the lists"
  -- nodes
  let mut nodes := #[]
  for i in [0:counts[4]!] do
    let at_ := p[4]! + 16 * i
    let n : Node := { tag := word at_, a := word (at_ + 4), b := word (at_ + 8), c := word (at_ + 12) }
    let some kinds := ops n.tag | throw "a node has an unknown tag"
    let below (s : NodeSort) (c : UInt32) : Bool :=
      c.toNat < i && match nodes[c.toNat]? with
        | some m => sortOf m.tag == some s
        | none => false
    for (k, o) in kinds.zip [n.a, n.b, n.c] do
      let ok := match k with
        | .unused => o == 0
        | .num => true
        | .bool => o ≤ 1
        | .id s => below s o
        | .sym => o.toNat < names.size
        | .list => o.toNat < lists.size
        | .ids s => match lists[o.toNat]? with
          | some l => l.all (below s)
          | none => false
      if !ok then throw "a node's operand is out of range"
    if n.tag == tagNat && !numeral names[n.a.toNat]! then throw "a numeral is not decimal digits"
    if n.tag == tagCases && (lists[n.c.toNat]!).isEmpty then throw "a case analysis has no type"
    nodes := nodes.push n
  -- indexes
  let hashes := #[nodes.map (fnv ∘ nodeBytes), names.map (fnv ∘ String.toUTF8),
    lists.map (fnv ∘ listBytes)]
  let same (which : Nat) (x y : Nat) : Bool :=
    match which with
    | 0 => nodes[x]! == nodes[y]!
    | 1 => names[x]! == names[y]!
    | _ => lists[x]! == lists[y]!
  for which in [0:3] do
    let size := 2 ^ bits[which]!
    let n := indexed[which]!
    let at_ := p[5 + which]!
    let slots := (List.range size).toArray.map (fun s => word (at_ + 4 * s))
    if slots.any (fun e => e != empty && e.toNat ≥ n) then throw "an index names nothing in the store"
    if (slots.filter (· != empty)).size != n then throw "an index does not name everything once"
    for i in [0:n] do
      let mut slot := hashes[which]![i]!.toNat % size
      let mut found := false
      let mut steps := 0
      -- at most `size` steps: the table has an empty slot
      while !found && steps < size do
        let e := slots[slot]!
        if e.toNat == i then found := true
        else if e == empty || e.toNat > i || same which e.toNat i then
          throw "the store holds something twice or out of its place"
        else
          slot := (slot + 1) % size
          steps := steps + 1
      if !found then throw "the store holds something twice or out of its place"
  let ix {α} [BEq α] [Hashable α] (xs : Array α) : Std.HashMap α UInt32 :=
    xs.foldl (init := ({} : Std.HashMap α UInt32)) fun m x => m.insert x m.size.toUInt32
  pure { names, lists, nodes, nameIx := ix names, listIx := ix lists, nodeIx := ix nodes }

end Proverb.ProofKernel.Store
