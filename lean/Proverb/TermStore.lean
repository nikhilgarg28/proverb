import Std.Data.HashMap
import Proverb.ProofKernel

/-!
The stored form of kernel terms: a hash-consed store of nodes, and the
bytes it is written as and read back from. This is the model of the Rust
crate `proverb-store` (`terms.rs`) and of `proof_kernel::stored` in
`proverb-core`; `cargo xtask diff-store` compares the two.

A term is a number, its id. The low four bits of an id say what kind of
term it is. A term of a kind below 8 is a leaf: the other 28 bits are all of
it. Any other term is a node, and the other bits are its place, which counts
the pairs of words of the nodes made before it. A node's children have ids
made before it, so every id names one finite term, and a store holds every
distinct node once. Names, and the digits of large numerals, are interned
strings, universe level lists interned lists.

A term has one form:
* a call holds its function, which is not a call, and all its arguments;
* a constant is a leaf if its symbol is below 2^20 and its list below 2^8;
* a numeral below 2^27 without leading zeros is written as its number.

What a store holds depends on the order terms are put in, so the order is
fixed: a term's parts before the term, left to right as the fields of
`Term` are written, a constant's name before its levels, and a call's
function before its arguments.

The stored form (all numbers little-endian `UInt32`): a header of five words
(names, name bytes, lists, list items, node words), then the end of each name
in the name bytes; the name bytes; the end of each list in the list items;
the list items; and the words of the nodes. Each starts at a multiple of 16,
after zeros. A node's first word is its tag; then, for a call of 255
arguments or more, how many; then its operands; then a zero if that is an
odd number of words.

Reading accepts exactly the bytes that writing some store gives, and gives
that store back.
-/
namespace Proverb.ProofKernel.Store
open Proverb.ProofKernel (Term)

-- Leaves. The tag of a node or a leaf is its kind, and for a kind with more
-- than one form the form above it.
def tagSort : UInt32 := 0
def tagBound : UInt32 := 1
def tagConstant : UInt32 := 2
def tagNat : UInt32 := 3
def tagVar : UInt32 := 4
def tagHole : UInt32 := 5
-- nodes of the kernel
def tagFarConstant : UInt32 := 8
def tagApp : UInt32 := 9
def tagLam : UInt32 := 10
def tagPi : UInt32 := 11
def tagLetE : UInt32 := 12
-- 13 is a variable in a scope of the kernel, which no file holds
-- the forms of Core terms
def tagField : UInt32 := 14
def tagSetField : UInt32 := 14 + 1 * 16
def tagRecord : UInt32 := 14 + 2 * 16
def tagVariant : UInt32 := 14 + 3 * 16
def tagIsBool : UInt32 := 14 + 4 * 16
def tagShapeTy : UInt32 := 14 + 5 * 16
def tagCases : UInt32 := 14 + 6 * 16
def tagModel : UInt32 := 14 + 7 * 16
def tagUnrepresented : UInt32 := 14 + 8 * 16
def tagNow : UInt32 := 14 + 9 * 16
-- the forms of shapes, and a shape's named part
def tagShapeScalar : UInt32 := 15
def tagShapeRecord : UInt32 := 15 + 1 * 16
def tagShapeNamed : UInt32 := 15 + 2 * 16
def tagShapePart : UInt32 := 15 + 3 * 16
def tagShapeProof : UInt32 := 15 + 4 * 16

/-- The kind that a tag or an id has. -/
def kindOf (x : UInt32) : UInt32 := x % 16
/-- What an id has beside its kind. -/
def payload (id : UInt32) : UInt32 := id / 16
def idOf (tag payload : UInt32) : UInt32 := payload * 16 + kindOf tag
def isLeaf (id : UInt32) : Bool := kindOf id < 8

/-- What an id names: a term, a shape, or a shape's named part. -/
inductive NodeSort where
  | term | shape | part
  deriving BEq

def sortOf (tag : UInt32) : NodeSort :=
  if tag == tagShapePart then .part
  else if kindOf tag == 15 then .shape
  else .term

/-- What an operand of a node is: `id s` something of sort `s` made before
the node, `ids s` a list of such, `list` a list of numbers. -/
inductive Op where
  | num | bool | id (s : NodeSort) | sym | list | ids (s : NodeSort)
  deriving BEq

/-- What the operands of a node with this tag are. A call has a function and
then its arguments, all terms. -/
def ops (tag : UInt32) (operands : Nat) : Option (List Op) :=
  let T := Op.id .term
  let S := Op.id .shape
  if kindOf tag == tagApp then some (List.replicate operands T)
  else if tag == tagFarConstant then some [.sym, .list]
  else if tag == tagLam || tag == tagPi then some [T, T]
  else if tag == tagLetE then some [T, T, T]
  else if tag == tagField then some [T, .sym]
  else if tag == tagSetField then some [T, .sym, T]
  else if tag == tagRecord then some [S, .ids .term]
  else if tag == tagVariant then some [S, .sym, .ids .term]
  else if tag == tagIsBool then some [T, .bool]
  else if tag == tagShapeTy then some [S]
  else if tag == tagCases then some [S, T, .ids .term]
  else if tag == tagModel then some [T, T]
  else if tag == tagUnrepresented then some [.sym]
  else if tag == tagNow then some [.num, .sym]
  else if tag == tagShapeScalar || tag == tagShapeProof then some [T]
  else if tag == tagShapeRecord then some [.sym, .ids .part]
  else if tag == tagShapeNamed then some [.sym, .ids .term]
  else if tag == tagShapePart then some [.sym, S]
  else none

structure Node where
  tag : UInt32
  operands : Array UInt32
  deriving BEq, Hashable, Repr, Inhabited

/-- The most arguments whose number is in a call's tag. -/
def fewArgs : Nat := 254

/-- The node of a call. -/
def callNode (function : UInt32) (args : Array UInt32) : Node :=
  let form := if args.size ≤ fewArgs then args.size else 255
  { tag := tagApp + form.toUInt32 * 16, operands := #[function] ++ args }

/-- The words of a node: two or more, and an even number. -/
def Node.words (n : Node) : Array UInt32 :=
  let many := kindOf n.tag == tagApp && n.operands.size - 1 > fewArgs
  let count := if many then #[(n.operands.size - 1).toUInt32] else #[]
  let words := #[n.tag] ++ count ++ n.operands
  if words.size % 2 == 0 then words else words.push 0

structure Store where
  names : Array String := #[]
  lists : Array (Array UInt32) := #[]
  nodes : Array Node := #[]
  /-- How many pairs of words the nodes take. -/
  places : Nat := 0
  nameIx : Std.HashMap String UInt32 := {}
  listIx : Std.HashMap (Array UInt32) UInt32 := {}
  /-- The nodes by id, and their ids. -/
  byId : Std.HashMap UInt32 Node := {}
  nodeIx : Std.HashMap Node UInt32 := {}

/-- What an id has beside its kind is below this. -/
def payloads : Nat := 2 ^ 28
/-- The numerals that are written as their number are below this, and so are
the symbols of the others. -/
def smallNumerals : Nat := 2 ^ 27
def nearSyms : Nat := 2 ^ 20
def nearLists : Nat := 2 ^ 8

/-- A numeral as stored: decimal digits, as written. -/
def numeral (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit

/-- The number that the digits write, if it is small and they have no leading
zeros. -/
def smallNumeral (digits : String) : Option Nat :=
  if digits != "0" && digits.startsWith "0" then none
  else digits.toNat?.filter (· < smallNumerals)

abbrev M := StateT Store (Except String)

/-- A number of a leaf. -/
def small (n : Nat) : M UInt32 :=
  if n < payloads then pure n.toUInt32 else throw "a number that no id has room for"

/-- A number of a list or a node. -/
def word (n : Nat) : M UInt32 :=
  if n < 2 ^ 32 then pure n.toUInt32 else throw "a number past 32 bits"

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
    let i ← word st.lists.size
    set { st with lists := st.lists.push l, listIx := st.listIx.insert l i }
    pure i

/-- The store with one more node. -/
def Store.push (s : Store) (n : Node) (id : UInt32) : Store :=
  { s with
    nodes := s.nodes.push n
    places := s.places + n.words.size / 2
    byId := s.byId.insert id n
    nodeIx := s.nodeIx.insert n id }

def node (n : Node) : M UInt32 := do
  let st ← get
  match st.nodeIx.get? n with
  | some id => pure id
  | none =>
    let id := idOf n.tag (← small st.places)
    set (st.push n id)
    pure id

def mk (tag : UInt32) (operands : Array UInt32) : M UInt32 :=
  node { tag, operands }

/-- A leaf that is a number. -/
def leaf (tag : UInt32) (n : Nat) : M UInt32 := do
  pure (idOf tag (← small n))

def constantIn (name levels : UInt32) : Bool :=
  name.toNat < nearSyms && levels.toNat < nearLists

/-- The high payload bit distinguishes a list of (parameter, offset)
pairs preceded by a constant lower bound from an immediate number. -/
def symbolic : Nat := 2 ^ 27

/-- Bound expansion into nested maxima and successors, including on
damaged input. This is the depth limit in the Rust reader. -/
private def maxLevelDepth : Nat := 1024

def readLevel (s : Store) (u : Nat) : Option Univ := do
  if u < symbolic then return .num u
  guard (u < 2 * symbolic)
  let w ← s.lists[u - symbolic]?
  guard (w.size ≥ 3 && w.size % 2 == 1)
  let least := w[0]!.toNat
  guard (least < symbolic)
  let mut result : Option Univ := if least == 0 then none else some (.num least)
  let mut next := 0
  for i in [1:w.size:2] do
    let p := w[i]!.toNat
    let k := w[i+1]!.toNat
    guard (next ≤ p && p < 4294967295 && k + w.size / 2 ≤ maxLevelDepth && (least == 0 || least > k+1))
    next := p+1
    let x := Nat.repeat Univ.succ k (.param p)
    result := some (result.elim x (fun a => .max a x))
  result

private def parts (u : Nat) : M (Nat × List (Nat × Nat)) := do
  if u < symbolic then return (u, [])
  let w := (← get).lists[u - symbolic]!
  let mut xs := []
  for i in [1:w.size:2] do
    xs := (w[i]!.toNat, w[i+1]!.toNat) :: xs
  return (w[0]!.toNat, xs)

private def normal (least : Nat) (xs : List (Nat × Nat)) : M Nat := do
  if least ≥ symbolic then throw "universe level overflow"
  if xs.isEmpty then return least
  let mut w := #[(0 : UInt32)]
  let mut lower := least
  for (p,k) in xs.mergeSort (fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))) do
    if p ≥ 4294967295 || k ≥ symbolic then throw "universe level overflow"
    if k+1 ≥ lower then lower := 0
    if w.size > 1 && w[w.size-2]! == p.toUInt32 then
      w := w.set! (w.size-1) k.toUInt32
    else w := (w.push p.toUInt32).push k.toUInt32
  for i in [2:w.size:2] do
    if w[i]!.toNat + w.size / 2 > maxLevelDepth then throw "universe level overflow"
  let l ← list (w.set! 0 lower.toUInt32)
  if l.toNat ≥ symbolic then throw "too many level lists"
  return symbolic + l.toNat

def levelWord : Univ → M Nat
  | .num n => normal n []
  | .param p => normal 0 [(p,0)]
  | .succ u => do
    let (n,xs) ← parts (← levelWord u)
    normal (n+1) (xs.map fun (p,k) => (p,k+1))
  | .max a b => do
    let (n,xs) ← parts (← levelWord a)
    let (m,ys) ← parts (← levelWord b)
    normal (max n m) (xs ++ ys)

def constant (name : String) (levels : List Univ) : M UInt32 := do
  let n ← sym name
  let l ← list (← levels.toArray.mapM (fun u => do word (← levelWord u)))
  if constantIn n l then leaf tagConstant (n.toNat * nearLists + l.toNat)
  else mk tagFarConstant #[n, l]

def nat (digits : String) : M UInt32 := do
  if !numeral digits then throw "invalid natural literal"
  match smallNumeral digits with
  | some n => leaf tagNat (2 * n)
  | none => leaf tagNat (2 * (← sym digits).toNat + 1)

/-- The call of a function, which is not a call, or without arguments the
function. -/
def call : UInt32 × Array UInt32 → M UInt32
  | (function, args) =>
    if args.isEmpty then pure function else node (callNode function args)

/-- The ids of the function that a term calls and of its arguments, or of the
term itself and of none, putting in what the store lacks. A numeral that is
not decimal digits is refused, as the kernel refuses it. -/
def spine : Term → M (UInt32 × Array UInt32)
  | .app f x => do
    let (function, args) ← spine f
    pure (function, args.push (← call (← spine x)))
  | .sort l => do pure (← leaf tagSort (← levelWord l), #[])
  | .bound i => do pure (← leaf tagBound i, #[])
  | .constant name levels => do pure (← constant name levels, #[])
  | .lam d b => do
    let d ← call (← spine d); let b ← call (← spine b)
    pure (← mk tagLam #[d, b], #[])
  | .pi d b => do
    let d ← call (← spine d); let b ← call (← spine b)
    pure (← mk tagPi #[d, b], #[])
  | .letE t v b => do
    let t ← call (← spine t); let v ← call (← spine v); let b ← call (← spine b)
    pure (← mk tagLetE #[t, v, b], #[])
  | .nat v => do pure (← nat v, #[])

/-- The id of a term, putting in what the store lacks. -/
def intern (t : Term) : M UInt32 := do call (← spine t)

/-- The constant that a leaf or a node is. -/
def constantOf (s : Store) (name levels : UInt32) : Option (String × List Univ) := do
  let ls ← s.lists[levels.toNat]?
  guard (ls.all fun u => u.toNat < symbolic + levels.toNat)
  pure (← s.names[name.toNat]?, ← ls.toList.mapM (fun u => readLevel s u.toNat))

def nearConstant (s : Store) (id : UInt32) : Option (String × List Univ) :=
  constantOf s (payload id / nearLists.toUInt32) (payload id % nearLists.toUInt32)

def digitsOf (s : Store) (id : UInt32) : Option String :=
  let n := payload id
  if n % 2 == 0 then some (toString (n / 2)) else s.names[(n / 2).toNat]?

/-- The term an id names, as a tree. A child of a node has a lower place, or
is a leaf. -/
def unfoldF (s : Store) : Nat → UInt32 → Option Term
  | 0, _ => none
  | fuel + 1, id =>
    if isLeaf id then
      let kind := kindOf id
      if kind == tagSort then (readLevel s (payload id).toNat).map Term.sort
      else if kind == tagBound then some (.bound (payload id).toNat)
      else if kind == tagConstant then (nearConstant s id).map fun (n, ls) => .constant n ls
      else if kind == tagNat then (digitsOf s id).map .nat
      else none
    else do
      let n ← s.byId.get? id
      if n.tag == tagFarConstant then
        let #[name, levels] := n.operands | none
        (constantOf s name levels).map fun (n, ls) => .constant n ls
      else if kindOf n.tag == tagApp then
        let parts ← n.operands.toList.mapM (unfoldF s fuel)
        let f :: args := parts | none
        pure (args.foldl .app f)
      else if kindOf n.tag > tagLetE then none
      else
        match n.tag == tagLam, n.tag == tagPi, ← n.operands.toList.mapM (unfoldF s fuel) with
        | true, _, [d, b] => pure (.lam d b)
        | _, true, [d, b] => pure (.pi d b)
        | _, _, [t, v, b] => pure (.letE t v b)
        | _, _, _ => none

/-- Enough fuel for any term of the store. -/
def Store.depth (s : Store) : Nat := s.nodes.size + 1

/-- Whether an id is something of sort `sort` in the store. -/
def Store.has (s : Store) (sort : NodeSort) (id : UInt32) : Bool :=
  if isLeaf id then
    let n := payload id
    let name (i : UInt32) := i.toNat < s.names.size
    let kind := kindOf id
    sort == .term &&
      if kind == tagSort then (readLevel s n.toNat).isSome
      else if kind == tagBound || kind == tagHole then true
      else if kind == tagConstant then (nearConstant s id).isSome
      else if kind == tagNat then
        n % 2 == 0 || match s.names[(n / 2).toNat]? with
          | some digits => numeral digits && (smallNumeral digits).isNone
          | none => false
      else kind == tagVar && name n
  else match s.byId.get? id with
    | some n => sortOf n.tag == sort
    | none => false

def unfold (s : Store) (id : UInt32) : Option Term :=
  if s.has .term id then unfoldF s s.depth id else none

/-! ## Bytes -/

def putU32 (out : ByteArray) (w : UInt32) : ByteArray :=
  out.push (w &&& 0xFF).toUInt8 |>.push ((w >>> 8) &&& 0xFF).toUInt8
    |>.push ((w >>> 16) &&& 0xFF).toUInt8 |>.push ((w >>> 24) &&& 0xFF).toUInt8

def pad16 (out : ByteArray) : ByteArray := Id.run do
  let mut out := out
  while out.size % 16 != 0 do
    out := out.push 0
  out

def putWords (out : ByteArray) (words : Array UInt32) : ByteArray :=
  pad16 (words.foldl putU32 out)

/-- Where each of parts with these lengths ends. -/
def endsOf (lengths : Array Nat) : Array UInt32 :=
  (lengths.foldl (init := (#[], 0)) fun (ends, at_) n =>
    (ends.push (at_ + n).toUInt32, at_ + n)).1

def write (s : Store) : ByteArray :=
  let names := s.names.map String.toUTF8
  let nameBytes := names.foldl (· ++ ·) ByteArray.empty
  let items := s.lists.foldl (· ++ ·) #[]
  let words := s.nodes.foldl (fun out n => out ++ n.words) #[]
  let sizes := #[names.size, nameBytes.size, s.lists.size, items.size, words.size, 2]
  let out := putWords .empty (sizes.map Nat.toUInt32)
  let out := putWords out (endsOf (names.map ByteArray.size))
  let out := pad16 (out ++ nameBytes)
  let out := putWords out (endsOf (s.lists.map Array.size))
  let out := putWords out items
  putWords out words

/-- What is left to read of a file: the bytes, and where. -/
abbrev Reader := StateT Nat (Except String)

/-- The next `len` bytes, and the zeros after them. -/
def nextBytes (file : ByteArray) (len : Nat) : Reader ByteArray := do
  let from_ ← get
  let end_ := from_ + len
  let next := (end_ + 15) / 16 * 16
  if next > file.size then throw "the store is cut short"
  for i in [end_:next] do
    if file[i]! != 0 then throw "the store's padding is not zero"
  set next
  pure (file.extract from_ end_)

def u32At (b : ByteArray) (at_ : Nat) : UInt32 :=
  b[at_]!.toUInt32 ||| (b[at_ + 1]!.toUInt32 <<< 8)
    ||| (b[at_ + 2]!.toUInt32 <<< 16) ||| (b[at_ + 3]!.toUInt32 <<< 24)

def nextWords (file : ByteArray) (len : Nat) : Reader (Array UInt32) := do
  let bytes ← nextBytes file (4 * len)
  pure (Array.ofFn fun i : Fin len => u32At bytes (4 * i))

/-- The parts that end where `ends` says, one after the other, and that they
are all there is of `size`. -/
def cuts (ends : Array UInt32) (size : Nat) : Except String (Array (Nat × Nat)) := do
  let mut out := #[]
  let mut from_ := 0
  for e in ends do
    let e := e.toNat
    if e < from_ || e > size then throw "a name or a list ends out of its place"
    out := out.push (from_, e)
    from_ := e
  if from_ != size then throw "something is after the last name or list"
  pure out

/-- The node that starts at `at_` among the words, and how many it has. -/
def nodeAt (words : Array UInt32) (at_ : Nat) : Except String (Node × Nat) := do
  let short := "a node has an unknown tag or is cut short"
  let tag := words[at_]!
  let form := (tag / 16).toNat
  let many := kindOf tag == tagApp && form == 255
  let some count := if many then words[at_ + 1]?.map UInt32.toNat else some form | throw short
  let some kinds := ops tag (1 + count) | throw short
  let from_ := at_ + if many then 2 else 1
  if from_ + kinds.length > words.size then throw short
  let n : Node := { tag, operands := words.extract from_ (from_ + kinds.length) }
  pure (n, n.words.size)

/-- That a node is one that a store makes: its operands are in the store,
and it is in the one form that the term has. -/
def check (s : Store) (n : Node) : Except String Unit := do
  let some kinds := ops n.tag n.operands.size | throw "a node has an unknown tag"
  let ids (l : UInt32) := s.lists[l.toNat]?
  for (k, o) in kinds.zip n.operands.toList do
    let ok := match k with
      | .num => true
      | .bool => o ≤ 1
      | .id sort => s.has sort o
      | .sym => o.toNat < s.names.size
      | .list => (ids o).isSome
      | .ids sort => ((ids o).map (·.all (s.has sort))).getD false
    if !ok then throw "a node's operand is out of range"
  let oneForm :=
    if n.tag == tagFarConstant then (constantOf s n.operands[0]! n.operands[1]!).isSome && !constantIn n.operands[0]! n.operands[1]!
    else if n.tag == tagCases then !((ids n.operands[2]!).getD #[]).isEmpty
    else if kindOf n.tag == tagApp then
      n.operands.size > 1 && kindOf n.operands[0]! != tagApp
        && n == callNode n.operands[0]! (n.operands.extract 1 n.operands.size)
    else true
  if !oneForm then throw "a node is not in the form that the store writes"

/-- The store a stored form holds, or why it is refused: what Rust's
`Store::read` accepts. -/
def read (file : ByteArray) : Except String Store := do
  let reading : Reader Store := do
    let sizes ← nextWords file 6
    let size (i : Nat) := sizes[i]!.toNat
    if size 0 > smallNumerals || size 4 % 2 != 0 || size 4 / 2 > payloads then
      throw "the store's sizes are out of range"
    unless size 5 == 2 do throw "unsupported term store version"
    let ends ← nextWords file (size 0)
    let bytes ← nextBytes file (size 1)
    let mut st : Store := {}
    for (from_, end_) in ← cuts ends (size 1) do
      let some name := String.fromUTF8? (bytes.extract from_ end_) | throw "a name is not UTF-8"
      if st.nameIx.contains name then throw "the store holds a name twice"
      st := { st with
        names := st.names.push name
        nameIx := st.nameIx.insert name st.names.size.toUInt32 }
    let ends ← nextWords file (size 2)
    let items ← nextWords file (size 3)
    for (from_, end_) in ← cuts ends (size 3) do
      let l := items.extract from_ end_
      if st.listIx.contains l then throw "the store holds a list twice"
      st := { st with
        lists := st.lists.push l
        listIx := st.listIx.insert l st.lists.size.toUInt32 }
    let words ← nextWords file (size 4)
    let mut at_ := 0
    while at_ < words.size do
      let (n, len) ← nodeAt words at_
      if words.extract at_ (at_ + len) != n.words then throw "a node's padding is not zero"
      check st n
      if st.nodeIx.contains n then throw "the store holds a term twice"
      st := st.push n (idOf n.tag (at_ / 2).toUInt32)
      at_ := at_ + len
    if (← get) != file.size then throw "the store is longer than it says"
    pure st
  (·.1) <$> reading.run 0

end Proverb.ProofKernel.Store
