import Proverb.CoreSpec.Erase
import Proverb.CoreSpec.Layout
import Proverb.CoreSpec.Run

/-!
# The runtime IR, run

An interpreter of the IR that erasure produces (`CoreSpec.Erase`). Running
a program's Core (`CoreSpec.Run`) and running its erased IR must end the
same way; `core-run` prints both and `cargo xtask diff-run --core` compares
them with each other and with the compiled program.

Memory is byte-addressed, laid out by the backends' rule
(`CoreSpec.Layout`), so the model checks the offsets the backends use
(issues/witness-table-dictionaries.md, W4). A block is an array of bytes.
Integers, floats, characters, booleans and tags are stored in the
target's byte order. A view can thus read or replace any subrange.
Pointers and function addresses keep their identity in the first byte
and mark the rest as part of it. Cutting one makes its pieces unreadable.
Padding and memory never written are empty.

A local is a block of its own, except a parameter passed by reference: its
local names the caller's place. Statics are blocks stored before the run.
A pointer is a block and a byte offset in it.
-/
namespace Proverb.CoreSpec.IRRun
open Proverb.CoreSpec Proverb.CoreSpec.Erase Proverb.CoreSpec.Layout
open Proverb.CoreSpec.Run (Cell Loc Stop Outcome)

/-- One byte of memory. -/
inductive Byte where
  | empty
  /-- The first byte of a scalar of `size` bytes. -/
  | start (c : Cell) (size : Nat)
  /-- A later byte of the scalar that starts before it. -/
  | part
  deriving Inhabited

/-- A value of an IR type: as many bytes as the type's size. -/
abbrev Image := Array Byte

structure Mem where
  blocks : Array (Option (Array Byte)) := #[]
  /-- Where each static is stored. -/
  statics : List (String × Loc) := []
  /-- The slot stack's block, once a slot is made, and its top. The block
  grows as slots need it, up to `SLOT_STACK_BYTES`. -/
  slotBlock : Option Nat := none
  /-- What a pointer to a value with no bytes points to. Such pointers can
  coincide at runtime, and name no writable byte. -/
  emptyBlock : Option Nat := none
  /-- What the null pointer points to, which no `Ptr` does (`types.ptr`). -/
  nullBlock : Option Nat := none
  /-- Blocks that can be returned to System. Scratch slots and the null
  sentinel are never members. -/
  system : List Nat := []
  slotTop : Nat := 0
  fuel : Nat

abbrev M := StateT Mem (Except Stop)

def stuck {α : Type} (why : String) : M α := throw (.stuck why)

def tick : M Unit := do
  let h ← get
  match h.fuel with
  | 0 => throw .outOfFuel
  | n + 1 => set { h with fuel := n }

def lay (P : IProgram) (t : IType) : M Layout :=
  match layout P t with
  | .ok l => pure l
  | .error e => stuck e

def size (P : IProgram) (t : IType) : M Nat := return (← lay P t).size

/-- The image of one scalar of `n` bytes. -/
def scalar (P : IProgram) (c : Cell) (n : Nat) : Image :=
  let bytes (v : Int) :=
    let ds := Prim.toLeBytes (8 * n) v
    ((if P.bigEndian then ds.reverse else ds).map fun d => Byte.start (.int d) 1).toArray
  match c with
  | .int v => bytes v
  | .bool v => bytes v.toNat
  | .char v => bytes v
  | _ => if n == 0 then #[] else #[.start c n] ++ Array.replicate (n - 1) .part

def empty (n : Nat) : Image := Array.replicate n .empty

/-- `img` with `part` written at `off`, its scalars that do not fit cut. -/
def place (img part : Image) (off : Nat) : Image := Id.run do
  let mut out := img
  for i in [0:part.size] do
    out := out.set! (off + i) part[i]!
  out

/-- The bytes of a block from `off`, a scalar cut by either end made
unreadable. -/
def cut (b : Array Byte) (off n : Nat) : Image := Id.run do
  let mut out : Image := (b.extract off (off + n))
  for i in [0:out.size] do
    match out[i]! with
    | .start _ k => if i + k > n then out := out.set! i .empty
    | _ => pure ()
  out

def block (l : Loc) : M (Array Byte) := do
  let some (some b) := (← get).blocks[l.block]? | stuck "a freed or unallocated block"
  pure b

def readImage (l : Loc) (n : Nat) : M Image := do
  let b ← block l
  if l.off + n > b.size then stuck "a read outside its block"
  pure (cut b l.off n)

def writeImage (l : Loc) (img : Image) : M Unit := do
  let mut b ← block l
  if l.off + img.size > b.size then stuck "a write outside its block"
  if img.size == 0 then return
  -- A scalar that starts before the write and reaches into it is destroyed.
  let mut j := l.off
  while j > 0 do
    j := j - 1
    match b[j]! with
    | .part => continue
    | .start _ k => if j + k > l.off then b := b.set! j .empty
    | .empty => pure ()
    break
  -- So is a scalar that the write cuts at its end.
  let mut k := l.off + img.size
  while k < b.size do
    match b[k]! with
    | .part => b := b.set! k .empty; k := k + 1
    | _ => break
  b := place b img l.off
  modify fun h => { h with blocks := h.blocks.set! l.block (some b) }

def alloc (n : Nat) : M Loc := do
  -- Read the index before extending the array. Keeping the old heap
  -- alive across the push copies every previous block at each allocation.
  modifyGet fun h =>
    let index := h.blocks.size
    (⟨index, 0⟩, { h with blocks := h.blocks.push (some (empty n)) })

/-- The bytes of the slot stack: `proverb_erase::SLOT_STACK_BYTES`. -/
def slotStackBytes : Nat := 8 * 2 ^ 20

/-- A slot of `size` bytes at a multiple of `align` above the top. -/
def slot (size align : Nat) : M Loc := do
  let h ← get
  let at_ := (h.slotTop + align - 1) / align * align
  if align == 0 || at_ + size > slotStackBytes then throw .abort
  let b ← match h.slotBlock with
    | some b => pure b
    | none => do
      let l ← alloc 0
      modify fun h => { h with slotBlock := some l.block }
      pure l.block
  let h ← get
  let some (some bytes) := h.blocks[b]? | stuck "the slot stack is gone"
  let bytes := if bytes.size < at_ + size then bytes ++ empty (at_ + size - bytes.size) else bytes
  set { h with blocks := h.blocks.set! b (some bytes), slotTop := at_ + size }
  pure ⟨b, at_⟩

def free (l : Loc) : M Unit :=
  modify fun h => { h with blocks := h.blocks.set! l.block none }

/-- The scalar an image holds. -/
def scalarOf (img : Image) : M Cell :=
  match (img[0]? : Option Byte) with
  | some (.start c k) => if k == img.size then pure c else stuck "a read of part of a scalar"
  | some .part => stuck "a read of part of a scalar"
  | some .empty => stuck "a read of an empty value"
  | none => stuck "a read of a scalar of no size"

def null : M Loc := do
  if let some b := (← get).nullBlock then return ⟨b, 0⟩
  let l ← alloc 0
  modify fun h => { h with nullBlock := some l.block }
  return l

/-- Reassemble a scalar, also after a write through a differently
typed view. Only null can be constructed from bytes at a pointer niche. -/
def scalarAs (P : IProgram) (t : IType) (img : Image) : M Cell := do
  let some digits := img.toList.mapM (fun b => match b with
    | .start (.int x) 1 => some x
    | _ => none) | return ← scalarOf img
  if digits.isEmpty then stuck "a read of a scalar of no size"
  let number signed := Prim.fromLeBytes (8 * img.size) signed
    (if P.bigEndian then digits.reverse else digits)
  let u := (number false).toNat
  match t with
  | .int _ s => return .int (number s)
  | .u32 | .float _ => return .int u
  | .char =>
    if u < 0xD800 ∨ (0xDFFF < u ∧ u < 0x110000) then return .char u
    stuck "a read of bytes that are no character"
  | .bool =>
    if u > 1 then stuck "a read of a byte that is no boolean"
    return .bool (u == 1)
  | .ptr _ =>
    if u != 0 then stuck "a read of bytes that are no pointer"
    return .ptr (← null).block 0
  | _ => stuck "a read of bytes that are no scalar"

/-- The scalar at a location, of type `t`. -/
def readScalar (P : IProgram) (l : Loc) (t : IType) : M Cell := do
  let ly ← lay P t
  if l.off % ly.align != 0 then stuck "a misaligned read"
  let c ← scalarAs P t (← readImage l ly.size)
  if c matches .empty then stuck "a read of bytes that are no value of the type"
  pure c

def asNat : Cell → M Nat
  | .int v => if v < 0 then stuck "a negative index" else pure v.toNat
  | _ => stuck "an index that is not an integer"

def asLoc : Cell → M Loc
  | .ptr b o => pure ⟨b, o⟩
  | _ => stuck "a dereference of a value that is not a pointer"

def offsetBy (l : Loc) (k : Nat) : Loc := ⟨l.block, l.off + k⟩

/-- `usize` of the program's target. -/
def usize (P : IProgram) : IType := Erase.wordIType P.word

/-- The bytes of a pointer, a function address or a `usize`. -/
def ptrBytes (P : IProgram) : Nat := P.word / 8

structure Frame where
  /-- Where each local is stored, by index. -/
  locals : Array Loc
  types : Array IType

/-- How a statement ended. -/
inductive Flow where
  | normal
  | ret (img : Image)
  | brk (l : Nat)
  | cont (l : Nat)
  deriving Inhabited

/-- The value of an index. -/
def index (P : IProgram) (fr : Frame) : Index → M Nat
  | .literal n => pure n
  | .local l => do asNat (← readScalar P fr.locals[l]! fr.types[l]!)
  | .deref l => do
    let .ptr t := fr.types[l]! | stuck "an index through a value that is not a pointer"
    asNat (← readScalar P (← asLoc (← readScalar P fr.locals[l]! (.ptr t))) t)

/-- The data, length and element type of an array or slice at a location. -/
def sequence (P : IProgram) (l : Loc) : IType → M (Loc × Nat × IType)
  | .array t n => pure (l, n, t)
  | .slice t => do
    let p ← readScalar P l (.ptr t)
    let n ← readScalar P (offsetBy l (ptrBytes P)) (usize P)
    pure (← asLoc p, ← asNat n, t)
  | _ => stuck "an element of a value that is neither an array nor a slice"

/-- The location and type of a place. -/
def placeOf (P : IProgram) (fr : Frame) (p : IPlace) : M (Loc × IType) := do
  let mut (l, t) ← match p.root with
    | .local x => pure (fr.locals[x]!, fr.types[x]!)
    | .static x => do
      match (← get).statics.lookup x, (P.statics.find? (·.1 == x)) with
      | some l, some (_, t, _) => pure (l, t)
      | _, _ => stuck s!"{x} is not a static"
  for proj in p.path do
    match proj, t with
    | .deref, .ptr u => l ← asLoc (← readScalar P l t); t := u
    | .field i, .struct n => do
      let some fs := P.structs.lookup n | stuck s!"no struct {n}"
      let some (_, u) := fs[i]? | stuck "no such field"
      let some off := (← lay P t).fields[i]? | stuck "no such field"
      l := offsetBy l off; t := u
    | .element ix, _ => do
      let (data, n, u) ← sequence P l t
      let i ← index P fr ix
      if i ≥ n then stuck "an element past the end"
      l := offsetBy data (i * (← size P u)); t := u
    | .payload v f, .enum n => do
      let some vs := P.enums.lookup n | stuck s!"no enum {n}"
      let some (_, ts) := vs[v]? | stuck "no such variant"
      let some u := ts[f]? | stuck "no such payload field"
      let some offs := (← lay P t).variants[v]? | stuck "no such variant"
      let some off := offs[f]? | stuck "no such payload field"
      l := offsetBy l off; t := u
    | _, _ => stuck "a projection the place's type does not have"
  pure (l, t)

/-- An operand's image, and its type. -/
def operand (P : IProgram) (fr : Frame) : IOperand → M (Image × IType)
  | .read p => do
    let (l, t) ← placeOf P fr p
    let ly ← lay P t
    if l.off % ly.align != 0 then stuck "a misaligned read"
    pure (← readImage l ly.size, t)
  | .function g => pure (scalar P (.fn g []) (ptrBytes P), .ptr .unit)
  | .foreignFn g => pure (scalar P (.fn g []) (ptrBytes P), .foreignFn)
  | .u32 n => pure (scalar P (.int n) 4, .u32)
  | .integer w s v => pure (scalar P (.int v) (w / 8), .int w s)
  | .bool b => pure (scalar P (.bool b) 1, .bool)
  | .char c => pure (scalar P (.char c) 4, .char)
  | .unit => pure (#[], .unit)
  | .address _ => stuck "the address of a static outside the value of one"
  | .sizeOf t => do pure (scalar P (.int (← size P t)) (ptrBytes P), usize P)
  | .offsetOf t i => do
    let some off := (← lay P t).fields[i]? | stuck "no such record field"
    pure (scalar P (.int off) (ptrBytes P), usize P)
  | .alignOf t => do pure (scalar P (.int (← lay P t).align) (ptrBytes P), usize P)
  | .isPointer t => pure (scalar P (.bool (isPointer P t)) 1, .bool)

def cell (P : IProgram) (fr : Frame) (o : IOperand) : M Cell := do
  let (img, t) ← operand P fr o
  scalarAs P t img

/-- The width and signedness of an integer type. -/
def intType : IType → Option (Nat × Bool)
  | .u32 => some (32, false)
  | .int w s => some (w, s)
  | _ => none

/-- The image of a primitive operation's result of type `dest`. -/
def ofPrim (P : IProgram) (dest : IType) (r : Prim.Result) : M Image := do
  match r with
  | .int v => pure (scalar P (.int v) (← size P dest))
  | .bool b => pure (scalar P (.bool b) 1)
  | .abort => throw .abort
  | .undefined why => stuck why

def lookupFn (P : IProgram) (g : String) : M IFunction :=
  match P.functions.find? (·.name == g) with
  | some f => pure f
  | none => stuck s!"no function {g}"

/-- Fields of the given types at the given offsets, in an image of `n`
bytes. -/
def assemble (n : Nat) (parts : List (Image × Nat)) : Image :=
  parts.foldl (fun img (p, off) => place img p off) (empty n)

def emptyBlock : M Nat := do
  if let some b := (← get).emptyBlock then return b
  let l ← alloc 0
  modify fun h => { h with emptyBlock := some l.block }
  return l.block

/-- The bytes of variant `v` of the enum or union `n`, from its payload's. -/
def enumImage (P : IProgram) (n : String) (v : Nat) (parts : List Image) : M Image := do
  let ly ← lay P (.enum n)
  let some offs := ly.variants[v]? | stuck "no such variant"
  -- The tag is at offset 0 (`CoreSpec.Layout`), and a `u32` unless the enum
  -- names its type: a shared generic body reads and writes it as one. A union
  -- stores none, nor does an enum stored as a pointer.
  -- The stored bit pattern of a declared tag need not be the ordinal.
  if P.untagged.contains n then return assemble ly.size (parts.zip offs)
  if let some none_ := ly.null then
    if v == none_ then
      let p ← null
      return scalar P (.ptr p.block p.off) ly.size
    return assemble ly.size (parts.zip offs)
  let tag := ((P.tagValues.lookup n).getD [])[v]?.getD v
  let width ← size P ((P.tags.lookup n).getD .u32)
  pure (assemble ly.size ((scalar P (.int tag) width, 0) :: parts.zip offs))

def isNull (p : Loc) : M Bool := return (← get).nullBlock == some p.block && p.off == 0

/-- The variant that a value of the enum `t` holds: its tag at
offset 0 (`CoreSpec.Layout`), or whether it is the null pointer. -/
def variantOf (P : IProgram) (t : IType) (img : Image) : M Nat := do
  match (← lay P t).null with
  | some none_ =>
    let .ptr b off ← scalarAs P (.ptr .unit) (img.extract 0 (ptrBytes P)) | stuck "a case on a value with no pointer"
    pure (if ← isNull ⟨b, off⟩ then none_ else 1 - none_)
  | none =>
    -- `tagValues` holds bit patterns, so a signed tag is read by its bits.
    let ty := match t with
      | .enum n => match P.tags.lookup n with
        | some (.int w _) => .int w false
        | _ => .u32
      | _ => .u32
    let .int tag ← scalarAs P ty (img.extract 0 (← size P ty)) | stuck "a case on a value with no tag"
    if let .enum n := t then
      if let some values := P.tagValues.lookup n then
        let some i := values.idxOf? tag.toNat | stuck "invalid stored tag"
        return i
    pure tag.toNat

/-- Only the requested extent is accessible, even if C rounds up. The
interpreter models an allocator that declines requests over 8 MiB. -/
def tryAlloc (P : IProgram) (n a : Nat) : M Loc := do
  if a == 0 || a &&& (a - 1) != 0 then stuck "invalid System alignment"
  let align := max a (ptrBytes P)
  let rounded := (n + align - 1) / align * align
  if n == 0 || rounded >= 2 ^ (P.word - 1) || n > 8 * 2 ^ 20 then
    return ← null
  let l ← alloc n
  modify fun h => { h with system := l.block :: h.system }
  return l

def systemFree (p : Loc) : M Unit := do
  unless p.off == 0 && (← get).system.contains p.block do
    stuck "free without a live System allocation"
  modify fun h => { h with system := h.system.erase p.block }
  free p

/-- The C allocator (RFC 0082 `env.birth`), as `CoreSpec.Run` runs it. -/
def environment (P : IProgram) (g : String) (args : List Cell) : M (Option Image) := do
  match g, args with
  | "aligned_alloc", [.int al, .int n] =>
    if al ≤ 0 || n < 0 then stuck "aligned_alloc of a negative size or alignment"
    -- C gives blocks only at a power-of-two alignment.
    if al.toNat &&& (al.toNat - 1) != 0 then stuck "aligned_alloc at an alignment that is not a power of two"
    let l ← alloc n.toNat
    pure (some (scalar P (.ptr l.block l.off) (ptrBytes P)))
  | "free", [.ptr b off] =>
    if ← isNull ⟨b, off⟩ then return some #[]
    if off != 0 || (← get).emptyBlock == some b then stuck "free of a pointer the allocator did not give"
    let some (some _) := (← get).blocks[b]? | stuck "free of a retired block"
    free ⟨b, off⟩
    pure (some #[])
  | _, _ => pure none

mutual

partial def callFn (P : IProgram) (g : String) (args : List (IArg × Frame)) : M Image := do
  tick
  let f ← lookupFn P g
  if f.through then
    let (.value o, caller) :: args := args | stuck "a call through no pointer"
    let .fn g _ ← cell P caller o | stuck "a call through a value that is not a function address"
    return ← callFn P g args
  if f.body.isNone && f.cAbi then
    if let some img ← environment P g (← args.mapM fun (a, caller) => match a with
        | .value o => cell P caller o
        | _ => stuck "a C function given a place") then
      return img
  let some body := f.body | stuck s!"a call of {g}, which has no body"
  if f.params.length != args.length then stuck "a call with the wrong number of arguments"
  let types := f.locals.toArray.map (·.2)
  -- Every local gets a block; a by-reference parameter's is replaced by
  -- the caller's place.
  let mut locals : Array Loc := #[]
  let mut owned : List Loc := []
  for t in types do
    let l ← alloc (← size P t)
    locals := locals.push l
    owned := l :: owned
  for ((x, _), (a, caller)) in f.params.zip args do
    match a with
    | .value o => writeImage locals[x]! (← operand P caller o).1
    | .moved p => do
      let (l, t) ← placeOf P caller p
      writeImage locals[x]! (← readImage l (← size P t))
    | .shared p | .mutable p => do
      let (l, _) ← placeOf P caller p
      locals := locals.set! x l
  let fr : Frame := { locals, types }
  let flow ← exec P fr body
  for l in owned do free l
  match flow with
  | .ret img => pure img
  | _ => stuck s!"{g} ended without returning"

partial def value (P : IProgram) (fr : Frame) (dest : IType) : IValue → M Image
  | .charConversion o => do
    match dest, ← cell P fr o with
    | .char, .int n => pure (scalar P (.char n.toNat) 4)
    | .u32, .char n => pure (scalar P (.int n) 4)
    | _, _ => stuck "a character conversion of another type"
  | .use o | .floatBits o => return (← operand P fr o).1
  | .prim op mode a b => do
    -- An operation's width is its operands'; a flag's result is a `bool`.
    let width ← if mode == .flag then pure (← operand P fr a).2 else pure dest
    let a ← cell P fr a
    let b ← cell P fr b
    let compare (c : CmpOp) : M Image :=
      match a, b with
      | .int x, .int y | .char x, .char y => pure (scalar P (.bool (Prim.cmp c x y)) 1)
      | .bool x, .bool y => pure (scalar P (.bool (Prim.cmp c x.toNat y.toNat)) 1)
      | _, _ => stuck "a comparison of operands of another type"
    let arith (o : ArithOp) : M Image :=
      match intType width, a, b with
      | some (w, s), .int x, .int y => ofPrim P dest (Prim.arith o mode w s x y)
      | _, .bool x, .bool y =>
        match o with
        | .and => pure (scalar P (.bool (x && y)) 1)
        | .or => pure (scalar P (.bool (x || y)) 1)
        | .xor => pure (scalar P (.bool (x != y)) 1)
        | _ => stuck "arithmetic on booleans"
      | _, _, _ => stuck "arithmetic on operands of another type"
    match op with
    | .add => arith .add | .sub => arith .sub | .mul => arith .mul
    | .div => arith .div | .mod => arith .rem
    | .shl => arith .shl | .shr => arith .shr
    | .and => arith .and | .or => arith .or | .xor => arith .xor
    | .eq => compare .eq | .ne => compare .ne | .lt => compare .lt
    | .le => compare .le | .gt => compare .gt | .ge => compare .ge
  | .count op o => do
    match intType (← operand P fr o).2, ← cell P fr o with
    | some (w, _), .int x =>
      let u := Prim.bits w x
      let n := match op with
        | .ones => Prim.popcount w u
        | .leadingZeros => Prim.leadingZeros w u
        | .trailingZeros => Prim.trailingZeros w u
      pure (scalar P (.int n) 4)
    | _, _ => stuck "a bit count of an operand of another type"
  | .not o => do
    match intType dest, ← cell P fr o with
    | some (w, s), .int x => pure (scalar P (.int (Prim.not w s x)) (w / 8))
    | _, .bool x => pure (scalar P (.bool !x) 1)
    | _, _ => stuck "a complement of an operand of another type"
  | .neg mode o => do
    let width ← if mode == .flag then pure (← operand P fr o).2 else pure dest
    match intType width, ← cell P fr o with
    | some (w, s), .int x => ofPrim P dest (Prim.neg mode w s x)
    | _, _ => stuck "a negation of an operand of another type"
  | .convert mode o t => do
    match intType t, ← cell P fr o with
    | some (w, s), .int x => ofPrim P dest (Prim.convert mode w s x)
    | _, _ => stuck "a conversion of an operand of another type"
  | .call g as => callFn P g (as.map (·, fr))
  | .callPtr o as => do
    match ← cell P fr o with
    | .fn g _ => callFn P g (as.map (·, fr))
    | _ => stuck "a call through a value that is not a function address"
  | .struct n os => do
    let ly ← lay P (.struct n)
    let parts ← os.mapM fun o => return (← operand P fr o).1
    pure (assemble ly.size (parts.zip ly.fields))
  | .enum n v os => do enumImage P n v (← os.mapM fun o => return (← operand P fr o).1)
  | .address p => do let (l, _) ← placeOf P fr p; pure (scalar P (.ptr l.block l.off) (ptrBytes P))
  | .array os => do
    let parts ← os.mapM fun o => return (← operand P fr o).1
    pure (parts.foldl (· ++ ·) #[])
  | .arrayRepeat o => do
    let .array _ n := dest | stuck "a repeated array assigned to a non-array"
    let img := (← operand P fr o).1
    pure ((List.replicate n img).foldl (· ++ ·) #[])
  | .range p lo hi => do
    let (l, t) ← placeOf P fr p
    -- A borrowed range can also start at a data pointer. Its
    -- accessible extent ends at the end of the allocation.
    let (data, n, u) ← match t with
      | .ptr u => do
        let p ← asLoc (← readScalar P l t)
        let stride ← size P u
        let b ← block p
        let cap := if stride == 0 then 2 ^ P.word - 1 else (b.size - p.off) / stride
        pure (p, cap, u)
      | _ => sequence P l t
    let lo ← index P fr lo
    let hi ← index P fr hi
    if lo > hi || hi > n then stuck "a range outside its sequence"
    let start := offsetBy data (lo * (← size P u))
    let w := ptrBytes P
    pure (assemble (2 * w) [(scalar P (.ptr start.block start.off) w, 0), (scalar P (.int (hi - lo : Nat)) w, w)])
  | .sliceData p => do
    let (l, t) ← placeOf P fr p
    let (data, _, _) ← sequence P l t
    pure (scalar P (.ptr data.block data.off) (ptrBytes P))
  | .len p _ => do
    let (l, t) ← placeOf P fr p
    let (_, n, _) ← sequence P l t
    pure (scalar P (.int n) (← size P dest))
  | .slot size align => do
    let size ← asNat (← cell P fr size)
    let align ← asNat (← cell P fr align)
    let l ← slot size align
    pure (scalar P (.ptr l.block l.off) (ptrBytes P))
  | .slotMark => do pure (scalar P (.int (← get).slotTop) (ptrBytes P))
  | .emptyPtr => do
    pure (scalar P (.ptr (← emptyBlock) 0) (ptrBytes P))
  | .nullPtr => do
    let p ← null
    pure (scalar P (.ptr p.block p.off) (ptrBytes P))
  | .tryAlloc size align => do
    let n ← asNat (← cell P fr size)
    let a ← asNat (← cell P fr align)
    let l ← tryAlloc P n a
    pure (scalar P (.ptr l.block l.off) (ptrBytes P))
  | .isNull ptr => do
    let p ← asLoc (← cell P fr ptr)
    pure (scalar P (.bool (← isNull p)) 1)
  | .pointerTag base word => do
    let l ← asLoc (← cell P fr base)
    let n ← asNat (← cell P fr word)
    pure (scalar P (.ptr l.block (l.off + n)) (ptrBytes P))
  | .pointerClear base mask => do
    let l ← asLoc (← cell P fr base)
    let m ← asNat (← cell P fr mask)
    let a := if (← get).nullBlock == some l.block then l.off else Run.virtualAddress P.word l
    pure (scalar P (.ptr l.block (l.off - (a &&& m))) (ptrBytes P))
  | .offset base bytes => do
    let l ← asLoc (← cell P fr base)
    let n ← asNat (← cell P fr bytes)
    pure (scalar P (.ptr l.block (l.off + n)) (ptrBytes P))
  -- Memory is untyped bytes: a cast keeps the address.
  | .pointerAddress o => do
    -- Observing a whole union word also accepts the numeric variant.
    -- The image is already the result. Do not construct a pointer.
    let (img, ty) ← operand P fr o
    if img.size == ptrBytes P && img.all (· matches .start (.int _) 1) then return img
    let p ← asLoc (← scalarAs P ty img)
    let n := if (← get).nullBlock == some p.block then p.off else Run.virtualAddress P.word p
    pure (scalar P (.int n) (ptrBytes P))
  | .addressPointer _ => stuck "an address"
  | .pointerCast o _ => do pure (← operand P fr o).1

partial def exec (P : IProgram) (fr : Frame) : IStmt → M Flow
  | .block ss => do
    for s in ss do
      match ← exec P fr s with
      | .normal => pure ()
      | flow => return flow
    pure .normal
  | .assign p v => do
    let (l, t) ← placeOf P fr p
    writeImage l (← value P fr t v)
    pure .normal
  | .ite o a b => do
    match ← cell P fr o with
    | .bool true => exec P fr a
    | .bool false => exec P fr b
    | _ => stuck "a branch on a value that is not a boolean"
  | .case o arms => do
    let (img, t) ← operand P fr o
    let v ← variantOf P t img
    let some (_, binds, body) := arms.find? (·.1 == v) | stuck "no arm for the variant"
    let some offs := (← lay P t).variants[v]? | stuck "no such variant"
    for (x, off) in binds.zip offs do
      let n ← size P fr.types[x]!
      writeImage fr.locals[x]! (cut img off n)
    exec P fr body
  | .casePlace p arms => do
    let (l, t) ← placeOf P fr p
    let v ← variantOf P t (← readImage l (← size P t))
    let some (_, body) := arms.find? (·.1 == v) | stuck "no arm for the variant"
    exec P fr body
  | .loop l body => do
    let mut out := Flow.normal
    for _ in [0:100000] do
      tick
      match ← exec P fr body with
      | .normal => continue
      | .cont k => if k == l then continue else out := .cont k
      | .brk k => out := if k == l then .normal else .brk k
      | flow => out := flow
      break
    pure out
  | .brk l => pure (.brk l)
  | .cont l => pure (.cont l)
  | .ret o => do pure (.ret (← operand P fr o).1)
  | .unreachable => stuck "a statement with a proof of False ran"
  | .abort => throw .abort
  | .startE _ => pure .normal
  | .endE _ => pure .normal
  | .asm .. => stuck "asm code, which the model does not run"
  | .free ptr => do
    systemFree (← asLoc (← cell P fr ptr))
    pure .normal
  | .slotRelease mark => do
    let m ← asNat (← cell P fr mark)
    modify fun h => { h with slotTop := m }
    pure .normal
  | .copyBytes dst src n => do
    let d ← asLoc (← cell P fr dst)
    let s ← asLoc (← cell P fr src)
    let n ← asNat (← cell P fr n)
    if d.block == s.block && d.off < s.off + n && s.off < d.off + n then
      stuck "a byte copy between overlapping ranges"
    writeImage d (← readImage s n)
    pure .normal
  | .moveBytes dst src n => do
    let d ← asLoc (← cell P fr dst)
    let s ← asLoc (← cell P fr src)
    let n ← asNat (← cell P fr n)
    writeImage d (← readImage s n)
    pure .normal
  | .setBytes dst b n => do
    let d ← asLoc (← cell P fr dst)
    let .int b ← cell P fr b | stuck "setBytes of a value that is not a byte"
    let n ← asNat (← cell P fr n)
    writeImage d (Array.replicate n (Byte.start (.int b) 1))
    pure .normal
  -- One thread runs, so a step is what it does alone, whatever its order.
  | .fence _ => pure .normal
  | .atomic op _ old at_ v => do
    let (l, t) ← placeOf P fr at_
    let ly ← lay P t
    let n := ly.size
    if l.off % ly.align != 0 then stuck "a misaligned atomic step"
    let v ← v.mapM (operand P fr)
    -- a `store` alone needs no value there
    if op == .store then
      let some (new, _) := v | stuck "an atomic store without its value"
      writeImage l new
      return .normal
    let was ← readImage l n
    let some dst := old | stuck "an atomic step whose value goes nowhere"
    writeImage (← placeOf P fr dst).1 was
    match op, v with
    | .load, none => pure ()
    | .swap, some (new, _) => writeImage l new
    | _, some (b, _) => do
      let some new := Run.atomicResult op (intType t) (← scalarAs P t was) (← scalarAs P t b)
        | stuck "an atomic step on values of this type"
      writeImage l (scalar P new n)
    | _, none => stuck "an atomic step without its value"
    pure .normal
  | .compareExchange _ _ done old at_ expected new => do
    let (l, t) ← placeOf P fr at_
    let was ← readImage l (← size P t)
    let same := Run.sameCell (← scalarAs P t was) (← cell P fr expected)
    let new := (← operand P fr new).1
    if same then writeImage l new
    writeImage (← placeOf P fr old).1 was
    writeImage (← placeOf P fr done).1 (scalar P (.bool same) 1)
    pure .normal

end

/-- The bytes a static of type `t` starts with. -/
partial def initImage (P : IProgram) (t : IType) : IInit → M Image
  | .value (.address x) => do
    let some l := (← get).statics.lookup x | stuck s!"no static {x}"
    return scalar P (.ptr l.block l.off) (ptrBytes P)
  | .value o => do
    let fr : Frame := { locals := #[], types := #[] }
    return (← operand P fr o).1
  | .parts xs => do
    let ly ← lay P t
    match t with
    | .struct n => do
      let some fs := P.structs.lookup n | stuck s!"no struct {n}"
      if fs.length != xs.length then stuck "a static with other than its struct's fields"
      let parts ← (xs.zip fs).mapM fun (x, f) => initImage P f.2 x
      return assemble ly.size (parts.zip ly.fields)
    | .array e n => do
      if n != xs.length then stuck "a static with other than its array's elements"
      return ((← xs.mapM (initImage P e)).foldl (· ++ ·) #[])
    | .slice e => do
      let [x, n] := xs | stuck "a static with other than a slice's address and length"
      return (← initImage P (.ptr e) x) ++ (← initImage P (usize P) n)
    | _ => stuck "a static with parts its type does not have"
  | .variant v xs => do
    let .enum n := t | stuck "a static with a variant its type does not have"
    let some vs := P.enums.lookup n | stuck s!"no enum {n}"
    let some (_, ts) := vs[v]? | stuck "no such variant"
    if ts.length != xs.length then stuck "a static with other than its variant's payload"
    enumImage P n v (← (xs.zip ts).mapM fun (x, u) => initImage P u x)

/-- Store every static before the run starts. One may hold the address of
another, or its own, so all have their place first. -/
def allocStatics (P : IProgram) : M Unit := do
  P.statics.forM fun (name, t, _) => do
    let l ← alloc (← size P t)
    modify fun h => { h with statics := h.statics ++ [(name, l)] }
  P.statics.forM fun (name, t, init) => do
    let some l := (← get).statics.lookup name | stuck s!"no static {name}"
    writeImage l (← initImage P t init)

/-- The scalars of a value of type `t`, in order: what `core-run` prints. -/
partial def cells (P : IProgram) (t : IType) (img : Image) : M (List Cell) := do
  match t with
  | .unit => pure []
  | .struct n => do
    let some fs := P.structs.lookup n | stuck s!"no struct {n}"
    let ly ← lay P t
    let parts ← (fs.zip ly.fields).mapM fun ((_, u), off) => do
      cells P u (cut img off (← size P u))
    pure parts.flatten
  | _ => pure [← scalarAs P t img]

/-- Run `main` with no arguments. -/
def run (P : IProgram) (fuel : Nat := 100000) : Outcome :=
  let go : M (List Cell) := do
    allocStatics P
    let main ← lookupFn P "main"
    cells P main.result (← callFn P "main" [])
  match go.run { fuel := fuel } with
  | .ok (cs, _) => .returned cs
  | .error .abort => .aborted
  | .error (.stuck why) => .stuck why
  | .error .outOfFuel => .outOfFuel

end Proverb.CoreSpec.IRRun
