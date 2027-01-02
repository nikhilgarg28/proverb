import Proverb.CoreSpec.Kernel
import Proverb.CoreSpec.LoanCount
import Proverb.CoreSpec.Prim

/-!
# Chapter 13 core, run

An interpreter of the run-time semantics of chapter 13
(`core.dyn.state`, `core.dyn.erasure`, `core.dyn.steps`, `core.dyn.stuck`),
for programs over the kernel logic. It is the reference that the compiled
program is compared with (`cargo xtask diff-run`), and that the run of the
erased program is compared with in Lean.

The state is the one the chapter describes: a heap of blocks of cells, a
stack of frames binding names to locations, and the statement. A cell
holds a primitive value, a pointer, the address of a function, the tag of
an enum, or nothing. A type's size P is its number of cells: one for a
scalar, a pointer or a function address; the sum of its runtime components
for a tuple or a struct, where a logical field has none; one for the tag
and the largest payload for an enum. A place P of an unsized type, `[T]` or
`str`, is a location with a length.

What erases has no step here: logical terms and statements, the logical
parameters of calls, joins and loops, and every call P of an erased function,
whose result is the one value P of a type of no cells. A move reads storage
without invalidating it.

Each static is a block allocated before the run starts and holding its
initializer; a `str` static holds one cell per byte of its text, and its
place is that block with the text's length. Primitive operations compute as
in `CoreSpec.Prim`. A call P of any other function with no
body is stuck.

Fuel bounds the steps of a run, so that a program that loops is reported,
not run forever. Nothing is proved about this interpreter.
-/
namespace Proverb.CoreSpec.Run
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

/-- What a cell holds. -/
inductive Cell where
  | empty
  | int (v : Int)
  | bool (b : Bool)
  | char (c : Nat)
  /-- A location: a block and an offset in it, in cells. -/
  | ptr (block off : Nat)
  /-- The address of a function at its type arguments, with the evidence
  for its bounds there (`core.check.evidence`). -/
  | fn (g : String) (types : List Kernel.Ty) (evidence : List Kernel.Ev := [])
  | tag (variant : Nat)
  /-- The type witnesses of a trait value, after the frame's type arguments
  are substituted (`core.any.dyn`): one cell before the body's cells, with
  the evidence for each binder's bounds (`core.check.evidence`). -/
  | types (ts : List Kernel.Ty) (evidence : List Kernel.Ev := [])
  deriving Inhabited

structure Loc where
  block : Nat
  off : Nat
  deriving Inhabited, BEq

/-- A byte offset within the representation of the original typed
place. Its source type includes the full extent of any borrowed slice. -/
structure BytePlace where
  root : Loc
  source : Kernel.Ty
  off : Nat
  deriving Inhabited

/-- What a name is bound to: a location with its type, and the length of an
unsized place; or, for a tuple of places, one binding per component. -/
inductive Binding where
  | at (l : Loc) (ty : Kernel.Ty) (len : Option Nat)
  | view (v : BytePlace) (ty : Kernel.Ty) (len : Option Nat)
  | parts (bs : List Binding) (ty : Kernel.Ty)
  deriving Inhabited

/-- Why a run stopped short of returning: the abort state, or no step. -/
inductive Stop where
  /-- The abort state (`abort`, `core.dyn.steps`). -/
  | abort
  /-- `core.dyn.stuck`: undefined behaviour, or a form this model does not
  run. -/
  | stuck (why : String)
  | outOfFuel
  deriving Inhabited, Repr

/-- How a statement ended. -/
inductive Flow where
  | ret (cells : List Cell)
  /-- An accessor's yielded places. -/
  | retPlaces (bs : List Binding)
  | jump (j : String)
  | cont (l : String)
  | brk (l : String)
  deriving Inhabited

/-- The heap: a block per allocation; a freed block is `none`. -/
structure Heap where
  blocks : Array (Option (Array Cell)) := #[]
  /-- The blocks the environment gave (RFC 0082 `env.birth`), with their
  alignment. Such a block has one cell per byte, and a value at byte offset
  `o` sits in the cells from `o` (a value has no more cells than bytes). The
  memory operations reach only these blocks. -/
  machine : List (Nat × Nat) := []
  /-- The places in cells whose address was asked for (`cell.primitive`), with
  the type of what each holds: a pointer to one reaches that value and
  nothing around it. -/
  cells : List (Loc × Kernel.Ty) := []
  /-- The places entered as mem blocks and not left (`mem.block`),
  each with its block of `machine`. Its bytes are a block of their own here,
  since a place has one cell per scalar and a block one per byte. -/
  entered : List (Loc × Nat) := []
  /-- The mem blocks turned into their bytes or made from them
  (`mem.block.raw`): the block of `machine` that holds the place, and the one
  that holds its bytes, for the reason `entered` gives. -/
  views : List (Nat × Nat) := []
  /-- Each `static mut` (`static.mut.handle`) by its place: its block of
  `machine`, for the reason `entered` gives, and whether it is held. -/
  mutStatics : List (Loc × Nat × Bool) := []
  /-- Where each static is stored. -/
  statics : List (String × Binding) := []
  fuel : Nat

/-- One possible placement for an interpreter run. A block starts on
a multiple of every permitted alignment. Offsets into machine blocks
are counted in bytes. The result has no operation back to a location. -/
def virtualAddress (width : Nat) (l : Loc) : Nat :=
  let stride := 2 ^ 28
  let slots := 2 ^ width / stride - 1
  ((l.block % slots + 1) * stride + l.off) % 2 ^ width

abbrev M := StateT Heap (Except Stop)

def stuck {α : Type} (why : String) : M α := throw (.stuck why)

/-- Spend one step of fuel. -/
def tick : M Unit := do
  let h ← get
  match h.fuel with
  | 0 => throw .outOfFuel
  | n + 1 => set { h with fuel := n }

structure Frame where
  names : List (String × Binding) := []
  /-- The type arguments of the function running. -/
  types : List (String × Kernel.Ty) := []
  /-- The type parameters they stand for, and the evidence for each one's
  bounds at its argument (`core.check.evidence`): what an associated type
  of one is, and which implementation a member call runs. -/
  params : List Kernel.TyParam := []
  evidence : List (String × List Kernel.Ev) := []

/-- A type as it is at run time: its type parameters replaced by the
frame's arguments and its associated types normalized, by the evidence the
frame carries (`core.check.evidence`). -/
def close (P : Kernel.Program) (fr : Frame) (T : Kernel.Ty) : Kernel.Ty :=
  normTy P (P.substTyEv fr.types [] fr.evidence fr.params T)

/-- Evidence as it is at run time: the frame's type parameters replaced,
each bound of one becoming the frame's evidence for it. -/
def closeEv (P : Kernel.Program) (fr : Frame) (e : Kernel.Ev) : Kernel.Ev :=
  (P.substEv fr.types [] fr.evidence fr.params e).getD e

/-- The frame a function runs in at type arguments and the evidence for
its bounds there. -/
def frameAt (sig : FnSig KTm KTy) (types : List Kernel.Ty) (evs : List Kernel.Ev) : Frame :=
  { types := (sig.typeParams.map TyParam.name).zip types, params := sig.typeParams,
    evidence := evidenceFor sig.typeParams evs }

/-- The type parameters a trait value's binders stand for once opened at
`names`, with their bounds (`core.any.dyn`). -/
def binderParams (names : List String) (bs : List (List (String × List Kernel.Ty × List (String × Kernel.Ty)) × BinderMarks)) : List Kernel.TyParam :=
  (names.zip bs).map fun (x, (bounds, _)) =>
    { name := x, bounds := bounds.map fun (I, args, bindings) => { trait := I, args, bindings } }

/-- A const argument as the number it is at run time. -/
def constValue (fr : Frame) (n : Len) : M Nat :=
  match n.subst fr.types with
  | .lit n => pure n
  | .param a => stuck s!"no value of the const parameter {a}"

/-- The number of cells of a value P of a sized type. -/
partial def size (P : Kernel.Program) : Kernel.Ty → Except Stop Nat
  -- the address of a slice or text comes with its length
  | .static (.slice _) | .static .str => pure 2
  | .int .. | .bool | .char | .float _ | .ptr _ | .static _ | .fnPtr .. | .externFn .. => pure 1
  | .array T (Len.lit n) => return n * (← size P T)
  | .tuple Ts .. => Ts.foldlM (fun n T => return n + (← size P T)) 0
  | .never | .logical .. => pure 0
  -- One cell for the witnesses, then the body (`core.any.dyn`). The body
  -- meets `gen.any.layout`, so its size does not depend on the witnesses and
  -- is computed with the binders left abstract: a binder held inline in it
  -- has no layout and is stuck.
  | .any _ _ (.logical ..) => pure 0
  | .any _ _ body => return 1 + (← size P body)
  | T@(.named n _ _ _) => do
    if let some vs := variantsOf P T then
      let sizes ← vs.mapM fun v => v.2.foldlM (fun n T => return n + (← size P T)) 0
      return 1 + sizes.foldl max 0
    match storedOf P T with
    | some fs => fs.foldlM (fun n f => return n + (← size P f.2)) 0
    | none => throw (.stuck s!"no layout for {n}")
  | _ => throw (.stuck "no layout for an unsized, abstract or parameter type")

def sizeM (P : Kernel.Program) (T : Kernel.Ty) : M Nat := liftM (size P T)

/-- The offset and type of a component P of a struct or tuple value. -/
def component (P : Kernel.Program) (T : Kernel.Ty) (f : String) : M (Nat × Kernel.Ty) := do
  let some fs := storedOf P T | stuck "a field of a value P that is not a struct"
  let rec go : List (String × Kernel.Ty) → Nat → M (Nat × Kernel.Ty)
    | [], _ => stuck s!"no field {f}"
    | (g, U) :: rest, off =>
      if g == f then pure (off, U) else do go rest (off + (← sizeM P U))
  go fs 0

def readCells (l : Loc) (n : Nat) : M (List Cell) := do
  let h ← get
  let some (some b) := h.blocks[l.block]? | stuck "a freed or unallocated block"
  if l.off + n > b.size then stuck "a read P outside its block"
  -- An empty cell may be read as part of a value: the cells past a
  -- variant's payload are empty. A step that needs a cell's value (an
  -- operand of a primitive, a branch, a tag, a pointer) is stuck on it.
  pure ((List.range n).map fun i => b[l.off + i]!)

def writeCells (l : Loc) (cs : List Cell) : M Unit := do
  let h ← get
  let some (some b) := h.blocks[l.block]? | stuck "a freed or unallocated block"
  if l.off + cs.length > b.size then stuck "a write P outside its block"
  let b := cs.zipIdx.foldl (fun b (c, i) => b.set! (l.off + i) c) b
  set { h with blocks := h.blocks.set! l.block (some b) }

def alloc (cs : List Cell) : M Loc := do
  let h ← get
  set { h with blocks := h.blocks.push (some cs.toArray) }
  pure ⟨h.blocks.size, 0⟩

def free (l : Loc) : M Unit := do
  let h ← get
  match h.blocks[l.block]? with
  | some (some _) => set { h with blocks := h.blocks.set! l.block none }
  | _ => stuck "a free of a freed block"

/-! ## The machine's memory (RFC 0082)

The byte size and alignment of a type, by the backends' rule
(`CoreSpec.Layout`) at the program's target, for the memory operations'
bounds and alignment. -/

def bytesOf (P : Kernel.Program) (t : Kernel.Ty) : Except Stop (Nat × Nat) :=
  Storage.bytesOf P t |>.mapError Stop.stuck

def bytesTuple (P : Kernel.Program) (ts : List Kernel.Ty) : Except Stop (Nat × Nat) :=
  Storage.bytesTuple P ts |>.mapError Stop.stuck

/-- How a value of an enum without a declared tag says which variant it is. -/
def enumTag (P : Kernel.Program) (vs : List (String × List Kernel.Ty)) : Except Stop SpareValues.Tag :=
  (·.tag) <$> Storage.enumOf P vs |>.mapError Stop.stuck

abbrev alignUp := Storage.alignUp

def bytesM (P : Kernel.Program) (T : Kernel.Ty) : M (Nat × Nat) := liftM (bytesOf P T)

/-- `n` values of `T` from byte `l.off` of a block the environment gave:
the block is live, and the run is inside it. Actual accesses also require alignment for `T`
(`mach.model`'s faults). The byte size of one value. -/
def machineRange (P : Kernel.Program) (T : Kernel.Ty) (l : Loc) (n : Nat)
    (access := true) : M Nat := do
  let h ← get
  if h.cells.contains (l, T) then
    if n > 1 then stuck "a memory operation outside its cell"
    let some (some _) := h.blocks[l.block]? | stuck "a memory operation on a cell that is gone"
    return (← bytesM P T).1
  let some al := h.machine.lookup l.block | stuck "a memory operation on memory the environment did not give"
  let some (some b) := h.blocks[l.block]? | stuck "a memory operation on a retired block"
  let (size, align) ← bytesM P T
  if l.off + n * size > b.size then stuck "a memory operation outside its block"
  if access && (l.off % align != 0 || al % align != 0) then stuck "a memory operation at a misaligned address"
  pure size

/-- The cells hold a value of `T` (`decode` succeeds): each scalar of the
right kind, each enum's tag in range, then that variant's payload. -/
partial def decodes (P : Kernel.Program) : Kernel.Ty → List Cell → Except Stop (Bool × List Cell)
  | .int .., .int _ :: rest | .float _, .int _ :: rest | .bool, .bool _ :: rest
  | .char, .char _ :: rest | .ptr _, .ptr .. :: rest => pure (true, rest)
  | .static (.slice _), .ptr .. :: .int _ :: rest | .static .str, .ptr .. :: .int _ :: rest => pure (true, rest)
  | .static _, .ptr .. :: rest => pure (true, rest)
  | .fnPtr .., .fn .. :: rest | .externFn .., .fn .. :: rest => pure (true, rest)
  | .never, _ => pure (false, [])
  | .logical .., cs => pure (true, cs)
  | .array T (Len.lit n), cs => do
    let mut rest := cs
    for _ in [0:n] do
      let (ok, r) ← decodes P T rest
      if !ok then return (false, [])
      rest := r
    pure (true, rest)
  | T@(.tuple ..), cs | T@(.named ..), cs => do
    if let some vs := variantsOf P T then
      let n ← size P T
      let .tag i :: payload := cs | return (false, [])
      let some (_, us) := vs[i]? | return (false, [])
      let mut rest := payload
      for U in us do
        let (ok, r) ← decodes P U rest
        if !ok then return (false, [])
        rest := r
      return (true, cs.drop n)
    let some fs := storedOf P T | throw (.stuck "no layout for a type")
    let mut rest := cs
    for (_, U) in fs do
      let (ok, r) ← decodes P U rest
      if !ok then return (false, [])
      rest := r
    pure (true, rest)
  | _, _ => pure (false, [])

/-- Translate between least-significant-first digits and target order.
Floats are already held as their bit pattern, including the NaN payload. -/
def nativeDigits (P : Kernel.Program) (bs : List Int) : List Int :=
  if P.bigEndian then bs.reverse else bs

/-- Consume exactly one value's cells. Writers never fill padding: only
types without gaps have IntoBytes. The outer size check enforces this even
for a one-field record with trailing alignment. -/
partial def writeDigits (P : Kernel.Program) (T : Kernel.Ty) (cs : List Cell) :
    Except Stop (List Int × List Cell) := do
  let scalar (w : Nat) (v : Int) (rest : List Cell) :=
    (nativeDigits P (Prim.toLeBytes w v), rest)
  let fields (ts : List Kernel.Ty) : Except Stop (List Int × List Cell) := do
    let mut rest := cs
    let mut out := #[]
    for t in ts do
      let (bs, tail) ← writeDigits P t rest
      out := out ++ bs.toArray
      rest := tail
    return (out.toList, rest)
  match T, cs with
  | .int w .., .int v :: rest | .float w, .int v :: rest => return scalar w v rest
  | .bool, .bool v :: rest => return ([if v then 1 else 0], rest)
  | .char, .char v :: rest => return scalar 32 v rest
  | .logical .., _ => return ([], cs)
  | .array t (.lit n), _ => fields (List.replicate n t)
  | .tuple ts .., _ => fields ts
  | .named name .., _ =>
    if let some fs := fieldsOf P T then return ← fields (fs.map (·.2))
    let some decl := P.enums.find? (·.name == name) | throw (.stuck "no byte writer for the type")
    let some (.int w ..) := decl.tag | throw (.stuck "no declared tag")
    let .tag i :: _ := cs | throw (.stuck "no variant")
    let some v := decl.tagValues[i]? | throw (.stuck "no stored tag for the variant")
    if decl.variants.any (fun v => !v.2.isEmpty) then throw (.stuck "enum writer with a payload")
    return scalar w v (cs.drop (← size P T))
  | _, _ => throw (.stuck "invalid source for transmute")

/-- Read one target value out of the source bytes. Record and variant
fields are aligned relative to their containing record. Unused portions
of an enum occupy empty cells, independent of the input's padding. -/
partial def readDigits (P : Kernel.Program) (T : Kernel.Ty) (bs : Array Int) (start : Nat) :
    Except Stop (List Cell) := do
  let number (width : Nat) (signed := false) : Int :=
    Prim.fromLeBytes width signed (nativeDigits P (bs.extract start (start + width / 8)).toList)
  let fields (ts : List Kernel.Ty) (base : Nat) : Except Stop (List Cell) := do
    let mut pos := 0
    let mut out := #[]
    for t in ts do
      let (width, align) ← bytesOf P t
      pos := alignUp pos align
      out := out ++ (← readDigits P t bs (base + pos)).toArray
      pos := pos + width
    return out.toList
  match T with
  | .int w s _ => return [.int (number w s)]
  | .float w => return [.int (number w)]
  | .bool =>
    let v := number 8
    if v > 1 then throw (.stuck "invalid boolean representation")
    return [.bool (v == 1)]
  | .char =>
    let c := (number 32).toNat
    unless c < 0xD800 ∨ (0xDFFF < c ∧ c < 0x110000) do
      throw (.stuck "invalid character representation")
    return [.char c]
  | .logical .. => return []
  | .array t (.lit n) => fields (List.replicate n t) start
  | .tuple ts .. => fields ts start
  | .named name .. =>
    if let some fs := fieldsOf P T then return ← fields (fs.map (·.2)) start
    let some decl := P.enums.find? (·.name == name) | throw (.stuck "no byte reader for the type")
    let some (.int w ..) := decl.tag | throw (.stuck "no declared tag")
    let i := decl.tagValues.idxOf (number w).toNat
    let some vs := variantsOf P T | throw (.stuck "no variant layouts")
    let some (_, ts) := vs[i]? | throw (.stuck "invalid tag representation")
    let layouts ← vs.mapM fun v => bytesTuple P v.2
    let align := layouts.foldl (fun a l => max a l.2) 1
    let payload ← fields ts (start + alignUp (w / 8) align)
    return .tag i :: (payload ++ List.replicate ((← size P T) - 1 - payload.length) .empty)
  | _ => throw (.stuck "invalid target for transmute")

def transmute (P : Kernel.Program) (A B : Kernel.Ty) (cs : List Cell) : Except Stop (List Cell) := do
  let (n, _) ← bytesOf P A
  if n != (← bytesOf P B).1 then throw (.stuck "transmute requires equal byte lengths")
  let (bs, extra) ← writeDigits P A cs
  if !extra.isEmpty || bs.length != n then throw (.stuck "incomplete source representation")
  readDigits P B bs.toArray 0

/-- Read only one byte that the common-range check selected. The
    source has a logical variant index, so follow the active payload
    and its declared offsets. Never interpret a padding cell. A word
    observation may name a pointer only at its exact starting offset. -/
partial def commonDigit (P : Kernel.Program) (t : Kernel.Ty) (cs : List Cell)
    (off : Nat) (word : Option Nat) : Except Stop Int := do
  let missing := Stop.stuck "not a common byte"
  let number (w : Nat) (v : Int) : Except Stop Int :=
    ((nativeDigits P (Prim.toLeBytes w v))[off]?).elim (.error missing) .ok
  let fields (ts : List Kernel.Ty) (cells : List Cell) : Except Stop Int := do
    let mut start := 0
    let mut rest := cells
    for ty in ts do
      let (n, a) ← bytesOf P ty
      start := alignUp start a
      if start ≤ off && off < start + n then
        return ← commonDigit P ty rest (off - start) word
      rest := rest.drop (← size P ty)
      start := start + n
    throw missing
  match t with
  | .array e (.lit _) =>
    let (n, _) ← bytesOf P e
    if n == 0 then throw missing
    commonDigit P e (cs.drop (off / n * (← size P e))) (off % n) word
  | .ptr _ =>
    let .ptr b i :: _ := cs | throw missing
    if word != some off then throw missing
    number P.usize (virtualAddress P.usize ⟨b, i⟩)
  | .named name .. =>
    if let some fs := fieldsOf P t then return ← fields (fs.map (·.2)) cs
    let some d := P.enums.find? (·.name == name) | throw missing
    let .tag i :: tail := cs | throw missing
    let some vs := variantsOf P t | throw missing
    let some (_, payload) := vs[i]? | throw missing
    if d.union then return ← fields payload tail
    if let some (.int w ..) := d.tag then
      let some v := d.tagValues[i]? | throw missing
      return ← number w v
    if name == "foundation::option::Option" && word == some off then
      if payload.isEmpty then return 0
      return ← fields payload tail
    throw missing
  | _ =>
    let (bs, _) ← writeDigits P t cs
    bs[off]?.elim (.error missing) .ok

/-- The integer whose every byte is `b`, of `w` bits. -/
def repeatByte (b w : Nat) (signed : Bool) : Int :=
  let u := (List.range (w / 8)).foldl (fun v _ => v * 256 + b) 0
  if signed && u ≥ 2 ^ (w - 1) then (u : Int) - 2 ^ w else u

/-- The cells of a value of `T` whose every byte is `b`; a cell whose bytes
are no value of its kind is empty (`write_bytes`). -/
partial def filled (P : Kernel.Program) (b : Nat) : Kernel.Ty → Except Stop (List Cell)
  | .int w s _ => pure [.int (repeatByte b w s)]
  | .float w => pure [.int (repeatByte b w false)]
  | .bool => pure [if b == 0 then .bool false else if b == 1 then .bool true else .empty]
  | .char =>
    let c := (repeatByte b 32 false).toNat
    pure [if c < 0xD800 ∨ (0xDFFF < c ∧ c < 0x110000) then .char c else .empty]
  | .static (.slice _) | .static .str => pure [.empty, .empty]
  | .ptr _ | .static _ | .fnPtr .. | .externFn .. => pure [.empty]
  | .never | .logical .. => pure []
  | .array T (Len.lit n) => do
    let one ← filled P b T
    pure ((List.range n).flatMap fun _ => one)
  | T@(.tuple ..) | T@(.named ..) => do
    let n ← size P T
    if let some vs := variantsOf P T then
      let .named name .. := T | throw (.stuck "a tuple with variants")
      let some d := P.enums.find? (·.name == name) | throw (.stuck "an enum without a declaration")
      -- A declared tag is the stored integer, a cell holds its ordinal.
      -- Another enum says by a number which variant it is (`layout.enum`).
      let t ← match d.tag with
        | some (.int w ..) => pure (d.tagValues.idxOf (repeatByte b w false).toNat)
        | _ =>
          if d.union then pure (repeatByte b 32 false).toNat else do
          let tag ← enumTag P vs
          pure <| match tag.place? with
            | some (_, bytes) => tag.read (repeatByte b (8 * bytes) false).toNat
            | none => (vs.findIdx? fun v => !v.2.contains .never).getD 0
      let some (_, us) := vs[t]? | return List.replicate n .empty
      let payload ← us.flatMapM (filled P b)
      return (.tag t :: payload ++ List.replicate (n - 1 - payload.length) .empty)
    let some fs := storedOf P T | throw (.stuck "no layout for a type")
    fs.flatMapM fun (_, U) => filled P b U
  | _ => throw (.stuck "no layout for an unsized, abstract or parameter type")

/-- The environment's allocator (RFC 0082 `env.birth`), by C symbol: the
functions of the C library that give and take back blocks.
`aligned_alloc(align, size)` gives a fresh block at a power-of-two `align`; `free(p)` retires the
block `p` starts. -/
def environment (g : String) (args : List (List Cell)) : M (Option (List Cell)) := do
  match g, args with
  | "aligned_alloc", [[.int al], [.int n]] =>
    if al ≤ 0 || n < 0 then stuck "aligned_alloc of a negative size or alignment"
    -- C gives blocks only at a power-of-two alignment.
    if al.toNat &&& (al.toNat - 1) != 0 then stuck "aligned_alloc at an alignment that is not a power of two"
    let l ← alloc (List.replicate n.toNat .empty)
    modify fun h => { h with machine := (l.block, al.toNat) :: h.machine }
    pure (some [.ptr l.block 0])
  | "free", [[.ptr blk off]] =>
    let h ← get
    if !(h.machine.any fun (b, al) => b == blk && al != 0) || h.entered.any (·.2 == blk) || off != 0 then
      stuck "free of a pointer the allocator did not give"
    if (h.blocks[blk]?.bind id).isNone then stuck "free of a retired block"
    free ⟨blk, off⟩
    pure (some [])
  | _, _ => pure none

def asNat : List Cell → M Nat
  | [.int v] => if v < 0 then stuck "a negative index" else pure v.toNat
  | _ => stuck "an index that is not an integer"

def constCells : Const → List Cell
  | .int v _ _ _ => [.int v]
  | .bool b => [.bool b]
  | .char c => [.char c]
  | .unit => []
  | .str s => s.toUTF8.toList.map fun b => .int b.toNat

/-- The type of the mem block that a step on a pointer to one takes or gives
(`mem.block.raw`). -/
def _root_.Proverb.CoreSpec.FnSig.blockType? (sig : FnSig KTm KTy) : MemOp → Option Kernel.Ty
  | .inlineBytes => match sig.params with
    | (_, _, .ptr T) :: _ => some T
    | _ => none
  | .inlineBlock => match sig.ret with
    | .owned (.tuple ts _) => ts.findSome? fun | .ptr T => some T | _ => none
    | _ => none
  | _ => none

/-- A function is run only if it is declared with a body to run; any other
callee (a share rule, an erased function, a step of a permission record) is
erased. -/
def runtimeSig (P : Kernel.Program) (g : String) : Option (FnSig KTm KTy) :=
  match P.fnSig g with
  | some s => if s.erased then none else some s
  | none => none

/-- The function, type arguments and evidence for its bounds a call P
target names in a frame; none for an erased function. A member call runs
the implementation its receiver's evidence names (`core.check.evidence`):
nothing is selected at run time. -/
def resolve (P : Kernel.Program) (fr : Frame) (f : Target KTm KTy) :
    M (Option (String × List Kernel.Ty × List Kernel.Ev)) := do
  let types := f.types.map (close P fr)
  let evs := f.evidence.map (closeEv P fr)
  match f.callee with
  | .fn g => pure ((runtimeSig P g).map fun _ => (g, types, evs))
  | .member I args m _ =>
    match args.map (close P fr), evs with
    | recv :: rest, e :: _ =>
      -- The implementation's function takes its parameters first, and the
      -- evidence for its bounds; a member it names no function for is the
      -- trait's default, which takes the receiver and the trait's
      -- arguments first, `Self: I` by `e` (`core.check.trait`).
      let .impl name ps _ reqs := e | stuck "a member call P whose receiver's evidence names no implementation"
      let some i := P.implNamed name | stuck s!"no implementation {name}"
      let some t := P.traits.find? (·.name == I) | stuck s!"no trait {I}"
      match i.members.lookup m with
      | some g => pure ((runtimeSig P g).map fun _ => (g, ps.map (normTy P) ++ types, reqs ++ t.ownEv m evs))
      | none =>
        let some g := t.defaults.lookup m | stuck "a member its implementation does not name"
        pure ((runtimeSig P g).map fun _ => (g, recv :: rest ++ types, evs))
    | [], _ => stuck "a member call P with no receiver"
    | _, [] => stuck "a member call P without its receiver's evidence"

/-- The cells of a primitive operation's result; its abort, or its
undefined behaviour. -/
def ofPrim : Prim.Result → M (List Cell)
  | .int v => pure [.int v]
  | .bool b => pure [.bool b]
  | .abort => throw .abort
  | .undefined why => stuck why

/-- The function of the `Drop` implementation of a struct or enum type that
is `Discard`, with the type's arguments and the evidence for its bounds: what
the type carries for those they share, and for a `Drop` that only the
function asks of an argument, that the argument is `Discard`
(`values.drop.discard`). -/
def dropFnOf (P : Kernel.Program) : Kernel.Ty → Option (String × List Kernel.Ty × List Kernel.Ev)
  | .named n ts _ es => do
    let (f, ps) ← ((P.structs.find? (·.name == n)).bind fun d => d.drop.map (·, d.typeParams)) <|>
      ((P.enums.find? (·.name == n)).bind fun d => d.drop.map (·, d.typeParams))
    let sig ← P.fns.lookup f
    let own := evidenceFor ps es
    let evs := (sig.typeParams.zip ts).flatMap fun (q, T) =>
      let held := (own.lookup q.name).getD []
      held ++ (q.bounds.drop held.length).map fun _ => .impl Kernel.discardImplName [T] [] []
    pure (f, ts, evs)
  | _ => none

/-- A slice's descriptor is not part of its byte representation. -/
def extent (T : Kernel.Ty) (len : Option Nat) : Kernel.Ty :=
  match T, len with
  | .slice t, some n => .array t (.lit n)
  | .str, some n => .array (.int 8 false false) (.lit n)
  | _, _ => T

def Binding.object : Binding → M (Kernel.Ty × Option Nat)
  | .at _ t n | .view _ t n => pure (t, n)
  | .parts .. => stuck "projection of a tuple of places"

/-- Projecting an element uses a cell stride in ordinary memory and a
byte stride through a view. Keep the enclosing source, even for a range
that starts partway through one of its elements. -/
def Binding.index (P : Kernel.Program) (obj : Binding) (i : Nat) (elem ty : Kernel.Ty)
    (len : Option Nat) : M Binding := do
  match obj with
  | .at l .. => return .at ⟨l.block, l.off + i * (← sizeM P elem)⟩ ty len
  | .view v .. => return .view {v with off := v.off + i * (← bytesM P elem).1} ty len
  | .parts .. => stuck "an index in a tuple of places"

/-- Nested views retain a single origin. Reading or writing a view
never installs a new block, and changes of the source are visible at
the next access. -/
def borrowView (P : Kernel.Program) (src : Binding) (target : Kernel.Ty) : M Binding := do
  let (T, len) ← src.object
  let whole := extent T len
  let (n, _) ← bytesM P whole
  let origin ← match src with
    | .at l .. => pure ({root := l, source := whole, off := 0} : BytePlace)
    | .view v .. => pure v
    | .parts .. => stuck "a view of a tuple of places"
  let count ← match target with
    | .slice t => do
      let (stride, _) ← bytesM P t
      if stride == 0 || n % stride != 0 then stuck "invalid slice extent for view"
      pure (some (n / stride))
    | .str => pure (some n)
    | _ => do
      if n != (← bytesM P target).1 then stuck "unequal byte extents for view"
      pure none
  return .view origin target count

/-- A transparent record around a descriptor carries the length of its
payload. Its proof and unit fields do not carry that length. -/
def payload (P : Kernel.Program) (T : Kernel.Ty) : Option (String × Kernel.Ty) := do
  let .named name .. := T | none
  let d ← P.structs.find? (·.name == name)
  (← fieldsOf P T)[← d.coerceField]?

def payloadLen (P : Kernel.Program) (T : Kernel.Ty) (f : String) (n : Option Nat) : Option Nat :=
  if n.isSome && (payload P T).any (·.1 == f) then n else none

/-- The positive part count of one element after substitution. A
record has one part, as does the marker for an array of length zero. A
union of one payload counts as that payload (`Protection.countFactors`).
No case requires consulting field visibility. -/
partial def partCount (P : Kernel.Program) (T : Kernel.Ty) : Except String Nat := do
  match T with
  | .array _ (.lit 0) => return 1
  | .array t (.lit (n+1)) => return (n+1) * (← partCount P t)
  | .array .. => throw "non-concrete structural array length"
  | _ =>
    if let some t := Kernel.Protection.unionPayload P T then partCount P t
    else if let some (_,t) := payload P T then partCount P t
    else return 1

/-- The element type of a descriptor inside its transparent records. -/
partial def elementOf (P : Kernel.Program) (T : Kernel.Ty) : Except String Kernel.Ty := do
  match T with
  | .slice t => return t
  | .str => return .int 8 false false
  | _ =>
    if let some (_,t) := payload P T then elementOf P t
    else throw "expected a structural descriptor"

/-- Use the count consequence of a checked loan (Protection.loan_count).
The extent of the slice stays the same, so elements with bytes are counted
by their sizes. Elements without bytes are counted by their parts. No
second search or change of visibility takes place during erasure. -/
def regroup (P : Kernel.Program) (T U : Kernel.Ty) : Except String (Option (Bool × Nat)) := do
  let t ← elementOf P T
  let u ← elementOf P U
  let (n, _) ← Kernel.Storage.bytesOf P t
  let (m, _) ← Kernel.Storage.bytesOf P u
  let (a, b) ← if n > 0 && m > 0 then pure (n, m) else pure (← partCount P t, ← partCount P u)
  if a == b then return none
  let some change := Kernel.Protection.countChange a b
    | throw "incompatible structural part counts"
  return some change

def borrowParts (P : Kernel.Program) (src : Binding) (U : Kernel.Ty) : M Binding := do
  let (T, len) ← src.object
  let mut n := len
  if let some k := len then
    let .ok ratio := regroup P T U | stuck "incompatible concrete parts"
    if let some (join, stride) := ratio then
      if !join && k % stride != 0 then stuck "an incomplete group"
      let m := if join then k * stride else k / stride
      if m ≥ 2 ^ P.usize then stuck "a slice length overflow"
      n := some m
  match src with
  | .at l .. => return .at l U n
  | .view v .. => return .view v U n
  | .parts .. => stuck "a tuple of places in coerce"

def viewField (P : Kernel.Program) (v : BytePlace) (T : Kernel.Ty) (f : String)
    (len : Option Nat) : M Binding := do
  if let some n := payloadLen P T f len then
    let some (_, U) := payload P T | stuck "missing payload"
    return .view v U (some n)
  let some fs := fieldsOf P T | stuck "a field of a non-record view"
  let mut pos := 0
  for (name, U) in fs do
    let (n, align) ← bytesM P U
    pos := alignUp pos align
    if name == f then return .view {v with off := v.off + pos} U none
    pos := pos + n
  stuck s!"no field {f}"

/-- The evaluator stores one cell per scalar. Convert at access time so
that live projections of the same place cannot keep stale copies. -/
def BytePlace.digits (P : Kernel.Program) (v : BytePlace) : M (List Int) := do
  let cells ← readCells v.root (← sizeM P v.source)
  let (bs, rest) ← liftM (writeDigits P v.source cells)
  unless rest.isEmpty && bs.length == (← bytesM P v.source).1 do
    stuck "incomplete view source"
  return bs

def readView (P : Kernel.Program) (v : BytePlace) (U : Kernel.Ty) : M (List Cell) := do
  let bs ← v.digits P
  if v.off + (← bytesM P U).1 > bs.length then stuck "view read outside its source"
  liftM (readDigits P U bs.toArray v.off)

def writeView (P : Kernel.Program) (v : BytePlace) (U : Kernel.Ty) (cs : List Cell) : M Unit := do
  let bs ← v.digits P
  let (part, rest) ← liftM (writeDigits P U cs)
  let stop := v.off + part.length
  unless rest.isEmpty && part.length == (← bytesM P U).1 && stop ≤ bs.length do
    stuck "invalid write through a view"
  let changed := (bs.take v.off ++ part ++ bs.drop stop).toArray
  writeCells v.root (← liftM (readDigits P v.source changed 0))
/-- Whether two scalars are the same: what `compareExchange` compares. -/
def sameCell : Cell → Cell → Bool
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .ptr a x, .ptr b y => a == b && x == y
  | _, _ => false

/-- What an atomic step leaves where `a` was, given `b` (`mach.atomic`): on
integers of the width and signedness `int`, or on booleans. -/
def atomicResult (op : AtomicOp) (int : Option (Nat × Bool)) (a b : Cell) : Option Cell :=
  match int, a, b with
  | some (w, s), .int a, .int b =>
    let arith (o : ArithOp) := match Prim.arith o .wrapping w s a b with
      | .int n => some (Cell.int n)
      | _ => none
    match op with
    | .add => arith .add
    | .sub => arith .sub
    | .and => arith .and
    | .or => arith .or
    | .xor => arith .xor
    | .min => some (.int (if a ≤ b then a else b))
    | .max => some (.int (if a ≤ b then b else a))
    | _ => none
  | none, .bool a, .bool b => match op with
    | .and => some (.bool (a && b))
    | .or => some (.bool (a || b))
    | .xor => some (.bool (a != b))
    | _ => none
  | _, _, _ => none

mutual

/-- The location a place P denotes, with its type (`core.dyn.steps`: an
element is the address plus the index times the element's size). -/
partial def place (P : Kernel.Program) (fr : Frame) : Place KTm KTy → M Binding
  | .loc x => match fr.names.lookup x with
    | some b => pure b
    | none => stuck s!"{x} is not bound"
  | .stat x => do
    match (← get).statics.lookup x with
    | some b => pure b
    | none => stuck s!"{x} is not a static"
  | .field p f => do
    match ← place P fr p with
    | .at l T len => do
      let (off, U) ← component P T f
      pure (.at ⟨l.block, l.off + off⟩ U (payloadLen P T f len))
    | .view v T len => viewField P v T f len
    | .parts bs _ =>
      match (componentOf f).bind (bs[·]?) with
      | some b => pure b
      | none => stuck s!"no component P {f}"
  | .elemAt .. => stuck "an index that is a term"
  | .elem p o _ => do
    let base ← place P fr p
    let (T, len) ← base.object
    let i ← asNat (← operand P fr o)
    let (U, n) ← match T, len with
      | .array U (.lit n), _ => pure (U, n)
      | .slice U, some n => pure (U, n)
      | .str, some n => pure (.int 8 false false, n)
      | _, _ => stuck "an element of a value P that is not an array"
    if i ≥ n then stuck "an element out of bounds"
    base.index P i U U none
  | .fixed p n _ => do
    let base ← place P fr p
    let (.slice U, some len) ← base.object | stuck "an array loan requires a slice"
    let width ← constValue fr n
    if len != width then stuck "the slice does not have the requested width"
    base.index P 0 U (.array U (.lit width)) none
  | .range p lo hi _ => do
    let base ← place P fr p
    let (T, len) ← base.object
    let a ← asNat (← operand P fr lo)
    let b ← asNat (← operand P fr hi)
    let (U, n, slice) ← match T, len with
      | .array U (.lit n), _ => pure (U, n, CTy.slice U)
      | .slice U, some n => pure (U, n, CTy.slice U)
      | .str, some n => pure (.int 8 false false, n, CTy.str)
      | _, _ => stuck "a range of a value P that is not an array"
    if a > b || b > n then stuck "a range out of bounds"
    base.index P a U slice (some (b - a))
  | .payload p v => do
    let base ← place P fr p
    let (T, _) ← base.object
    let some vs := variantsOf P T | stuck "a payload of a value P that is not an enum"
    let some us := vs.lookup v | stuck s!"no variant {v}"
    match base with
    | .at l .. => pure (.at ⟨l.block, l.off + 1⟩ (.tuple us) none)
    | .view origin .. =>
      let .named name .. := T | stuck "not an enum view"
      let some decl := P.enums.find? (·.name == name) | stuck "no enum layout"
      let some (.int w ..) := decl.tag | stuck "no tag type"
      let layouts ← liftM (vs.mapM fun entry => bytesTuple P entry.2)
      let align := layouts.foldl (fun a l => max a l.2) 1
      let off := origin.off + alignUp (w / 8) align
      pure (.view {origin with off} (.tuple us) none)
    | .parts .. => stuck "a payload of a tuple of places"
  | .anyPayload p => do
    let .at l T _ ← place P fr p | stuck "the payload of a tuple of places"
    let .any _ _ body := T | stuck "the payload of a value that is not a trait value"
    let [.types Cs _] ← readCells l 1 | stuck "a trait value with no witnesses"
    -- Logical witnesses are erased; the body at the type witnesses.
    pure (.at ⟨l.block, l.off + 1⟩ (body.instAny 0 Cs (fun _ t => t) (fun _ t => t)) none)

/-- `move p`, `copy p`: read P the cells at `p`. -/
partial def operand (P : Kernel.Program) (fr : Frame) : Operand KTm KTy → M (List Cell)
  | .copy p | .move p => do read P (← place P fr p)
  | .const c => pure (constCells c)
  | .param n => return [.int (← constValue fr (.param n))]
  | .offsetOf record field => do
    let t := close P fr record
    let some fs := fieldsOf P t | stuck "an offset outside a record"
    let (size, _) ← bytesM P t
    if size > P.maxSize then stuck "an offset in an oversized record"
    let mut pos := 0
    for (name, ty) in fs do
      let (bytes, align) ← bytesM P ty
      let start := alignUp pos align
      if name == field then return [.int start]
      pos := start + bytes
    stuck "no such record field"
  | .fnAddr g ts _ es => pure [.fn g (ts.map (close P fr)) (es.map (closeEv P fr))]
  | .staticAddr p => do
    let .at l _ len ← place P fr p | stuck "the address of a tuple of places"
    pure (.ptr l.block l.off :: (len.map fun n => .int n).toList)

partial def read (P : Kernel.Program) : Binding → M (List Cell)
  | .at l T _ => do readCells l (← sizeM P T)
  | .view v t n => readView P v (extent t n)
  | .parts bs _ => do return (← bs.mapM (read P)).flatten

partial def write (P : Kernel.Program) : Binding → List Cell → M Unit
  | .at l _ _, cs => writeCells l cs
  | .view v t n, cs => writeView P v (extent t n) cs
  | .parts bs _, cs => do
    let mut rest := cs
    for b in bs do
      let n ← match b with
        | .at _ T _ | .view _ T _ => sizeM P T
        | .parts .. => stuck "a tuple of places inside one"
      write P b (rest.take n)
      rest := rest.drop n

/-- The binding of a shared tuple of places of type `T`: one binding per
component, that of a proof having no parts. -/
partial def bindGroup (P : Kernel.Program) (T : Kernel.Ty) : Grouped KTm Binding → M Binding
  | .leaf b => pure b
  | .node parts _ => do
    if let some (A, B) := sidesOf P T then
      let [a, b] := parts | stuck "a `Merged` without its two sides"
      return .parts [← bindGroup P A a, ← bindGroup P B b] T
    let T@(.tuple Us _) := normTy P T | stuck "a tuple of places for a parameter not a tuple"
    let mut parts := parts
    let mut out := []
    for U in Us do
      if U.isLogical then
        out := out ++ [.parts [] U]
      else
        let g :: rest := parts | stuck "invalid shared tuple shape"
        parts := rest
        out := out ++ [← bindGroup P U g]
    pure (.parts out T)

/-- The binding of a parameter for an argument (`core.dyn.steps`, a call):
a `val` parameter is a fresh block holding the value; `&` and `&mut` bind
to the argument place's location. -/
partial def bindArg (P : Kernel.Program) (fr : Frame) (T : Kernel.Ty) : Arg KTm KTy → M Binding
  | .val o => do
    let cs ← operand P fr o
    let l ← alloc cs
    pure (.at l T none)
  | .memAt .. => stuck "an operand with an address, which only an instruction takes"
  | .part .. | .addr .. => stuck "an argument that only an instruction takes"
  | .shr p | .mut p | .mem _ p => place P fr p
  | .group ps shape proofs => do
    let some g := groupPlaces shape proofs (← ps.mapM (place P fr))
      | stuck "invalid shared tuple shape"
    bindGroup P T g
  | .muts ps shape => do
    let some g := mutGroup shape (← ps.mapM (place P fr))
      | stuck "invalid shape of a tuple of places"
    bindGroup P T g
  | .shrs ps => do
    pure (.parts (← ps.mapM (place P fr)) T)

/-- A primitive operation on its operands' cells, giving a value P of type
`R` (`core.check.prim`, `CoreSpec.Prim`). -/
partial def prim (i : Intrinsic) (R : Kernel.Ty) (ins : List Kernel.Ty) (operands : List (List Cell)) :
    M (List Cell) := do
  -- The total operations on bits and bytes, by the operand's type.
  match i, ins, operands with
  -- Float cells carry the unsigned encoding, including every NaN payload.
  | .charFrom, [_], [[.int n]] => return [.char n.toNat]
  | .charCode, [_], [[.char n]] => return [.int n]
  | .floatBits, [_], [[.int bits]] => return [.int bits]
  | .bits op, .int w s _ :: _, [.int a] :: rest =>
    let n := match rest with | [[.int n]] => n | _ => 0
    return [.int (Prim.bitsOp op w s a n)]
  | .bytes .toLe, [.int w _ _], [[.int a]] => return (Prim.toLeBytes w a).map .int
  | .bytes .toBe, [.int w _ _], [[.int a]] => return (Prim.toLeBytes w a).reverse.map .int
  | .bytes .fromLe, _, [bs] | .bytes .fromBe, _, [bs] =>
    let .int w s _ := R | stuck "bytes to a value that is not an integer"
    let bs ← bs.mapM fun | .int b => pure b | _ => stuck "a byte that is not an integer"
    let bs := if i == .bytes .fromBe then bs.reverse else bs
    return [.int (Prim.fromLeBytes w s bs)]
  | _, _, _ => pure ()
  -- An overflowing operation gives the pair of its wrapped result and its
  -- flag; `R` is the pair's type.
  let (R, overflowing) := match i, R with
    | .arith _ .overflowing, .tuple [v, _] .. | .neg .overflowing, .tuple [v, _] ..
    | .convert .overflowing, .tuple [v, _] .. => (v, true)
    | _, _ => (R, false)
  let one (flag : Bool) : M Prim.Result := match i, R, operands with
    | .arith op mode, .int w s _, [[.int a], [.int b]] => pure (Prim.arith op (mode.mode flag) w s a b)
    | .cmp op, _, [[.int a], [.int b]] => pure (.bool (Prim.cmp op a b))
    | .cmp op, _, [[.bool a], [.bool b]] =>
      pure (.bool (Prim.cmp op (if a then 1 else 0) (if b then 1 else 0)))
    | .cmp op, _, [[.char a], [.char b]] => pure (.bool (Prim.cmp op a b))
    | .not, .int w s _, [[.int a]] => pure (.int (Prim.not w s a))
    | .not, _, [[.bool a]] => pure (.bool !a)
    | .arith .and _, .bool, [[.bool a], [.bool b]] => pure (.bool (a && b))
    | .arith .or _, .bool, [[.bool a], [.bool b]] => pure (.bool (a || b))
    | .arith .xor _, .bool, [[.bool a], [.bool b]] => pure (.bool (a != b))
    | .neg mode, .int w s _, [[.int a]] => pure (Prim.neg (mode.mode flag) w s a)
    | .convert mode, .int w s _, [[.int a]] => pure (Prim.convert (mode.mode flag) w s a)
    | _, _, _ => stuck "a primitive operation on operands of another type"
  let value ← ofPrim (← one false)
  if overflowing then pure (value ++ (← ofPrim (← one true))) else pure value

/-- End the whole value at `b` (`core.ctx.drop`): nothing for a plain
type; the function of its `Drop` implementation, which ends what of the
value is left (`core.check.drop-def`); else the end of each field or
element, in order, and for an enum of the fields of the variant it holds. -/
partial def dropAt (P : Kernel.Program) (b : Binding) : M Unit := do
  let .at l T _ := b | stuck "a drop of a tuple of places"
  -- A zero-cell value may have its own destructor or contain one.
  if isPlain P T then return
  if let some (f, ts, es) := dropFnOf P T then
    -- what it borrows has no parts, so nothing is there to lend
    let lent := ((P.fns.lookup f).map (·.params.length - 1)).getD 0
    let _ ← callFn P f ts es (b :: List.replicate lent (.parts [] (.tuple [])))
    return
  -- `core.any.dyn`: the body at the witnesses its cell holds.
  if let .any _ _ body := T then
    let [.types Cs _] ← readCells l 1 | stuck "a trait value with no witnesses"
    dropAt P (.at ⟨l.block, l.off + 1⟩ (body.instAny 0 Cs (fun _ t => t) (fun _ t => t)) none)
    return
  if let .array U (.lit n) := T then
    let w ← sizeM P U
    for i in [0:n] do
      dropAt P (.at ⟨l.block, l.off + i * w⟩ U none)
    return
  if let some fs := storedOf P T then
    for (f, _) in fs do
      let (off, U) ← component P T f
      dropAt P (.at ⟨l.block, l.off + off⟩ U none)
    return
  let some vs := variantsOf P T | stuck "a drop of a value of this type"
  let [.tag i] ← readCells l 1 | stuck "a drop of an enum with no tag"
  let some (_, us) := vs[i]? | stuck "a tag out of range"
  let mut off := 1
  for U in us do
    dropAt P (.at ⟨l.block, l.off + off⟩ U none)
    off := off + (← sizeM P U)

/-- A memory operation (RFC 0082 `mach.model`) at `T`. A `take` reads as
a `load` does: what it clears is the ghost record, which does not run. `block`
is the mem block's type, for the steps on a pointer to one. -/
partial def memOp (P : Kernel.Program) (op : MemOp) (types : List Kernel.Ty) (args : List Binding)
    (block : Option Kernel.Ty := none) : M Flow := do
  -- The runtime projection has no receipt. The zero byte range is
  -- aligned for every type and cannot supply storage for any byte.
  if op == .freshEmpty then
    let l ← alloc []
    modify fun h => { h with machine := (l.block, 0) :: h.machine }
    return .ret [.ptr l.block 0]
  if op == .reserveSystem then
    let [size, align] := args | stuck "invalid System allocation"
    let n ← asNat (← read P size)
    let a ← asNat (← read P align)
    if a == 0 || a &&& (a - 1) != 0 then stuck "invalid System alignment"
    let al := max a (P.usize / 8)
    let rounded := (n + al - 1) / al * al
    -- Option has a tag and one payload cell after erasure.
    if n == 0 || rounded >= 2 ^ (P.usize - 1) || n > 8 * 2 ^ 20 then
      return .ret [.tag 1, .empty]
    let l ← alloc (List.replicate n .empty)
    modify fun h => { h with machine := (l.block, a) :: h.machine }
    return .ret [.tag 0, .ptr l.block 0]
  if op == .sliceBound then return .ret []
  if op matches .enterInline | .leaveInline then
    let .at l T _ :: _ := args | stuck "a mem block operation without its place"
    if op == .enterInline then
      if (← get).entered.any (·.1 == l) then stuck "a mem block entered twice"
      let (size, align) ← bytesM P T
      writeCells l (List.replicate (← sizeM P T) .empty)
      let b := (← alloc (List.replicate size .empty)).block
      modify fun h => { h with machine := (b, align) :: h.machine, entered := (l, b) :: h.entered }
      return .ret [.ptr b 0]
    let some (_, b) := (← get).entered.find? (·.1 == l) | stuck "a mem block left that was not entered"
    modify fun h => { h with entered := h.entered.filter (·.1 != l) }
    free ⟨b, 0⟩
    return .ret []
  -- What was written through one of the two is not there through the other:
  -- the claim that comes with each says nothing of its contents.
  if op matches .inlineBytes | .inlineBlock then
    let p :: _ := args | stuck "a mem block operation without its pointer"
    let [.ptr from_ 0] ← read P p | stuck "a mem block operation on a pointer into a block"
    let some align := (← get).machine.lookup from_ | stuck "a mem block operation on memory the environment did not give"
    let some (some old) := (← get).blocks[from_]? | stuck "a mem block operation on a retired block"
    let toBytes := op == .inlineBytes
    let known := (← get).views.findSome? fun (l, b) =>
      if toBytes then (if l == from_ then some b else none) else if b == from_ then some l else none
    if let some to := known then
      let some (some new) := (← get).blocks[to]? | stuck "a mem block operation on a retired block"
      writeCells ⟨to, 0⟩ (List.replicate new.size .empty)
      return .ret [.ptr to 0]
    let some T := block | stuck "a mem block operation without its block"
    let (size, _) ← bytesM P T
    if !toBytes && old.size != size then stuck "a mem block made from other than its bytes"
    let cells ← if toBytes then pure size else sizeM P T
    let to := (← alloc (List.replicate (max size cells) .empty)).block
    modify fun h => { h with machine := (to, align) :: h.machine
                             views := (if toBytes then (from_, to) else (to, from_)) :: h.views }
    return .ret [.ptr to 0]
  if op matches .staticMark | .staticStorage | .staticUnmark then
    let .at l _ _ :: _ := args | stuck "a step on a static mut without its place"
    let some (b, held) := (← get).mutStatics.lookup l | stuck "a step on a place that is no static mut"
    let mark (held : Bool) : M Unit := modify fun h =>
      { h with mutStatics := h.mutStatics.map fun s => if s.1 == l then (l, b, held) else s }
    if op == .staticMark then
      mark true
      return .ret [.bool !held]
    if !held then stuck "a step on a static mut that is not held"
    if op == .staticStorage then return .ret [.ptr b 0]
    mark false
    return .ret []
  if op == .returnSystem then
    let p :: _ := args | stuck "invalid System deallocation"
    let some _ ← environment "free" [← read P p] | stuck "invalid System pointer"
    return .ret []
  if let .sharedStatic x := op then
    let some b := (← get).statics.lookup x | stuck s!"no static {x}"
    return .retPlaces [b]
  if op == .ptrAddress && types.isEmpty then
    let [p] := args | stuck "a slice address query with the wrong arguments"
    let addr ← match p with
      | .at l .. => pure (virtualAddress P.usize l)
      | .view v .. => pure ((virtualAddress P.usize v.root + v.off) % 2 ^ P.usize)
      | .parts .. => stuck "a tuple of places as a byte slice"
    return .ret [.int addr]
  let T :: _ := types | stuck "a memory operation without its type"
  let ptrAt (b : Binding) : M Loc := do
    let [.ptr blk off] ← read P b | stuck "a memory operation on a value that is not a pointer"
    pure ⟨blk, off⟩
  if op == .zeroed then
    return .ret (← liftM (filled P 0 T))
  if op == .view || op == .viewMut then
    let [_, U] := types | stuck "a view without its target"
    let [src] := args | stuck "a view without its source"
    return .retPlaces [← borrowView P src U]
  if op == .coerce then
    let [src] := args | stuck "coerce without a source"
    return .ret (← read P src)
  if op == .coerceRef || op == .coerceMut then
    let [_, U] := types | stuck "coerce without a target"
    let [src] := args | stuck "coerce without a source"
    return .retPlaces [← borrowParts P src U]
  if op == .common then
    let [T, U] := types | stuck "common needs the union and the result type"
    let [src, index] := args | stuck "common needs a place and an offset"
    let o ← asNat (← read P index)
    let (n, _) ← liftM (bytesOf P U)
    if n > 0 && o + n > (← liftM (bytesOf P T)).1 then stuck "common read outside a union"
    let cs ← read P src
    let word := U matches .int _ false true
    let bs ← (List.range n).mapM fun i =>
      liftM (commonDigit P T cs (o + i) (if word then some i else none))
    return .ret (← liftM (readDigits P U bs.toArray 0))
  if op == .transmute then
    let (T, U) ← match types with
      | [U] => pure ((.slice (.int 8 false false) : Kernel.Ty), U)
      | [A, U] => pure (A, U)
      | _ => stuck "transmute without a target type"
    let [src] := args | stuck "transmute without a source"
    -- A slice's cells are the elements themselves, not its descriptor.
    if let .slice t := T then
      let (_, some n) ← src.object | stuck "a slice without a length"
      let cs ← match src with
        | .at l .. => do readCells l (n * (← sizeM P t))
        | _ => read P src
      return .ret (← liftM (transmute P (.array t (.lit n)) U cs))
    return .ret (← liftM (transmute P T U (← read P src)))
  -- A nullable pointer has two cells in Core, but one word after
  -- erasure. Keep the original block even when the tag sets high bits.
  -- The None case never receives the provenance of an allocation.
  if op matches .tagSet | .tagClear | .tagBits then
    let [p, n] := args | stuck "a tag operation needs a pointer and a word"
    let [.int word] ← read P n | stuck "invalid tag or mask"
    let w := word.toNat
    match ← read P p with
    | [.tag 0, .ptr b off] =>
      if op == .tagSet then return .ret [.tag 0, .ptr b (off + w)]
      let t := virtualAddress P.usize ⟨b, off⟩ &&& w
      if op == .tagBits then return .ret [.int t]
      return .ret [.tag 0, .ptr b (off - t)]
    | [.tag 1, .empty] =>
      if op != .tagSet then stuck "missing tag"
      return .ret [.tag 1, .int w]
    | [.tag 1, .int t] =>
      if op == .tagBits then return .ret [.int (t.toNat &&& w)]
      if op == .tagClear then return .ret [.tag 1, .empty]
      stuck "already tagged"
    | _ => stuck "invalid tagged pointer"
  if op == .ptrAddress then
    let [p] := args | stuck "an address query with the wrong arguments"
    return .ret [.int (virtualAddress P.usize (← ptrAt p))]
  if op == .staticGet then
    let [h] := args | stuck "a static's place with the wrong arguments"
    match ← read P h with
    | [.ptr blk off] => return .retPlaces [.at ⟨blk, off⟩ T none]
    | [.ptr blk off, .int n] => return .retPlaces [.at ⟨blk, off⟩ T (some n.toNat)]
    | _ => stuck "a handle that is not an address"
  if op matches .cellNew | .cellInto then
    let [v] := args | stuck "a value put into a cell or taken out without it"
    return .ret (← read P v)
  if op matches .cellGet | .cellGetMut then
    let .at l _ _ :: _ := args | stuck "a cell's content without its place"
    return .retPlaces [.at l T none]
  if op == .cellAt then
    let ([.at l _ _], [T]) := (args, types) | stuck "a cell's address without its place"
    modify fun h => if h.cells.contains (l, T) then h else { h with cells := (l, T) :: h.cells }
    return .ret [.ptr l.block l.off]
  if op == .ptrCast then
    let [p] := args | stuck "a pointer cast with the wrong arguments"
    let l ← ptrAt p
    return .ret [.ptr l.block l.off]
  -- The layout of `T` (`mach.value`): the machine's own, whatever the
  -- cells of a value are.
  if op == .sameType then
    let [a, b] := types | stuck "a type comparison needs two types"
    let some x := TypeKey.genc ktmKeys a | stuck "the first type has no key"
    let some y := TypeKey.genc ktmKeys b | stuck "the second type has no key"
    return .ret [.bool (x == y)]
  if op == .viewStride then
    let .slice elem := T | return .ret [.int 1]
    return .ret [.int (← bytesM P elem).1]
  if op matches .sizeOf | .alignOf then
    let [] := args | stuck "a layout query with arguments"
    -- The alignment of a slice is that of an element, even when
    -- the range is empty. Its descriptor may be aligned differently.
    let ofType := match op, T with
      | .alignOf, .slice e => e
      | .alignOf, .str => .int 8 false false
      | _, _ => T
    let (size, align) ← bytesM P ofType
    return .ret [.int (if op == .sizeOf then size else align)]
  let cells ← sizeM P T
  match op, args with
  | .load, [p] | .take, [p] => do
    let l ← ptrAt p
    let _ ← machineRange P T l 1
    let cs ← readCells l cells
    let (ok, _) ← liftM (decodes P T cs)
    if !ok then stuck "a load of memory that does not hold a value of its type"
    pure (.ret cs)
  | .store, [p, v] => do
    let l ← ptrAt p
    let _ ← machineRange P T l 1
    writeCells l (← read P v)
    pure (.ret [])
  | .copy, [s, d, n] | .move, [s, d, n] => do
    let ls ← ptrAt s
    let ld ← ptrAt d
    let n ← asNat (← read P n)
    let size ← machineRange P T ls n
    let _ ← machineRange P T ld n
    let len := n * size
    if op == .copy && ls.block == ld.block && len > 0 &&
        ls.off < ld.off + len && ld.off < ls.off + len then
      stuck "a copy between overlapping ranges"
    writeCells ld (← readCells ls len)
    pure (.ret [])
  | .writeBytes, [d, b, n] => do
    let ld ← ptrAt d
    let [.int byte] ← read P b | stuck "write_bytes of a value that is not a byte"
    let n ← asNat (← read P n)
    let size ← machineRange P T ld n
    let one ← liftM (filled P byte.toNat T)
    let one := one ++ List.replicate (size - one.length) .empty
    writeCells ld ((List.range n).flatMap fun _ => one)
    pure (.ret [])
  | .offset, [p, _, i] => do
    let l ← ptrAt p
    let n ← asNat (← read P i)
    let size ← machineRange P T l (n + 1) (access := false)
    pure (.ret [.ptr l.block (l.off + n * size)])
  | .via, [p, _] | .viaMut, [p, _] => do
    let l ← ptrAt p
    let _ ← machineRange P T l 1
    pure (.retPlaces [.at l T none])
  | _, _ => stuck "a memory operation with the wrong arguments"

/-- An atomic step (`mach.atomic`) at the type `T` of its place. One thread
runs, so a step is what it does alone, whatever its order. -/
partial def atomicOp (P : Kernel.Program) (op : AtomicOp) (args : List Binding) (ins : List Kernel.Ty) : M (List Cell) := do
  let orders := (ins.take op.own).drop (op.own - op.orders)
  unless orders.all fun | .named n .. => P.structs.any (fun d => d.name == n && d.order.isSome) | _ => false do
    stuck "an atomic step whose order is not one"
  if op == .fence then return []
  let p :: rest := args | stuck "an atomic step without its place"
  let some (.ptr T) := ins.head? | stuck "an atomic step without its place"
  unless T matches .int .. | .bool | .ptr _ do stuck "an atomic step on a value of this type"
  let [.ptr blk off] ← read P p | stuck "an atomic step on a value that is not a pointer"
  let l : Loc := ⟨blk, off⟩
  let _ ← machineRange P T l 1
  let old ← readCells l 1
  -- a `store` alone needs no value there
  if op != .store then
    let (ok, _) ← liftM (decodes P T old)
    if !ok then stuck "an atomic step on memory that does not hold a value of its type"
  let vs ← (rest.take op.values).mapM (read P)
  match op, old, vs with
  | .load, _, [] => return old
  | .store, _, [v] => writeCells l v; return []
  | .swap, _, [v] => writeCells l v; return old
  | .compareExchange, [a], [[e], v] =>
    if sameCell a e then writeCells l v
    return .bool (sameCell a e) :: old
  | _, [a], [[b]] =>
    let int := match T with | .int w s _ => some (w, s) | _ => none
    let some new := atomicResult op int a b | stuck "an atomic step on values of this type"
    writeCells l [new]
    return old
  | _, _, _ => stuck "an atomic step with the wrong arguments"

/-- Run a function at type arguments with its parameters bound. -/
partial def callFn (P : Kernel.Program) (g : String) (types : List Kernel.Ty) (evs : List Kernel.Ev)
    (args : List Binding) : M Flow := do
  tick
  let some sig := runtimeSig P g | stuck s!"{g} is not a runtime function"
  -- `drop<T>` (`core.ctx.drop`) ends a whole value.
  if sig.intrinsic == some .drop then
    let [b] := args | stuck "a drop of other than one value"
    dropAt P b
    return .ret []
  -- `abort` (RFC 0080 D24) stops the run.
  if sig.intrinsic == some .abort then throw .abort
  if let some (.mem op) := sig.intrinsic then
    return (← memOp P op types args (sig.blockType? op |>.map fun T =>
      Kernel.normTy P (P.substTyEv ((sig.typeParams.map (·.name)).zip types) [] [] sig.typeParams T)))
  if sig.cAbi && (P.bodies.lookup g).isNone then
    if let some cs ← environment g (← args.mapM (read P)) then return .ret cs
  if let some i := sig.intrinsic then
    let .owned R := sig.ret | stuck "a primitive operation that returns places"
    let ins := sig.params.map fun (_, _, t) => normTy P (t.subst ((sig.typeParams.map TyParam.name).zip types) id id)
    if let .atomic op := i then return .ret (← atomicOp P op args ins)
    return .ret (← prim i R ins (← args.mapM (read P)))
  let some body := P.bodyOf g | stuck s!"{g} has no body to run"
  let fr : Frame := { frameAt sig types evs with names := (sig.params.map Prod.fst).zip args }
  exec P fr body


/-- A call: its arguments bound in the caller's frame, then the callee run.
`none` for a call P of an erased function. -/
partial def call (P : Kernel.Program) (fr : Frame) (f : Target KTm KTy) (args : List (Arg KTm KTy)) :
    M (Option Flow) := do
  let some (g, types, evs) ← resolve P fr f | pure none
  let some sig := runtimeSig P g | pure none
  let callee := frameAt sig types evs
  let params := sig.params.map fun p => close P callee p.2.2
  if params.length != args.length then stuck "a call P with the wrong number of arguments"
  let bs ← (params.zip args).mapM fun (T, a) => bindArg P fr T a
  return some (← callFn P g types evs bs)

partial def value (P : Kernel.Program) (fr : Frame) : RVal KTm KTy → M (List Cell)
  | .term _ => pure []
  | .use o | .transport o _ _ => operand P fr o
  | .call f args _ _ _ => do
    match ← call P fr f args with
    | none => pure []
    | some (.ret cs) => pure cs
    | some _ => stuck "a call P that does not return a value"
  | .callPtr o args => do
    let [.fn g ts es] ← operand P fr o | stuck "a call P through a value P that is not a function"
    let some sig := runtimeSig P g | stuck s!"{g} is not a runtime function"
    let callee := frameAt sig ts es
    let params := sig.params.map fun p => close P callee p.2.2
    let bs ← (params.zip args).mapM fun (U, a) => bindArg P fr U a
    match ← callFn P g ts es bs with
    | .ret cs => pure cs
    | _ => stuck "a call P that does not return a value"
  | .struct ty fields _ => do
    let ty := close P fr ty
    let some fs := fieldsOf P ty | stuck "a struct value P of a type that is not a struct"
    let mut out := []
    for (f, U) in fs do
      if (← sizeM P U) == 0 then continue
      let some o := fields.lookup f | stuck s!"a struct value P without its field {f}"
      out := out ++ (← operand P fr o)
    pure out
  | .variant ty v fields _ => do
    let ty := close P fr ty
    let some vs := variantsOf P ty | stuck "a variant of a type that is not an enum"
    let some i := vs.findIdx? (·.1 == v) | stuck s!"no variant {v}"
    let payload := (← fields.mapM (operand P fr)).flatten
    let n ← sizeM P ty
    pure ((.tag i :: payload) ++ List.replicate (n - 1 - payload.length) .empty)
  | .tuple os .. | .array _ os => do return (← os.mapM (operand P fr)).flatten
  | .repeated o n => do
    let cs ← operand P fr o
    pure ((List.replicate (← constValue fr n) cs).flatten)
  -- the model's memory has blocks, and no virtual addresses
  | .addr _ | .addrOf _ | .ptr .. => stuck "an address"
  | .len p => do
    match ← place P fr p with
    | .at _ (.array _ (.lit n)) _ | .view _ (.array _ (.lit n)) _ => pure [.int n]
    | .at _ _ (some n) | .view _ _ (some n) => pure [.int n]
    | _ => stuck "the length of a value P that is not an array"
  | .replace p o => do
    let cs ← operand P fr o
    let b ← place P fr p
    let old ← read P b
    write P b cs
    pure old
  | .anyMk _ Cs _ es o => do
    -- `core.any.dyn`: the witness cell, then the body; logical witnesses erase.
    return .types (Cs.map (close P fr)) (es.map (closeEv P fr)) :: (← operand P fr o)

/-- Run a statement and the rest of its block. -/
partial def exec (P : Kernel.Program) (fr : Frame) : Stmt KTm KTy → M Flow
  | .var x T s => do
    let T := close P fr T
    let n ← sizeM P T
    let l ← alloc (List.replicate n .empty)
    exec P { fr with names := (x, .at l T none) :: fr.names } s
  | .assign p r s => do
    let b ← place P fr p
    let cs ← value P fr r
    -- A call P of an erased function has no cells to store.
    if !cs.isEmpty then write P b cs
    exec P fr s
  | .letE _ _ _ s | .bind _ _ s | .unpack _ s | .destruct _ s
  | .pack _ _ s | .select _ _ _ _ s | .address _ _ _ s => exec P fr s
  -- `clear p` (RFC 0032) ends a plain value: nothing to do at run time.
  | .clear _ s => exec P fr s
  | .release x _ s => exec P { fr with names := fr.names.filter (·.1 != x) } s
  | .endE x s => do
    match fr.names.lookup x with
    | some (.at l _ _) => if l.off == 0 then free l else pure ()
    | _ => pure ()
    exec P fr s
  | .hold x _ p _ s => do
    let b ← place P fr p
    exec P { fr with names := (x, b) :: fr.names } s
  | .holdCall x f args _ _ _ s => do
    match ← call P fr f args with
    | some (.retPlaces [b]) => exec P { fr with names := (x, b) :: fr.names } s
    | some (.retPlaces bs) =>
      exec P { fr with names := (x, .parts bs (.tuple [])) :: fr.names } s
    -- An erased accessor (`fn.erase`): each place has no cells.
    | none =>
      let .fn g := f.callee | stuck "an erased accessor of a trait"
      let some sig := P.fnSig g | stuck s!"no function {g}"
      let .places cs := sig.ret | stuck "an accessor that yields no place"
      let callee := frameAt sig (f.types.map (close P fr)) (f.evidence.map (closeEv P fr))
      let bs ← cs.mapM fun (_, T) => do
        let T := close P callee T
        if (← sizeM P T) != 0 then stuck "an erased accessor of a runtime place"
        pure (Binding.at (← alloc []) T none)
      let b := match bs with | [b] => b | _ => .parts bs (.tuple [])
      exec P { fr with names := (x, b) :: fr.names } s
    | _ => stuck "an accessor that yields no place"
  -- `core.check.enter`: calls `enter` on the held place and binds `v`, a new
  -- local of the result's type. `&` and `&mut` pass the same place.
  -- the registers of a block are locals like any others
  | .asm _ _ _ s | .endAsm _ s => exec P fr s
  | .labels ls rest => do
    let rec arrive (flow : Flow) : M Flow := do
      match flow with
      | .jump k =>
        match ls.find? (·.1.name == k) with
        | some l => do tick; arrive (← exec P fr l.2)
        | none => pure flow
      | _ => pure flow
    arrive (← exec P fr rest)
  -- the model runs no instruction
  | .branch .. | .goto .. => stuck "a jump of asm code"
  | .enter v f x args _ s => do
    let some (g, types, evs) ← resolve P fr f | stuck "enter names no function"
    let some sig := runtimeSig P g | stuck s!"{g} is not a runtime function"
    let .owned T := sig.ret | stuck "enter returns no value"
    let T := close P (frameAt sig types evs) T
    let l ← alloc (← value P fr (.call f (.shr (.loc x) :: args) [] [] []))
    exec P { fr with names := (v, .at l T none) :: fr.names } s
  -- `core.any.dyn`: the opened type names are bound to the witnesses in the
  -- frame, as a call binds its type arguments; `pack` has no effect.
  -- `core.any.held`: opening a logical trait value has no run-time effect.
  | .openAny _ (.any _ _ (.logical ..)) _ _ body => exec P fr body
  | .openAny p _ names _ body => do
    let .at l (.any bs _ _) _ ← place P fr p | stuck "an open of a value that is not a trait value"
    let [.types Cs es] ← readCells l 1 | stuck "a trait value with no witnesses"
    if Cs.length != names.length then stuck "an open with the wrong number of names"
    let ps := binderParams names bs
    exec P { fr with types := names.zip Cs ++ fr.types, params := ps ++ fr.params
                     evidence := evidenceFor ps es ++ fr.evidence } body
  | .case o _ arms => do
    match o, ← operand P fr o with
    | _, [.bool b] =>
      let some (_, _, s) := arms.find? (·.1 == toString b) | stuck "no arm for a bool"
      exec P fr s
    | .copy p, .tag i :: cs | .move p, .tag i :: cs => do
      let (T, _) ← (← place P fr p).object
      let some vs := variantsOf P T | stuck "a case on a value P that is not an enum"
      let some (v, us) := vs[i]? | stuck "a tag out of range"
      let some (_, xs, s) := arms.find? (·.1 == v) | stuck s!"no arm for {v}"
      let mut names := fr.names
      let mut rest := cs
      for (x, U) in (xs.getD []).zip us do
        let n ← sizeM P U
        let l ← alloc (rest.take n)
        rest := rest.drop n
        names := (x, .at l U none) :: names
      exec P { fr with names := names } s
    | _, _ => stuck "a case on a value P that is not a tag or a bool"
  -- `select o as V(x..)` by value: the payload's components become the
  -- binders' locals, as in a `case` arm.
  | .selectVal o v _ _ xs s => do
    match o, ← operand P fr o with
    | .copy p, .tag i :: cs | .move p, .tag i :: cs => do
      let .at _ T _ ← place P fr p | stuck "a select of a tuple of places"
      let some vs := variantsOf P T | stuck "a select of a value that is not a union"
      -- the checker proved the variant: the interpreter, which keeps the
      -- tag, confirms it
      let some (w, us) := vs[i]? | stuck "a tag out of range"
      if w != v then stuck s!"a select of {v} on a value of {w}"
      let mut names := fr.names
      let mut rest := cs
      for (x, U) in xs.zip us do
        let n ← sizeM P U
        let l ← alloc (rest.take n)
        rest := rest.drop n
        names := (x, .at l U none) :: names
      exec P { fr with names := names } s
    | _, _ => stuck "a select of a value that is not a place"
  | .casePlace _ p _ arms => do
    let base ← place P fr p
    let (T, _) ← base.object
    let tag ← match base with
      | .at l .. => readCells l 1
      | _ => do pure ((← read P base).take 1)
    let name ← match T, tag with
      | .bool, [.bool b] => pure (toString b)
      | _, [.tag i] => do
        let some vs := variantsOf P T | stuck "a case on a value P that is not an enum"
        let some (v, _) := vs[i]? | stuck "a tag out of range"
        pure v
      | _, _ => stuck "a case on a value P that is not a tag or a bool"
    let some (_, s) := arms.find? (·.1 == name) | stuck s!"no arm for {name}"
    exec P fr s
  | .join j _ _ body rest => do
    match ← exec P fr rest with
    | .jump k => if k == j then exec P fr body else pure (.jump k)
    | flow => pure flow
  | .jump j _ => pure (.jump j)
  | .loop l _ _ _ _ _ body rest => do
    let rec iterate : M Flow := do
      tick
      match ← exec P fr body with
      | .cont k => if k == l then iterate else pure (.cont k)
      | .brk k => if k == l then exec P fr rest else pure (.brk k)
      | flow => pure flow
    iterate
  | .continue l _ => pure (.cont l)
  | .break l _ => pure (.brk l)
  | .ret o _ => do return .ret (← operand P fr o)
  | .retPlaces ps _ => do return .retPlaces (← ps.mapM (place P fr))
  -- Unreachable: its proof of `False` says the run never gets here.
  | .absurd _ => stuck "an absurd statement reached"

end

/-- How the run of a function with no parameters ends. -/
inductive Outcome where
  | returned (cells : List Cell)
  | aborted
  | stuck (why : String)
  | outOfFuel
  deriving Inhabited

/-- The cells of the data `d` of type `T`, as those of the value a function
builds. -/
partial def datumCells (P : Kernel.Program) (T : Kernel.Ty) : Datum → M (List Cell)
  | .const c => pure (constCells c)
  | .fields xs => do
    let some fs := storedOf P T | stuck "a static of a type that has no fields"
    return (← (fs.zip xs).mapM fun (f, x) => datumCells P f.2 x).flatten
  | .variant v xs => do
    let some vs := variantsOf P T | stuck "a static of a type that has no variants"
    let some i := vs.findIdx? (·.1 == v) | stuck s!"no variant {v}"
    let payload := (← ((vs[i]!).2.zip xs).mapM fun (U, x) => datumCells P U x).flatten
    pure (.tag i :: payload ++ List.replicate ((← sizeM P T) - 1 - payload.length) .empty)
  | .array xs => do
    let .array U _ := T | stuck "a static of a type that is not an array"
    return (← xs.mapM (datumCells P U)).flatten
  | .repeated x => do
    let .array U (.lit n) := T | stuck "a static of a type that is not an array"
    let cs ← datumCells P U x
    return (List.replicate n cs).flatten
  | .within _ x => datumCells P T x
  | .address x => do
    let some (.at l U len) := (← get).statics.lookup x | stuck s!"no static {x}"
    let len := match T, Kernel.normTy P U with
      | .static (.slice _), .array _ (.lit n) => some n
      | _, _ => len
    pure (.ptr l.block l.off :: (len.map fun n => .int n).toList)

/-- Store every static before the run starts. -/
def allocStatics (P : Kernel.Program) : M Unit :=
  (Kernel.staticsInOrder P).forM fun d => do
    if let some T := if d.mutable then staticMutOf P d.ty else none then
      let cs ← datumCells P (Kernel.normTy P T) d.init
      let (size, align) ← bytesM P T
      let l ← alloc (List.replicate (← sizeM P d.ty) .empty)
      let b := (← alloc (cs ++ List.replicate (size - cs.length) .empty)).block
      modify fun h => { h with machine := (b, align) :: h.machine
                               mutStatics := (l, b, false) :: h.mutStatics
                               statics := h.statics ++ [(d.name, .at l d.ty none)] }
      return
    let cs ← datumCells P (Kernel.normTy P d.ty) d.init
    let l ← alloc cs
    let b := match d.init with
      | .const (.str _) => Binding.at l .str (some cs.length)
      | _ => Binding.at l d.ty none
    modify fun h => { h with statics := h.statics ++ [(d.name, b)] }

/-- Run `g` with no arguments, on at most `fuel` calls and iterations. -/
def run (P : Kernel.Program) (g : String) (fuel : Nat := 100000) : Outcome :=
  match (do allocStatics P; callFn P g [] [] []).run { fuel := fuel } with
  | .ok (.ret cs, _) => .returned cs
  | .ok _ => .stuck "the function ended without returning a value"
  | .error .abort => .aborted
  | .error (.stuck why) => .stuck why
  | .error .outOfFuel => .outOfFuel

end Proverb.CoreSpec.Run
