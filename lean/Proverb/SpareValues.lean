/-!
# The layout of an enum

Where the parts of a struct and the variants of an enum lie, in numbers
(`layout.spare`, `layout.enum`, `layout.enum.spare`): the Lean twin of
`proverb_target::layout`. The source interpreter, the interpreter of the IR and
the reference type checker all place values with it. The kernel's prelude states the same rule
as terms (`Proverb.CoreSpec.Integers`), since a proof may be about a type parameter.

Nothing here looks at the largest size: a program with a larger type is not built.
-/
namespace Proverb.SpareValues

/-- `a - b` where 0 follows the largest number below `m`. -/
def back (m a b : Nat) : Nat := if b ≤ a then a - b else a + m - b
/-- `a + k` where 0 follows the largest number below `m`. -/
def on (m a k : Nat) : Nat := if a + k < m then a + k else a + k - m

/-- A number of `bytes` bytes at the offset `start` is from `first` to `last` in each
value of a type, where 0 follows the largest number. -/
structure Spare where
  start : Nat := 0
  bytes : Nat
  first : Nat
  last : Nat
  deriving Inhabited, Repr, BEq

/-- How many numbers of so many bytes there are. -/
def numbers (bytes : Nat) : Nat := 2 ^ (8 * bytes)

/-- How many of `m` numbers are not from `first` to `last`. -/
def left (m first last : Nat) : Nat := m - 1 - back m last first

def Spare.count (s : Spare) : Nat := left (numbers s.bytes) s.first s.last

/-- Nothing where every number is a value. -/
def Spare.some? (s : Spare) : Option Spare := if s.count == 0 then none else some s

def spares (s : Option Spare) : Nat := (s.map Spare.count).getD 0

/-- Where the spare numbers that an enum uses start, of `n` in a row: right before the values or right after
them. It is rustc's choice (`Niche::reserve` of Rust 1.101). -/
def front (m first last n : Nat) : Bool :=
  let before := back m first n
  let after := on m last 1
  let far (x : Nat) := min x (m - x)
  if n == 1 && !(first == 0 && last == 1) then far before ≤ far after
  else if first > last then false
  else if first + last < m then n ≤ first
  else
    let stop := on m last n
    1 ≤ stop && stop ≤ last

def taken (m first last n : Nat) : Nat :=
  if front m first last n then back m first n else on m last 1

/-- The first of `n` spare numbers in a row, and what is left. -/
def Spare.take (s : Spare) (n : Nat) : Option (Nat × Option Spare) :=
  let m := numbers s.bytes
  if n == 0 || n > s.count then none else
  let rest := if front m s.first s.last n then { s with first := back m s.first n }
    else { s with last := on m s.last n }
  some (taken m s.first s.last n, rest.some?)

/-- The number of the `k`th other variant is read back as `k`. -/
theorem written_read {m v k : Nat} (hv : v < m) (hk : k < m) : back m (on m v k) v = k := by
  unfold back on
  split <;> split <;> omega

/-- No number of a value stands for another variant: the distance of each from the first
number taken is at least `n`. -/
theorem value_read {m first last n x : Nat} (hf : first < m) (hl : last < m) (_hx : x < m)
    (hn : 0 < n) (fits : n ≤ left m first last) (value : back m x first ≤ back m last first) :
    n ≤ back m x (taken m first last n) := by
  unfold taken
  unfold left at fits
  cases front m first last n <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    unfold back at * <;> (try unfold on at *) <;> grind

structure Layout where
  size : Nat := 0
  align : Nat := 1
  spare : Option Spare := none
  /-- whether the type has no values (`layout.enum.absent`) -/
  never : Bool := false
  deriving Inhabited, Repr, BEq

/-- The first multiple of `a` from `n` on. -/
def upTo (n a : Nat) : Nat := (n + a - 1) / a * a

def Layout.scalar (size : Nat) (align : Nat := size) : Layout := { size, align }
/-- A number that is from `first` to `last` in each value. -/
def within (l : Layout) (first last : Nat) : Layout :=
  { l with spare := { bytes := l.size, first, last : Spare }.some? }

def bool : Layout := within (.scalar 1) 0 1
def char : Layout := within (.scalar 4) 0 0x10FFFF
/-- An address, which is never null. -/
def pointer (word : Nat) : Layout := within (.scalar word) 1 (numbers word - 1)
/-- The address of a slice or a text, and its length. -/
def slice (word : Nat) : Layout := { pointer word with size := 2 * word }
def never : Layout := { never := true }

/-- What lies in a cell gives no spare values (`cell.bytes`). -/
def Layout.bare (l : Layout) : Layout := { l with spare := none }

def array (l : Layout) (n : Nat) : Layout :=
  let never := l.never && n > 0
  if l.size * n == 0 then { never } else { l with size := l.size * n, never }

/-- Parts one after another from the offset `start` on, without padding at the end, and the
offset of each. -/
def place (start : Nat) (fields : List Layout) : Layout × List Nat :=
  fields.foldl (init := ({ size := start }, [])) fun (all, offsets) l =>
    let here := upTo all.size l.align
    let spare := l.spare.map fun s => { s with start := here + s.start }
    ({ size := here + l.size, align := max all.align l.align
       spare := if spares spare > spares all.spare then spare else all.spare
       never := all.never || l.never }, offsets ++ [here])

/-- A struct of these fields, or a tuple. -/
def product (fields : List Layout) : Layout :=
  let (l, _) := place 0 fields
  { l with size := upTo l.size l.align }

/-- A struct declared with the alignment `n` (`layout.repr.align`). -/
def Layout.aligned (l : Layout) (n : Nat) : Layout :=
  if l.size == 0 || n ≤ l.align then l else { l with size := upTo l.size n, align := n }

/-- A union of these variants, which stores no tag. -/
def over (variants : List Layout) : Layout :=
  let size := (variants.map (·.size)).foldl max 0
  let align := (variants.map (·.align)).foldl max 1
  { size := upTo size align, align }

/-- How a value of an enum says which variant it is. -/
inductive Tag where
  /-- at most one is there -/
  | none
  /-- a number of so many bytes at offset 0, the position of the variant -/
  | stored (bytes : Nat)
  /-- a number in the variant `held`: `first` for the variant `start`, and the next ones for those after it -/
  | spare (offset bytes held start first count : Nat)
  deriving Inhabited, Repr, BEq

structure Enum where
  layout : Layout
  tag : Tag
  /-- where each variant has its fields -/
  fields : List (List Nat)
  deriving Inhabited, Repr

/-- An enum whose variants have these fields (`layout.enum`). `intAlign` is the alignment
of an integer of so many bits. -/
def enum (intAlign : Nat → Nat) (variants : List (List Layout)) : Enum := Id.run do
  let absent (v : List Layout) := v.any (·.never) && v.all fun l => l.size == 0 && l.align == 1
  let whole := variants.map product
  let inOrder := variants.map fun v => (place 0 v).2
  let present := variants.zipIdx.filterMap fun (v, i) => if absent v then none else some i
  if let [] := present then return { layout := never, tag := .none, fields := inOrder }
  if let [i] := present then return { layout := whole[i]!, tag := .none, fields := inOrder }
  let made := variants.zipIdx.filterMap fun (v, i) => if v.any (·.never) then none else some i
  let (low, high) := (made.head?.getD 0, made.getLast?.getD 0)
  -- with a tag
  let bytes := if high < 256 then 1 else if high < 65536 then 2 else 4
  let placed := variants.map (place bytes)
  let align := (placed.map (·.1.align)).foldl max bytes
  let size := upTo ((placed.map (·.1.size)).foldl max 0) align
  let leads := variants.filterMap fun v => (v.find? fun l => l.size > 0 || l.align > 1).map (·.align)
  let wide := match leads with
    | [] => bytes
    | l :: ls =>
      let l := ls.foldl min l
      if l ≤ 16 && intAlign (8 * l) == l then max bytes l else bytes
  let behind : Enum :=
    { layout := { size, align, spare := { bytes := wide, first := low, last := high : Spare }.some?, never := made.isEmpty }
      tag := .stored wide, fields := placed.map (·.2) }
  -- in the spare values of the largest variant, the last of several
  let held := (whole.zipIdx.foldl (fun (n, k) (l, i) => if l.size ≥ n then (l.size, i) else (n, k)) (0, 0)).2
  let others := present.filter (· != held)
  let (start, stop) := (others.head?.getD 0, others.getLast?.getD 0)
  let n := stop - start + 1
  let some s := whole[held]!.spare | return behind
  let some (first, rest) := s.take n | return behind
  let align := (whole.map (·.align)).foldl max 1
  let size := upTo whole[held]!.size align
  let mut fields := []
  for ((l, offsets), i) in (whole.zip inOrder).zipIdx do
    if i == held || l.size ≤ s.start then fields := fields ++ [offsets] else
    let moved := upTo (s.start + s.bytes) l.align
    if moved + l.size > size then return behind
    fields := fields ++ [offsets.map (· + moved)]
  if size < behind.layout.size || (size == behind.layout.size && spares rest > spares behind.layout.spare) then
    return { layout := { size, align, spare := rest, never := made.isEmpty }
             tag := .spare s.start s.bytes held start first n, fields }
  behind

/-- The number that says that a value is the variant `i`, with its offset and its bytes. The
variant whose spare values are used has none. -/
def Tag.write (t : Tag) (i : Nat) : Option (Nat × Nat × Nat) :=
  match t with
  | .none => .none
  | .stored bytes => some (0, bytes, i)
  | .spare offset bytes held start first _ =>
    if i == held then .none else some (offset, bytes, on (numbers bytes) first (i - start))

/-- Where the number is that says which variant a value is, and the variant that a number stands for. -/
def Tag.place? : Tag → Option (Nat × Nat)
  | .none => .none
  | .stored bytes => some (0, bytes)
  | .spare offset bytes .. => some (offset, bytes)
def Tag.read (t : Tag) (x : Nat) : Nat :=
  match t with
  | .none => 0
  | .stored _ => x
  | .spare _ bytes held start first count =>
    let k := back (numbers bytes) x first
    if k < count then start + k else held

end Proverb.SpareValues
