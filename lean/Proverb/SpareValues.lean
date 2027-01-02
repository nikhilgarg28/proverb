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

/-! ## Numbers that conditions rule out (`layout.spare.read`, `core.check.spare`) -/

/-- How a number in a struct compares with a bound in each value of the struct. -/
inductive Compare where
  | lt | le | gt | ge | eq | ne
  deriving Inhabited, Repr, BEq, DecidableEq

def Compare.holds (c : Compare) (x b : Int) : Bool :=
  match c with
  | .lt => x < b
  | .le => x ≤ b
  | .gt => x > b
  | .ge => x ≥ b
  | .eq => x == b
  | .ne => x != b

/-- The numbers of an integer type of `bytes` bytes. -/
def range (bytes : Nat) (signed : Bool) : Int × Int :=
  let m : Int := numbers bytes
  if signed then (-(m / 2), m / 2 - 1) else (0, m - 1)

/-- The numbers from `low` to `high` that meet the conditions, as runs in order. Each condition but `ne` keeps
one run a run, and `ne` cuts one in two. -/
def kept (low high : Int) (conditions : List (Compare × Int)) : List (Int × Int) :=
  conditions.foldl (init := [(low, high)]) fun runs (c, b) =>
    (runs.flatMap fun (l, h) => match c with
      | .lt => [(l, min h (b - 1))]
      | .le => [(l, min h b)]
      | .gt => [(max l (b + 1), h)]
      | .ge => [(max l b, h)]
      | .eq => [(max l b, min h b)]
      | .ne => if l ≤ b && b ≤ h then [(l, b - 1), (b + 1, h)] else [(l, h)]).filter fun (l, h) => l ≤ h

/-- A condition drops no number that meets it. -/
theorem kept_sound {low high x : Int} {conditions : List (Compare × Int)} (hl : low ≤ x) (hh : x ≤ high)
    (meets : ∀ c ∈ conditions, c.1.holds x c.2 = true) :
    ∃ r ∈ kept low high conditions, r.1 ≤ x ∧ x ≤ r.2 := by
  unfold kept
  suffices ∀ runs : List (Int × Int), (∃ r ∈ runs, r.1 ≤ x ∧ x ≤ r.2) →
      ∃ r ∈ conditions.foldl (init := runs) (fun runs (c, b) =>
        (runs.flatMap fun (l, h) => match c with
          | .lt => [(l, min h (b - 1))]
          | .le => [(l, min h b)]
          | .gt => [(max l (b + 1), h)]
          | .ge => [(max l b, h)]
          | .eq => [(max l b, min h b)]
          | .ne => if l ≤ b && b ≤ h then [(l, b - 1), (b + 1, h)] else [(l, h)]).filter
            fun (l, h) => l ≤ h), r.1 ≤ x ∧ x ≤ r.2 from
    this _ ⟨(low, high), by simp, hl, hh⟩
  induction conditions with
  | nil => intro runs h; simpa using h
  | cons c cs ih =>
    intro runs ⟨(l, h), hr, h1, h2⟩
    have m := meets c (by simp)
    refine ih (fun d hd => meets d (by simp [hd])) _ ?_
    obtain ⟨c, b⟩ := c
    simp only [List.mem_filter, List.mem_flatMap]
    cases c <;> simp only [Compare.holds, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at m
    case ne =>
      by_cases inside : l ≤ b ∧ b ≤ h
      · by_cases below : x < b
        · exact ⟨(l, b - 1), ⟨⟨(l, h), hr, by simp [inside]⟩, by simp; omega⟩, by simp; omega⟩
        · exact ⟨(b + 1, h), ⟨⟨(l, h), hr, by simp [inside]⟩, by simp; omega⟩, by simp; omega⟩
      · refine ⟨(l, h), ⟨⟨(l, h), hr, ?_⟩, by simp; omega⟩, by simp; omega⟩
        simp [inside]
    all_goals
      refine ⟨_, ⟨⟨(l, h), hr, List.mem_singleton.mpr rfl⟩, ?_⟩, ?_⟩ <;> simp <;> omega

/-- The spare values of a number of `bytes` bytes that meets the conditions: the longest run of
numbers that it can't be, where the smallest number follows the largest, and of
equally long ones the one that starts with the smallest number. -/
def conditioned (bytes : Nat) (signed : Bool) (conditions : List (Compare × Int)) : Option Spare :=
  let (low, high) := range bytes signed
  let m : Int := numbers bytes
  let runs := kept low high conditions
  match runs.head?, runs.getLast? with
  | some (first, _), some (_, last) =>
    -- each gap as its length, its first number, and the values around it
    let around := (first - low + (high - last), if last == high then low else last + 1, last, first)
    let between := (runs.zip runs.tail).map fun ((_, h), (l, _)) => (l - h - 1, h + 1, h, l)
    let (_, _, before, after) := between.foldl (init := around) fun best gap =>
      if gap.1 > best.1 || (gap.1 == best.1 && gap.2.1 < best.2.1) then gap else best
    { bytes, first := (after % m).toNat, last := (before % m).toNat : Spare }.some?
  | _, _ => none

example : (conditioned 4 false [(.lt, 1000000000)] == some ⟨0, 4, 0, 999999999⟩) = true := by decide
example : (conditioned 1 false [(.ge, 48), (.le, 57)] == some ⟨0, 1, 48, 57⟩) = true := by decide
example : (conditioned 1 true [(.ge, -5), (.le, 5)] == some ⟨0, 1, 251, 5⟩) = true := by decide
example : (conditioned 4 false [(.ne, 0)] == some ⟨0, 4, 1, 4294967295⟩) = true := by decide
example : (conditioned 1 false [(.ne, 3), (.ne, 9)] == some ⟨0, 1, 4, 2⟩) = true := by decide
example : (conditioned 1 false [(.lt, 0)] == none) = true := by decide
example : (conditioned 1 false [(.lt, 300)] == none) = true := by decide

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

/-- How many times 2 divides `n`. -/
def zeros : (fuel n : Nat) → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 == 1 then 0 else zeros fuel (n / 2) + 1

/-- The largest power of two that divides the size of a field, or its alignment if it has no
bytes, as an exponent. -/
def Layout.grain (l : Layout) : Nat := zeros 128 (if l.size == 0 then l.align else l.size)

/-- By what a field is sorted, by the smallest first (`layout.order`), after a stored tag or without one, in
the first or the last of the two orders. `log` is the exponent of the largest alignment and `most` the
largest count of spare values. -/
def key (tag last : Bool) (log most : Nat) (l : Layout) : Int × Int × Int :=
  let count := spares l.spare
  let grain := if most == 0 then l.grain else if !last then min log l.grain
    else if count == most then zeros 128 l.align else l.grain
  if tag then (grain, count, 0)
  else if !last then (-grain, -count, (l.spare.map (·.start)).getD 0)
  else (-grain, count, match l.spare with
    | some s => -(l.size - s.start - s.bytes : Int)
    | none => -(2 ^ 128))

def before (a b : Int × Int × Int) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

/-- The fields with their positions in that order. Those that compare equal keep their order. -/
def sorted (tag last : Bool) (fields : List Layout) : List (Nat × Layout) :=
  let log := (fields.map fun l => zeros 128 l.align).foldl max 0
  let most := (fields.map fun l => spares l.spare).foldl max 0
  let key l := key tag last log most l
  let rec insert (x : Nat × Layout) : List (Nat × Layout) → List (Nat × Layout)
    | [] => [x]
    | y :: ys => if before (key y.2) (key x.2) then y :: insert x ys else x :: y :: ys
  (fields.zipIdx.map fun (l, i) => (i, l)).foldr insert []

/-- Parts one after another in this order from the offset `start` on, without padding at the end, and the
offset of each by its position. Of several with the most spare values the whole has those of
the first, or of the last one. -/
def placeIn (fields : List (Nat × Layout)) (start : Nat) (last : Bool := false) : Layout × List Nat :=
  let (all, offsets) := fields.foldl (init := (({ size := start } : Layout), [])) fun (all, offsets) (i, l) =>
    let here := upTo all.size l.align
    let spare := l.spare.map fun s => { s with start := here + s.start }
    let more := spares spare > spares all.spare || (last && spare.isSome && spares spare == spares all.spare)
    ({ size := here + l.size, align := max all.align l.align
       spare := if more then spare else all.spare
       never := all.never || l.never }, offsets ++ [(i, here)])
  (all, (List.range fields.length).map fun i => (offsets.lookup i).getD 0)

/-- The first of two orders, or the last one if it leaves more bytes on one side of the spare values. -/
def better (fields : List Layout) (tag least : Nat) (order : Bool → List (Nat × Layout)) : Layout × List Nat :=
  let one := placeIn (order false) tag
  match one.1.spare with
  | none => one
  | some s =>
    let tail := upTo one.1.size (max (max one.1.align least) tag) - s.start - s.bytes
    let two := placeIn (order true) tag (last := true)
    let head := (two.1.spare.map (·.start)).getD 0
    if fields.length ≥ 2 && s.start > 0 && tail > 0 && head > s.start && head > tail then two else one

/-- The fields of a struct, a tuple or a variant (`layout.order`), after a tag of `tag` bytes or none. `least` is
the alignment that the struct declares. -/
def place (fields : List Layout) (tag : Nat := 0) (least : Nat := 1) : Layout × List Nat :=
  better fields tag least fun last => sorted (tag > 0) last fields

/-- The same with the fields where they are declared, as `repr(C)` has it. -/
def asDeclared (fields : List Layout) (least : Nat := 1) : Layout × List Nat :=
  better fields 0 least fun _ => fields.zipIdx.map fun (l, i) => (i, l)

/-- A struct of these fields, declared with the alignment `least` (`layout.repr.align`), or a tuple. -/
def product (fields : List Layout) (least : Nat := 1) : Layout :=
  let (l, _) := place fields (least := least)
  let align := if l.size == 0 then l.align else max l.align least
  { l with size := upTo l.size align, align }

/-- The same with the fields where they are declared, as `repr(C)` has it. -/
def fixed (fields : List Layout) (least : Nat := 1) : Layout :=
  let (l, _) := asDeclared fields least
  let align := if l.size == 0 then l.align else max l.align least
  { l with size := upTo l.size align, align }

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
  let whole := variants.map (product ·)
  let inOrder := variants.map fun v => (place v).2
  let present := variants.zipIdx.filterMap fun (v, i) => if absent v then none else some i
  if let [] := present then return { layout := never, tag := .none, fields := inOrder }
  if let [i] := present then return { layout := whole[i]!, tag := .none, fields := inOrder }
  let made := variants.zipIdx.filterMap fun (v, i) => if v.any (·.never) then none else some i
  let (low, high) := (made.head?.getD 0, made.getLast?.getD 0)
  -- with a tag
  let bytes := if high < 256 then 1 else if high < 65536 then 2 else 4
  let placed := variants.map (place · bytes)
  let align := (placed.map (·.1.align)).foldl max bytes
  let size := upTo ((placed.map (·.1.size)).foldl max 0) align
  -- the alignment of the first field in memory, of each variant
  let leads := (variants.zip placed).filterMap fun (v, _, offsets) =>
    let here := (v.zip offsets).filter fun (l, _) => l.size > 0 || l.align > 1
    let first := here.foldl (init := here.head?) fun best f => best.map fun b => if f.2 < b.2 then f else b
    first.map (·.1.align)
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
