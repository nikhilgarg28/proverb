import Proverb.CoreSpec.Integers

/-!
# The order of fields (`layout.order`)

The fields of a struct without a fixed layout, of a tuple and of a variant lie in an order
that their layouts decide. Where a type is not known, a layout is a term that sorts the list of
the layouts of the fields, by the same rule as `Proverb.SpareValues.place`. That a list is sorted
here and there alike is tested by the programs of `KernelLitmus`.
-/
namespace Proverb.CoreSpec.Kernel.FieldOrder
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Integers

def fieldsTy (max : N) : N := .app (.c "List" [1]) (layoutTy max)
def nil (max : N) : N := .app (.c "List.Nil" [1]) (layoutTy max)
def cons (max x xs : N) : N := ap (.c "List.Cons" [1]) [layoutTy max, x, xs]

/-- Recursion on a list of layouts, to a value of type `R`: `step x rest ih`. -/
def fold (max R : N) (none : N) (step : N → N → N → N) (l : N) : N :=
  ap (.c "List.rec" [1, 1]) [layoutTy max, .lam "_" (fieldsTy max) R, none,
    .lam "x" (layoutTy max) <| .lam "rest" (fieldsTy max) <| .lam "ih" R <| step (.v "x") (.v "rest") (.v "ih"), l]

def countAt (max l : N) : N := spareCount (spareOf max l)
def less (a b : N) : N := nble (succ a) b
def same (a b : N) : N := ap (.c "Nat.beq") [a, b]

/-- The largest power of two that divides the size of a field, or its alignment if it has no
bytes, as an exponent. -/
def layoutGrain : ProofKernel.Definition :=
  let (max, l) : N × N := (.v "max", .v "l")
  ofLayout "Layout.grain" nat <|
    ifBytes nat max l (logOf max l) (nadd (logOf max l) (ap (.c "Nat.trailingZeros") [.nat 64, countOf max l]))

/-- The largest count of spare values of these fields, and the largest exponent of an alignment. -/
def layoutMost : List ProofKernel.Definition :=
  let of (name : String) (part : N → N) : ProofKernel.Definition :=
    defn name (.pi "max" nat (.pi "fields" (fieldsTy (.v "max")) nat)) <|
      .lam "max" nat <| .lam "fields" (fieldsTy (.v "max")) <|
        fold (.v "max") nat (.nat 0) (fun x _ ih => larger (part x) ih) (.v "fields")
  [of "Layout.most" (countAt (.v "max")), of "Layout.most_log" (logOf (.v "max"))]

/-- What an order depends on: whether the fields stand after a tag, whether it is the last of the
two orders, and the two largest numbers. -/
def orderArgs : List (String × N) := [("max", nat), ("tag", bool), ("last", bool), ("log", nat), ("most", nat)]
def piOrder (body : N) : N := orderArgs.foldr (fun (x, A) b => .pi x A b) body
def lamOrder (body : N) : N := orderArgs.foldr (fun (x, A) b => .lam x A b) body
def order : List N := orderArgs.map fun (x, _) => .v x

/-- Whether the field `a` stands before `b` wherever they were declared. -/
def layoutBefore : ProofKernel.Definition :=
  let (max, tag, last, a, b) : N × N × N × N × N := (.v "max", .v "tag", .v "last", .v "a", .v "b")
  let pick (c no yes : N) : N := casesBool nat c no yes
  let when (c no yes : N) : N := casesBool bool c no yes
  let count := countAt max
  let grain (l : N) : N :=
    let own := ap (.c "Layout.grain") [max, l]
    casesNat nat (.v "most") own "_" <|
      pick last (pick (nble own (.v "log")) (.v "log") own) (pick (same (count l) (.v "most")) own (logOf max l))
  let behind (l : N) : N :=
    let s := spareOf max l
    ap (.c "Nat.sub") [ap (.c "Layout.size") [max, l], nadd (spareAt s) (spareBytes s)]
  let third := casesNat bool (count a) no "_" <| when tag
    (when last (less (spareAt (spareOf max a)) (spareAt (spareOf max b))) (less (behind b) (behind a))) no
  let second := when (either tag last)
    (when (same (count a) (count b)) (less (count b) (count a)) third)
    (when (same (count a) (count b)) (less (count a) (count b)) third)
  defn "Layout.before_field" (piOrder (.pi "a" (layoutTy max) (.pi "b" (layoutTy max) bool))) <|
    lamOrder <| .lam "a" (layoutTy max) <| .lam "b" (layoutTy max) <|
      when (same (grain a) (grain b))
        (when tag (less (grain b) (grain a)) (less (grain a) (grain b))) second

/-- The fields in that order. Those that compare equal stay as they are declared. -/
def layoutSorted : List ProofKernel.Definition :=
  let (max, x, fields) : N × N × N := (.v "max", .v "new", .v "fields")
  let F := fieldsTy max
  [defn "Layout.insert" (piOrder (.pi "new" (layoutTy max) (.pi "fields" F F))) <|
     lamOrder <| .lam "new" (layoutTy max) <| .lam "fields" F <|
       fold max F (cons max x (nil max)) (fun y rest ih =>
         casesBool F (ap (.c "Layout.before_field") (order ++ [y, x])) (cons max x (cons max y rest)) (cons max y ih)) fields,
   defn "Layout.sorted" (.pi "max" nat (.pi "tag" bool (.pi "last" bool (.pi "fields" F F)))) <|
     .lam "max" nat <| .lam "tag" bool <| .lam "last" bool <| .lam "fields" F <|
       let order := [max, .v "tag", .v "last", ap (.c "Layout.most_log") [max, fields], ap (.c "Layout.most") [max, fields]]
       fold max F (nil max) (fun y _ ih => ap (.c "Layout.insert") (order ++ [y, ih])) fields]

/-- The next field, as `Layout.field` has it, but of several with the most spare values the last one counts. -/
def layoutFieldLast : ProofKernel.Definition :=
  let (max, p, l) : N × N × N := (.v "max", .v "p", .v "l")
  let (s, t) := (partsSpare p, spareOf max l)
  let pick (a b : N) : N := casesBool nat (nble (spareCount s) (spareCount t)) a b
  let one := ap (.c "Layout.field") [max, p, l]
  defn "Layout.field_last" (.pi "max" nat (.pi "p" partsTy (.pi "l" (layoutTy max) partsTy))) <|
    .lam "max" nat <| .lam "p" partsTy <| .lam "l" (layoutTy max) <|
      partsMk (partsBytes one) (partsLog one) (partsLead one)
        (spareMk (pick (spareAt s) (nadd (nextAt max p l) (spareAt t))) (pick (spareBytes s) (spareBytes t))
          (pick (spareCount s) (spareCount t)) (either (spareNever s) (spareNever t)))
        (partsInRange one)

/-- The fields one after another behind `p`, in the first or the last of the two orders. -/
def layoutInOrder : ProofKernel.Definition :=
  let (max, last, fields) : N × N × N := (.v "max", .v "last", .v "fields")
  let next (p x : N) : N :=
    casesBool partsTy last (ap (.c "Layout.field") [max, p, x]) (ap (.c "Layout.field_last") [max, p, x])
  defn "Layout.in_order" (.pi "max" nat (.pi "last" bool (.pi "fields" (fieldsTy max) (.pi "p" partsTy partsTy)))) <|
    .lam "max" nat <| .lam "last" bool <| .lam "fields" (fieldsTy max) <|
      fold max (.pi "_" partsTy partsTy) (.lam "p" partsTy (.v "p"))
        (fun x _ ih => .lam "p" partsTy (.app ih (next (.v "p") x))) fields

/-- Whether the order that gives `q` is used and not the one that gives `p`: `p` leaves bytes on both
sides of its spare values, and `q` leaves more before them. `least` is the exponent of an alignment
that the whole has at least. -/
def layoutFurther : ProofKernel.Definition :=
  let (p, q) : N × N := (.v "p", .v "q")
  let (s, t) := (partsSpare p, partsSpare q)
  let k := larger (partsLog p) (.v "least")
  let tail := ap (.c "Nat.sub") [nmul (units (partsBytes p) k) (npow k), nadd (spareAt s) (spareBytes s)]
  let some_ (n yes : N) : N := casesNat bool n no "_" yes
  defn "Layout.further" (.pi "least" nat (.pi "p" partsTy (.pi "q" partsTy bool))) <|
    .lam "least" nat <| .lam "p" partsTy <| .lam "q" partsTy <|
      some_ (spareCount s) <| some_ (spareAt s) <| some_ tail <|
        bothFit (less (spareAt s) (spareAt t)) (less tail (spareAt t))

/-- Two orders of the same fields: the one that is used. -/
def layoutChosen : ProofKernel.Definition :=
  let (p, q) : N × N := (.v "p", .v "q")
  defn "Layout.chosen" (.pi "least" nat (.pi "p" partsTy (.pi "q" partsTy partsTy))) <|
    .lam "least" nat <| .lam "p" partsTy <| .lam "q" partsTy <|
      casesBool partsTy (ap (.c "Layout.further") [.v "least", p, q]) p q

/-- Fields that stand as they are declared, with the first and with the last of several spare values: the
bytes don't depend on which of them is used. -/
def layoutBetter : ProofKernel.Definition :=
  let (p, q) : N × N := (.v "p", .v "q")
  defn "Layout.better" (.pi "least" nat (.pi "p" partsTy (.pi "q" partsTy partsTy))) <|
    .lam "least" nat <| .lam "p" partsTy <| .lam "q" partsTy <|
      partsMk (partsBytes p) (partsLog p) (partsLead p)
        (casesBool spareTy (ap (.c "Layout.further") [.v "least", p, q]) (partsSpare p) (partsSpare q))
        (partsInRange p)

/-- The fields of a struct, a tuple or a variant (`layout.order`), behind a tag of `start` bytes, or 0. `least` is the
exponent of the alignment of the tag, or of the one that the struct declares. -/
def layoutOrdered : ProofKernel.Definition :=
  let (max, start, least, fields) : N × N × N × N := (.v "max", .v "start", .v "least", .v "fields")
  let from_ := ap (.c "Layout.placed") [start, .nat 0, .nat 0, .c "Layout.nothing"]
  let tag := casesNat bool start no "_" yes
  let of (last : N) : N :=
    ap (.c "Layout.in_order") [max, last, ap (.c "Layout.sorted") [max, tag, last, fields], from_]
  defn "Layout.ordered" (.pi "max" nat (.pi "start" nat (.pi "least" nat (.pi "fields" (fieldsTy max) partsTy)))) <|
    .lam "max" nat <| .lam "start" nat <| .lam "least" nat <| .lam "fields" (fieldsTy max) <|
      ap (.c "Layout.chosen") [least, of no, of yes]

/-- A struct of `n` fields of the layout `l`, at least two: an array of them, whose spare values are those of the
first or of the last. -/
def layoutRepeated : ProofKernel.Definition :=
  let (max, least, l, n) : N × N × N × N := (.v "max", .v "least", .v "l", .v "n")
  let s := spareOf max l
  let size := ap (.c "Layout.size") [max, l]
  let parts (at_ : N) : N :=
    partsMk (nmul n size) (logOf max l) (.nat 0) (spareMk at_ (spareBytes s) (spareCount s) (spareNever s)) yes
  let array := ap (.c "Layout.array") [max, l, n]
  let last := nadd (nmul (.app (.c "Nat.pred") n) size) (spareAt s)
  let chosen := ap (.c "Layout.better") [least, parts (spareAt s), parts last]
  defn "Layout.repeated" (.pi "max" nat (.pi "least" nat (.pi "l" (layoutTy max) (.pi "n" nat (layoutTy max))))) <|
    .lam "max" nat <| .lam "least" nat <| .lam "l" (layoutTy max) <| .lam "n" nat <|
      spared max (partsSpare chosen) array

def definitions : List ProofKernel.Definition :=
  [layoutGrain] ++ layoutMost ++ [layoutBefore] ++ layoutSorted ++
  [layoutFieldLast, layoutInOrder, layoutFurther, layoutChosen, layoutBetter, layoutOrdered, layoutRepeated]

end Proverb.CoreSpec.Kernel.FieldOrder
