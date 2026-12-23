import Proverb.CoreSpec.Kernel
import Proverb.CoreSpec.NatLemmas
import Proverb.CoreSpec.LinLemmas

/-!
# Integer order and arithmetic in the model's logic

The obligations of proved signed operations (`ops.by.prop`, stated by
`Kernel.primBound`) need order and arithmetic on `Int`, and those of shifts
need `pow2`. The kernel's fixed vocabulary has `Int` with its constructors
and recursor, and `Nat` with `+`, `*`, `-` and `<=`, but no operation on
`Int`. These are ordinary checked definitions in the prelude over that
vocabulary, by cases on the constructors, so both kernels unfold them and
an operation on numerals computes:

* `Int.le a b` and `Int.lt a b` are propositions: on two `Int.ofNat` they
  are `Nat.le` of the naturals, on two `Int.negSucc` the order of the
  naturals reversed, and across the signs `True` or `False`. They are not
  Lean's `Int.le`, which is `Int.NonNeg (b - a)`; for numerals both hold
  exactly when the mathematical order does.
* `Int.neg`, `Int.add`, `Int.sub` and `Int.mul` are the mathematical
  operations, with `Int.subNatNat m n` (`m - n` as an `Int`) and
  `Int.negOfNat n` (`-n`) as helpers.
* `Int.tdiv` and `Int.tmod` are division rounding toward zero and its
  remainder, which has the dividend's sign (`ops.int.div`), over the
  kernel's `Nat.div` and `Nat.mod`; dividing by zero gives `0` and leaves
  the dividend, as on `Nat`.
* `pow2 n` is `2^n`, and `shl a n` and `shr a n` are `a * 2^n` and
  `a / 2^n`, the shifts on `Nat` (`ops.int.bits`).
-/
namespace Proverb.CoreSpec.Kernel.Integers
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

/-- A term with named binders, closed to de Bruijn indices by `close`. -/
inductive N where
  | v (x : String)
  | c (name : String) (levels : List Nat := [])
  | app (f a : N)
  | lam (x : String) (domain body : N)
  | pi (x : String) (domain body : N)
  | sort (u : Nat)
  | nat (n : Nat)
  deriving Inhabited

def N.close (scope : List String) : N → KTerm
  | .v x => .bound (scope.idxOf x)
  | .c n us => .constant n us
  | .app f a => .app (f.close scope) (a.close scope)
  | .lam x d b => .lam (d.close scope) (b.close (x :: scope))
  | .pi x d b => .pi (d.close scope) (b.close (x :: scope))
  | .sort u => .sort u
  | .nat n => .nat (toString n)

def ap (f : N) (args : List N) : N := args.foldl .app f

def nat : N := .c "Nat"
def int : N := .c "Int"
def prop : N := .sort 0
def ofNat (n : N) : N := .app (.c "Int.ofNat") n
def negSucc (n : N) : N := .app (.c "Int.negSucc") n
def succ (n : N) : N := .app (.c "Nat.succ") n

/-- By cases on an `Int` `x`, to a value of the type `R`: `ofNat m` and
`negSucc m`, with `m` named `m`. -/
def casesInt (R : N) (x : N) (m : String) (ofNatCase negSuccCase : N) : N :=
  ap (.c "Int.rec" [1]) [.lam "_" int R, .lam m nat ofNatCase, .lam m nat negSuccCase, x]

/-- By recursion on a `Nat` `x`, to a value of the type `R`: `0`, and the
successor of `k` with `ih` the value at `k`. -/
def casesNat (R : N) (x : N) (zero : N) (k : String) (succCase : N) (ih : String := "_") : N :=
  ap (.c "Nat.rec" [1]) [.lam "_" nat R, zero, .lam k nat (.lam ih R succCase), x]

def defn (name : String) (type value : N) : ProofKernel.Definition :=
  { name, type := type.close [], value := value.close [] }

def binary (R : N) : N := .pi "_" int (.pi "_" int R)

/-- The order on `Int`, `le` or `lt` as `strict` says. -/
def order (strict : Bool) : ProofKernel.Definition :=
  let natLe (a b : N) := ap (.c "Nat.le") [if strict then succ a else a, b]
  defn (if strict then "Int.lt" else "Int.le") (binary prop) <|
    .lam "a" int <| .lam "b" int <|
      casesInt prop (.v "a") "m"
        (casesInt prop (.v "b") "n" (natLe (.v "m") (.v "n")) (.c "False"))
        (casesInt prop (.v "b") "n" (.c "True") (natLe (.v "n") (.v "m")))

/-- `-n` for a natural `n`. -/
def negOfNat : ProofKernel.Definition :=
  defn "Int.negOfNat" (.pi "_" nat int) <|
    .lam "n" nat (casesNat int (.v "n") (ofNat (.nat 0)) "k" (negSucc (.v "k")))

/-- `m - n` as an `Int`: `ofNat (m - n)` when `n <= m`, else
`negSucc (n - m - 1)`. -/
def subNatNat : ProofKernel.Definition :=
  defn "Int.subNatNat" (.pi "_" nat (.pi "_" nat int)) <|
    .lam "m" nat <| .lam "n" nat <|
      casesNat int (ap (.c "Nat.sub") [.v "n", .v "m"])
        (ofNat (ap (.c "Nat.sub") [.v "m", .v "n"])) "k" (negSucc (.v "k"))

def neg : ProofKernel.Definition :=
  defn "Int.neg" (.pi "_" int int) <|
    .lam "a" int (casesInt int (.v "a") "m" (.app (.c "Int.negOfNat") (.v "m")) (ofNat (succ (.v "m"))))

def add : ProofKernel.Definition :=
  let nadd (a b : N) := ap (.c "Nat.add") [a, b]
  defn "Int.add" (binary int) <|
    .lam "a" int <| .lam "b" int <|
      casesInt int (.v "a") "m"
        (casesInt int (.v "b") "n" (ofNat (nadd (.v "m") (.v "n")))
          (ap (.c "Int.subNatNat") [.v "m", succ (.v "n")]))
        (casesInt int (.v "b") "n" (ap (.c "Int.subNatNat") [.v "n", succ (.v "m")])
          (negSucc (succ (nadd (.v "m") (.v "n")))))

def sub : ProofKernel.Definition :=
  defn "Int.sub" (binary int) <|
    .lam "a" int <| .lam "b" int <| ap (.c "Int.add") [.v "a", .app (.c "Int.neg") (.v "b")]

def mul : ProofKernel.Definition :=
  let nmul (a b : N) := ap (.c "Nat.mul") [a, b]
  let negOf (n : N) := .app (.c "Int.negOfNat") n
  defn "Int.mul" (binary int) <|
    .lam "a" int <| .lam "b" int <|
      casesInt int (.v "a") "m"
        (casesInt int (.v "b") "n" (ofNat (nmul (.v "m") (.v "n"))) (negOf (nmul (.v "m") (succ (.v "n")))))
        (casesInt int (.v "b") "n" (negOf (nmul (succ (.v "m")) (.v "n")))
          (ofNat (nmul (succ (.v "m")) (succ (.v "n")))))

/-- Division rounding toward zero (`ops.int.div`), by the signs: the
quotient of the magnitudes, negated when the signs differ. `a / 0` is `0`,
as `Nat.div` gives. -/
def tdiv : ProofKernel.Definition :=
  let ndiv (a b : N) := ap (.c "Nat.div") [a, b]
  let negOf (n : N) := .app (.c "Int.negOfNat") n
  defn "Int.tdiv" (binary int) <|
    .lam "a" int <| .lam "b" int <|
      casesInt int (.v "a") "m"
        (casesInt int (.v "b") "n" (ofNat (ndiv (.v "m") (.v "n"))) (negOf (ndiv (.v "m") (succ (.v "n")))))
        (casesInt int (.v "b") "n" (negOf (ndiv (succ (.v "m")) (.v "n")))
          (ofNat (ndiv (succ (.v "m")) (succ (.v "n")))))

/-- The remainder of `tdiv` (`ops.int.div`): the remainder of the
magnitudes, with the dividend's sign. `a % 0` is `a`. -/
def tmod : ProofKernel.Definition :=
  let nmod (a b : N) := ap (.c "Nat.mod") [a, b]
  let negOf (n : N) := .app (.c "Int.negOfNat") n
  defn "Int.tmod" (binary int) <|
    .lam "a" int <| .lam "b" int <|
      casesInt int (.v "a") "m"
        (casesInt int (.v "b") "n" (ofNat (nmod (.v "m") (.v "n"))) (ofNat (nmod (.v "m") (succ (.v "n")))))
        (casesInt int (.v "b") "n" (negOf (nmod (succ (.v "m")) (.v "n")))
          (negOf (nmod (succ (.v "m")) (succ (.v "n")))))

def pow2 : ProofKernel.Definition :=
  defn "pow2" (.pi "_" nat nat) <|
    .lam "n" nat (casesNat nat (.v "n") (.nat 1) "k" (ap (.c "Nat.mul") [.nat 2, .v "acc"]) "acc")

/-! ### Layout (RFC 0082 `mach.value`, D167, layout-bound-by-target)

A type's layout is opaque to proofs: `Layout.of max K` is a definition
whose body the kernel does not unfold, a pair `(k, m)` of naturals with a
proof that the size `m * 2^k` is at most `max` and the alignment `2^k` at
most `max + 1`. `Layout.align max K` is `2^k` and `Layout.size max K` is
`m * 2^k`. `max` is the target's largest size of a value, `isize::MAX`
(`2^(W-1) - 1` at pointer width `W`), as Rust bounds a type's size, so
that `size_of` and `align_of` have their results by definition
(`Kernel.primValue`). So the facts a proof may use, that the alignment is a
power of two and divides the size, and that both fit the target, hold by
construction, and nothing else is known. `K` is the type's layout key
(`Kernel.layoutKey`), a `TypeId`: two types have provably the same layout
only where their keys are the same, as `usize` and `u64` on a 64-bit
target. It is not the snapshot type: `Snap<u32>` has `u32`'s and no bytes,
and a union has the snapshot type of an enum with its variants and no tag.
The body is `(0, 0)`: a definition, not an axiom. -/

/-- The type of a layout key. -/
def typeId : N := .c "TypeId"

/-- `a <= b`, as `Nat.le`. -/
def nle (a b : N) : N := ap (.c "Nat.le") [a, b]

/-- What a layout `(k, m)` meets at `max`: its size and its alignment fit. -/
def layoutFits (max k m : N) : N :=
  ap (.c "And") [nle (ap (.c "Nat.mul") [m, .app (.c "pow2") k]) max,
    nle (.app (.c "pow2") k) (succ max)]

/-- `fun k => Σ' m, layoutFits max k m`, under the binder `max`. -/
def layoutInner (max : N) : N :=
  .lam "k" nat (ap (.c "PSigma" [1, 0]) [nat, .lam "m" nat (layoutFits max (.v "k") (.v "m"))])

def layoutTy (max : N) : N := ap (.c "PSigma" [1, 1]) [nat, layoutInner max]

def layoutOf : ProofKernel.Definition :=
  let max : N := .v "max"
  -- `(0, 0)`: size `0 * 1 <= max` and alignment `1 <= max + 1`
  let fits := ap (.c "And.intro")
    [nle (ap (.c "Nat.mul") [.nat 0, .app (.c "pow2") (.nat 0)]) max,
     nle (.app (.c "pow2") (.nat 0)) (succ max),
     .app (.c "Nat.zero_le") max,
     ap (.c "Nat.succ_le_succ") [.c "Nat.zero", max, .app (.c "Nat.zero_le") max]]
  let inner := ap (.c "PSigma.mk" [1, 0])
    [nat, .lam "m" nat (layoutFits max (.nat 0) (.v "m")), .nat 0, fits]
  { name := "Layout.of"
    type := (N.pi "max" nat (N.pi "K" typeId (layoutTy max))).close []
    value := (N.lam "max" nat (N.lam "K" typeId
      (ap (.c "PSigma.mk" [1, 1]) [nat, layoutInner max, .nat 0, inner]))).close []
    opaqueBody := true }

/-- `Layout.of max K`. -/
def layoutAt (max K : N) : N := ap (.c "Layout.of") [max, K]

/-- `k` of `Layout.of max K`. -/
def layoutK (max K : N) : N := ap (.c "PSigma.fst" [1, 1]) [nat, layoutInner max, layoutAt max K]

/-- `Σ' m, ..` of `Layout.of max K`. -/
def layoutRest (max K : N) : N := ap (.c "PSigma.snd" [1, 1]) [nat, layoutInner max, layoutAt max K]

def layoutMid (max K : N) : N := .lam "m" nat (layoutFits max (layoutK max K) (.v "m"))

def layoutAlign : ProofKernel.Definition :=
  defn "Layout.align" (.pi "max" nat (.pi "K" typeId nat)) <|
    .lam "max" nat <| .lam "K" typeId (.app (.c "pow2") (layoutK (.v "max") (.v "K")))

def layoutSize : ProofKernel.Definition :=
  defn "Layout.size" (.pi "max" nat (.pi "K" typeId nat)) <|
    .lam "max" nat <| .lam "K" typeId <|
      ap (.c "Nat.mul") [ap (.c "PSigma.fst" [1, 0]) [nat, layoutMid (.v "max") (.v "K"), layoutRest (.v "max") (.v "K")],
        ap (.c "Layout.align") [.v "max", .v "K"]]

/-- The exponent `k` of a layout's alignment `2^k`: `Layout.align max K`
is `pow2 (Layout.log max K)` by definition, so that a proof can state that
the alignment is a power of two. -/
def layoutLog : ProofKernel.Definition :=
  defn "Layout.log" (.pi "max" nat (.pi "K" typeId nat)) <|
    .lam "max" nat <| .lam "K" typeId (layoutK (.v "max") (.v "K"))

/-- The count `m` of a layout's size `m * 2^k`: `Layout.size max K` is
`Layout.count max K * Layout.align max K` by definition, so that a proof
can state that the alignment divides the size. -/
def layoutCount : ProofKernel.Definition :=
  defn "Layout.count" (.pi "max" nat (.pi "K" typeId nat)) <|
    .lam "max" nat <| .lam "K" typeId <|
      ap (.c "PSigma.fst" [1, 0]) [nat, layoutMid (.v "max") (.v "K"), layoutRest (.v "max") (.v "K")]

/-- `Layout.size max K <= max` and `Layout.align max K <= max + 1`. -/
def layoutFitsProof : ProofKernel.Definition :=
  let max : N := .v "max"
  let K : N := .v "K"
  defn "Layout.fits"
    (.pi "max" nat (.pi "K" typeId
      (ap (.c "And") [nle (ap (.c "Layout.size") [max, K]) max,
        nle (ap (.c "Layout.align") [max, K]) (succ max)]))) <|
    .lam "max" nat <| .lam "K" typeId <|
      ap (.c "PSigma.snd" [1, 0]) [nat, layoutMid max K, layoutRest max K]

/-- An `Int` known not to be negative as a `Nat` (std `to_nat`, language
item `int.to_nat`): the proof of `0 <= i` is taken, not used, as the
negative case it rules out is given `0`. -/
def toNat : ProofKernel.Definition :=
  defn "Int.toNat" (.pi "i" int (.pi "_" (ap (.c "Int.le") [ofNat (.nat 0), .v "i"]) nat)) <|
    .lam "i" int <| .lam "_" (ap (.c "Int.le") [ofNat (.nat 0), .v "i"]) <|
      casesInt nat (.v "i") "m" (.v "m") (.nat 0)

/-- `a << n` on `Nat`, `a * 2^n` (`ops.int.bits`). -/
def shl : ProofKernel.Definition :=
  defn "shl" (.pi "_" nat (.pi "_" nat nat)) <|
    .lam "a" nat <| .lam "n" nat <| ap (.c "Nat.mul") [.v "a", .app (.c "pow2") (.v "n")]

/-- `a >> n` on `Nat`, `a / 2^n` (`ops.int.bits`). -/
def shr : ProofKernel.Definition :=
  defn "shr" (.pi "_" nat (.pi "_" nat nat)) <|
    .lam "a" nat <| .lam "n" nat <| ap (.c "Nat.div") [.v "a", .app (.c "pow2") (.v "n")]

/-! ## Bit operations

`&`, `|` and `^` on `Nat` are the kernel's `Nat.land`, `Nat.lor` and
`Nat.xor`. On `Int` they act on the infinite two's complement bits, where
`Int.negSucc n` is `!n`, as Lean's `Int.land` and the rest do;
`m & !n` is `m - (m & n)`. `!a` is `-a - 1`; `a << n` is `a * 2^n` and
`a >> n` the floor of `a / 2^n`. -/

def natBit (op : String) (a b : N) : N := ap (.c op) [a, b]
def ldiff (a b : N) : N := ap (.c "Nat.sub") [a, natBit "Nat.land" a b]

/-- A bit operation on `Int` by the signs of its operands. -/
def intBit (name : String) (pp pn np nn : N → N → N) : ProofKernel.Definition :=
  defn name (binary int) <|
    .lam "a" int <| .lam "b" int <|
      casesInt int (.v "a") "m"
        (casesInt int (.v "b") "n" (pp (.v "m") (.v "n")) (pn (.v "m") (.v "n")))
        (casesInt int (.v "b") "n" (np (.v "m") (.v "n")) (nn (.v "m") (.v "n")))

def intLand : ProofKernel.Definition :=
  intBit "Int.land" (fun m n => ofNat (natBit "Nat.land" m n)) (fun m n => ofNat (ldiff m n))
    (fun m n => ofNat (ldiff n m)) (fun m n => negSucc (natBit "Nat.lor" m n))

def intLor : ProofKernel.Definition :=
  intBit "Int.lor" (fun m n => ofNat (natBit "Nat.lor" m n)) (fun m n => negSucc (ldiff n m))
    (fun m n => negSucc (ldiff m n)) (fun m n => negSucc (natBit "Nat.land" m n))

def intXor : ProofKernel.Definition :=
  intBit "Int.xor" (fun m n => ofNat (natBit "Nat.xor" m n)) (fun m n => negSucc (natBit "Nat.xor" m n))
    (fun m n => negSucc (natBit "Nat.xor" m n)) (fun m n => ofNat (natBit "Nat.xor" m n))

def intLnot : ProofKernel.Definition :=
  defn "Int.lnot" (.pi "_" int int) <|
    .lam "a" int <| casesInt int (.v "a") "m" (negSucc (.v "m")) (ofNat (.v "m"))

def intShl : ProofKernel.Definition :=
  defn "Int.shl" (.pi "_" int (.pi "_" nat int)) <|
    .lam "a" int <| .lam "n" nat <| ap (.c "Int.mul") [.v "a", ofNat (.app (.c "pow2") (.v "n"))]

def intShr : ProofKernel.Definition :=
  defn "Int.shr" (.pi "_" int (.pi "_" nat int)) <|
    .lam "a" int <| .lam "n" nat <|
      casesInt int (.v "a") "m" (ofNat (ap (.c "shr") [.v "m", .v "n"])) (negSucc (ap (.c "shr") [.v "m", .v "n"]))

/-- The floor of `a / p` for an `Int` `a` and a `Nat` `p`: `a >> n` is
`Int.fdivNat a 2^n`. A negative `-(m + 1)` gives `-(m / p + 1)`. -/
def intFdivNat : ProofKernel.Definition :=
  defn "Int.fdivNat" (.pi "_" int (.pi "_" nat int)) <|
    .lam "a" int <| .lam "p" nat <|
      casesInt int (.v "a") "m" (ofNat (ap (.c "Nat.div") [.v "m", .v "p"]))
        (negSucc (ap (.c "Nat.div") [.v "m", .v "p"]))

def bool : N := .c "Bool"
def no : N := .c "Bool.false"
def yes : N := .c "Bool.true"

/-- By cases on a `Bool` `x`, to a value of the type `R`. -/
def casesBool (R : N) (x : N) (falseCase trueCase : N) : N :=
  ap (.c "Bool.rec" [1]) [.lam "_" bool R, falseCase, trueCase, x]

/-- The deciders of the logic's conditions (`logic.if`): a proposition
`if` tests is lowered to its decider, a `Bool`. -/
def boolNot : ProofKernel.Definition :=
  defn "Bool.not" (.pi "_" bool bool) <| .lam "a" bool (casesBool bool (.v "a") yes no)

def boolAnd : ProofKernel.Definition :=
  defn "Bool.and" (.pi "_" bool (.pi "_" bool bool)) <|
    .lam "a" bool <| .lam "b" bool (casesBool bool (.v "a") no (.v "b"))

def boolOr : ProofKernel.Definition :=
  defn "Bool.or" (.pi "_" bool (.pi "_" bool bool)) <|
    .lam "a" bool <| .lam "b" bool (casesBool bool (.v "a") (.v "b") yes)

/-- `a ^ b` on `bool` (`ops.int.bits`): `b` when `a` is false, else its
negation. -/
def boolXor : ProofKernel.Definition :=
  defn "Bool.xor" (.pi "_" bool (.pi "_" bool bool)) <|
    .lam "a" bool <| .lam "b" bool (casesBool bool (.v "a") (.v "b") (.app (.c "Bool.not") (.v "b")))

/-- `Int` equality decided: the same constructor and equal naturals. -/
def intBeq : ProofKernel.Definition :=
  let beq (a b : N) := ap (.c "Nat.beq") [a, b]
  defn "Int.beq" (binary bool) <|
    .lam "a" int <| .lam "b" int <|
      casesInt bool (.v "a") "m"
        (casesInt bool (.v "b") "n" (beq (.v "m") (.v "n")) no)
        (casesInt bool (.v "b") "n" no (beq (.v "m") (.v "n")))

/-- The order on `Int` decided, `Int.ble` or `Int.blt` as `strict` says;
it agrees with `Int.le` and `Int.lt`. -/
def intOrder (strict : Bool) : ProofKernel.Definition :=
  let ble (a b : N) := ap (.c "Nat.ble") [if strict then succ a else a, b]
  defn (if strict then "Int.blt" else "Int.ble") (binary bool) <|
    .lam "a" int <| .lam "b" int <|
      casesInt bool (.v "a") "m"
        (casesInt bool (.v "b") "n" (ble (.v "m") (.v "n")) no)
        (casesInt bool (.v "b") "n" yes (ble (.v "n") (.v "m")))

/-! ## Reflection lemmas

A decider returning `true` proves its proposition. The search that fills
holes (`elab.hole`) proves a closed condition by computing its decider and
applying one of these to `Eq.refl Bool true`. Each is by recursion on the
naturals, with the kernel reducing the deciders by their defining equations
on constructors. -/

def eqT (T a b : N) : N := ap (.c "Eq" [1]) [T, a, b]
def reflT (T a : N) : N := ap (.c "Eq.refl" [1]) [T, a]
def isTrue (b : N) : N := eqT bool b yes

/-- `False` from `h : false = true`. -/
def falseNeTrue (h : N) : N :=
  ap (.c "Eq.rec" [0, 1])
    [bool, no, .lam "x" bool (.lam "_" (eqT bool no (.v "x")) (casesBool prop (.v "x") (.c "True") (.c "False"))),
     .c "True.intro", yes, h]

/-- Any proposition `C` from `h : false = true`. -/
def absurdT (C h : N) : N := ap (.c "False.elim" [0]) [C, falseNeTrue h]

/-- `f a = f b` from `h : a = b`, for `f : T -> U`. -/
def congrT (T U f a b h : N) : N :=
  ap (.c "Eq.rec" [0, 1])
    [T, a, .lam "x" T (.lam "_" (eqT T a (.v "x")) (eqT U (.app f a) (.app f (.v "x")))),
     reflT U (.app f a), b, h]

/-- By recursion on a `Nat` `x` into a proposition `motive x`. -/
def recNat (motive x zero : N) (k ih : String) (succCase : N) : N :=
  ap (.c "Nat.rec" [0]) [motive, zero, .lam k nat (.lam ih (.app motive (.v k)) succCase), x]

/-- By cases on an `Int` `x` into a proposition `motive x`. -/
def recInt (motive x : N) (m : String) (ofNatCase negSuccCase : N) : N :=
  ap (.c "Int.rec" [0]) [motive, .lam m nat ofNatCase, .lam m nat negSuccCase, x]

def zero : N := .c "Nat.zero"
def natLe (a b : N) : N := ap (.c "Nat.le") [a, b]

/-- `Nat.beq a b = true -> a = b`. -/
def beqSound : ProofKernel.Definition :=
  let beq (a b : N) := ap (.c "Nat.beq") [a, b]
  let goal (a b : N) := .pi "_" (isTrue (beq a b)) (eqT nat a b)
  let inner (a : N) := .lam "b" nat (goal a (.v "b"))
  defn "Nat.beq.sound" (.pi "a" nat (.pi "b" nat (goal (.v "a") (.v "b")))) <|
    .lam "a" nat <|
      recNat (.lam "a" nat (.pi "b" nat (goal (.v "a") (.v "b")))) (.v "a")
        (.lam "b" nat <| recNat (inner zero) (.v "b")
          (.lam "h" (isTrue (beq zero zero)) (reflT nat zero))
          "m" "_" (.lam "h" (isTrue (beq zero (succ (.v "m")))) (absurdT (eqT nat zero (succ (.v "m"))) (.v "h"))))
        "n" "ih"
        (.lam "b" nat <| recNat (inner (succ (.v "n"))) (.v "b")
          (.lam "h" (isTrue (beq (succ (.v "n")) zero)) (absurdT (eqT nat (succ (.v "n")) zero) (.v "h")))
          "m" "_" (.lam "h" (isTrue (beq (succ (.v "n")) (succ (.v "m"))))
            (congrT nat nat (.c "Nat.succ") (.v "n") (.v "m") (ap (.v "ih") [.v "m", .v "h"]))))

/-- `0 <= b`. -/
def zeroLe : ProofKernel.Definition :=
  defn "Nat.zero_le" (.pi "b" nat (natLe zero (.v "b"))) <|
    .lam "b" nat <| recNat (.lam "b" nat (natLe zero (.v "b"))) (.v "b")
      (.app (.c "Nat.le.refl") zero) "m" "ih" (ap (.c "Nat.le.step") [zero, .v "m", .v "ih"])

/-- `n <= m -> n + 1 <= m + 1`. -/
def succLeSucc : ProofKernel.Definition :=
  defn "Nat.succ_le_succ" (.pi "n" nat (.pi "m" nat (.pi "_" (natLe (.v "n") (.v "m")) (natLe (succ (.v "n")) (succ (.v "m")))))) <|
    .lam "n" nat <| .lam "m" nat <| .lam "h" (natLe (.v "n") (.v "m")) <|
      ap (.c "Nat.le.rec")
        [.v "n",
         .lam "a" nat (.lam "_" (natLe (.v "n") (.v "a")) (natLe (succ (.v "n")) (succ (.v "a")))),
         .app (.c "Nat.le.refl") (succ (.v "n")),
         .lam "k" nat (.lam "_" (natLe (.v "n") (.v "k")) (.lam "ih" (natLe (succ (.v "n")) (succ (.v "k")))
           (ap (.c "Nat.le.step") [succ (.v "n"), succ (.v "k"), .v "ih"]))),
         .v "m", .v "h"]

/-- `Nat.ble a b = true -> a <= b`. -/
def bleSound : ProofKernel.Definition :=
  let ble (a b : N) := ap (.c "Nat.ble") [a, b]
  let goal (a b : N) := .pi "_" (isTrue (ble a b)) (natLe a b)
  defn "Nat.ble.sound" (.pi "a" nat (.pi "b" nat (goal (.v "a") (.v "b")))) <|
    .lam "a" nat <|
      recNat (.lam "a" nat (.pi "b" nat (goal (.v "a") (.v "b")))) (.v "a")
        (.lam "b" nat (.lam "h" (isTrue (ble zero (.v "b"))) (.app (.c "Nat.zero_le") (.v "b"))))
        "n" "ih"
        (.lam "b" nat <| recNat (.lam "b" nat (goal (succ (.v "n")) (.v "b"))) (.v "b")
          (.lam "h" (isTrue (ble (succ (.v "n")) zero)) (absurdT (natLe (succ (.v "n")) zero) (.v "h")))
          "m" "_" (.lam "h" (isTrue (ble (succ (.v "n")) (succ (.v "m"))))
            (ap (.c "Nat.succ_le_succ") [.v "n", .v "m", ap (.v "ih") [.v "m", .v "h"]])))

/-- `Int.beq a b = true -> a = b`. -/
def intBeqSound : ProofKernel.Definition :=
  let beq (a b : N) := ap (.c "Int.beq") [a, b]
  let goal (a b : N) := .pi "_" (isTrue (beq a b)) (eqT int a b)
  let same (f : N) := .lam "h" (isTrue (beq (.app f (.v "m")) (.app f (.v "n"))))
    (congrT nat int f (.v "m") (.v "n") (ap (.c "Nat.beq.sound") [.v "m", .v "n", .v "h"]))
  let apart (a b : N) := .lam "h" (isTrue (beq a b)) (absurdT (eqT int a b) (.v "h"))
  defn "Int.beq.sound" (.pi "a" int (.pi "b" int (goal (.v "a") (.v "b")))) <|
    .lam "a" int <|
      recInt (.lam "a" int (.pi "b" int (goal (.v "a") (.v "b")))) (.v "a") "m"
        (.lam "b" int <| recInt (.lam "b" int (goal (ofNat (.v "m")) (.v "b"))) (.v "b") "n"
          (same (.c "Int.ofNat")) (apart (ofNat (.v "m")) (negSucc (.v "n"))))
        (.lam "b" int <| recInt (.lam "b" int (goal (negSucc (.v "m")) (.v "b"))) (.v "b") "n"
          (apart (negSucc (.v "m")) (ofNat (.v "n"))) (same (.c "Int.negSucc")))

/-- `Int.ble a b = true -> Int.le a b`, or `Int.blt` and `Int.lt` as
`strict` says. -/
def intOrderSound (strict : Bool) : ProofKernel.Definition :=
  let (d, r) := if strict then ("Int.blt", "Int.lt") else ("Int.ble", "Int.le")
  let dec (a b : N) := ap (.c d) [a, b]
  let goal (a b : N) := .pi "_" (isTrue (dec a b)) (ap (.c r) [a, b])
  let lo (a : N) := if strict then succ a else a
  let both (a b : N) := .lam "h" (isTrue (dec (.app (.c "Int.ofNat") (.v "m")) (.app (.c "Int.ofNat") (.v "n"))))
    (ap (.c "Nat.ble.sound") [lo a, b, .v "h"])
  defn (d ++ ".sound") (.pi "a" int (.pi "b" int (goal (.v "a") (.v "b")))) <|
    .lam "a" int <|
      recInt (.lam "a" int (.pi "b" int (goal (.v "a") (.v "b")))) (.v "a") "m"
        (.lam "b" int <| recInt (.lam "b" int (goal (ofNat (.v "m")) (.v "b"))) (.v "b") "n"
          (both (.v "m") (.v "n"))
          (.lam "h" (isTrue (dec (ofNat (.v "m")) (negSucc (.v "n"))))
            (absurdT (ap (.c r) [ofNat (.v "m"), negSucc (.v "n")]) (.v "h"))))
        (.lam "b" int <| recInt (.lam "b" int (goal (negSucc (.v "m")) (.v "b"))) (.v "b") "n"
          (.lam "h" (isTrue (dec (negSucc (.v "m")) (ofNat (.v "n")))) (.c "True.intro"))
          (.lam "h" (isTrue (dec (negSucc (.v "m")) (negSucc (.v "n"))))
            (ap (.c "Nat.ble.sound") [lo (.v "n"), .v "m", .v "h"])))

/-! ## Completeness lemmas

The converse: a proposition true makes its decider `true`, so a decider
returning `false` refutes it (`D.refute a b : D a b = false -> !P a b`),
which proves `!=` and the negation of a comparison by computation. -/

def notT (P : N) : N := .pi "_" P (.c "False")

/-- `D n n = true`, for `Nat.beq` and `Nat.ble`, by recursion on `n`. -/
def natRefl (d : String) : ProofKernel.Definition :=
  let goal (n : N) := isTrue (ap (.c d) [n, n])
  defn (d ++ ".refl") (.pi "n" nat (goal (.v "n"))) <|
    .lam "n" nat <| recNat (.lam "n" nat (goal (.v "n"))) (.v "n") (reflT bool yes) "k" "ih" (.v "ih")

/-- `a = b -> Nat.beq a b = true`. -/
def beqComplete : ProofKernel.Definition :=
  let goal (a b : N) := isTrue (ap (.c "Nat.beq") [a, b])
  defn "Nat.beq.complete" (.pi "a" nat (.pi "b" nat (.pi "_" (eqT nat (.v "a") (.v "b")) (goal (.v "a") (.v "b"))))) <|
    .lam "a" nat <| .lam "b" nat <| .lam "h" (eqT nat (.v "a") (.v "b")) <|
      ap (.c "Eq.rec" [0, 1])
        [nat, .v "a", .lam "x" nat (.lam "_" (eqT nat (.v "a") (.v "x")) (goal (.v "a") (.v "x"))),
         .app (.c "Nat.beq.refl") (.v "a"), .v "b", .v "h"]

/-- `Nat.ble a m = true -> Nat.ble a (m + 1) = true`. -/
def bleStep : ProofKernel.Definition :=
  let ble (a b : N) := isTrue (ap (.c "Nat.ble") [a, b])
  let goal (a m : N) := .pi "_" (ble a m) (ble a (succ m))
  defn "Nat.ble.step" (.pi "a" nat (.pi "m" nat (goal (.v "a") (.v "m")))) <|
    .lam "a" nat <|
      recNat (.lam "a" nat (.pi "m" nat (goal (.v "a") (.v "m")))) (.v "a")
        (.lam "m" nat (.lam "h" (ble zero (.v "m")) (reflT bool yes)))
        "n" "ih"
        (.lam "m" nat <| recNat (.lam "m" nat (goal (succ (.v "n")) (.v "m"))) (.v "m")
          (.lam "h" (ble (succ (.v "n")) zero) (absurdT (ble (succ (.v "n")) (succ zero)) (.v "h")))
          "k" "_" (.lam "h" (ble (succ (.v "n")) (succ (.v "k"))) (ap (.v "ih") [.v "k", .v "h"])))

/-- `a <= b -> Nat.ble a b = true`. -/
def bleComplete : ProofKernel.Definition :=
  let ble (a b : N) := isTrue (ap (.c "Nat.ble") [a, b])
  defn "Nat.ble.complete" (.pi "a" nat (.pi "b" nat (.pi "_" (natLe (.v "a") (.v "b")) (ble (.v "a") (.v "b"))))) <|
    .lam "a" nat <| .lam "b" nat <| .lam "h" (natLe (.v "a") (.v "b")) <|
      ap (.c "Nat.le.rec")
        [.v "a", .lam "m" nat (.lam "_" (natLe (.v "a") (.v "m")) (ble (.v "a") (.v "m"))),
         .app (.c "Nat.ble.refl") (.v "a"),
         .lam "m" nat (.lam "_" (natLe (.v "a") (.v "m")) (.lam "ih" (ble (.v "a") (.v "m"))
           (ap (.c "Nat.ble.step") [.v "a", .v "m", .v "ih"]))),
         .v "b", .v "h"]

/-- `a = b -> Int.beq a b = true`. -/
def intBeqComplete : ProofKernel.Definition :=
  let goal (a b : N) := isTrue (ap (.c "Int.beq") [a, b])
  let refl := recInt (.lam "a" int (goal (.v "a") (.v "a"))) (.v "a") "m"
    (.app (.c "Nat.beq.refl") (.v "m")) (.app (.c "Nat.beq.refl") (.v "m"))
  defn "Int.beq.complete" (.pi "a" int (.pi "b" int (.pi "_" (eqT int (.v "a") (.v "b")) (goal (.v "a") (.v "b"))))) <|
    .lam "a" int <| .lam "b" int <| .lam "h" (eqT int (.v "a") (.v "b")) <|
      ap (.c "Eq.rec" [0, 1])
        [int, .v "a", .lam "x" int (.lam "_" (eqT int (.v "a") (.v "x")) (goal (.v "a") (.v "x"))),
         refl, .v "b", .v "h"]

/-- `Int.le a b -> Int.ble a b = true`, or `Int.lt` and `Int.blt`. -/
def intOrderComplete (strict : Bool) : ProofKernel.Definition :=
  let (d, r) := if strict then ("Int.blt", "Int.lt") else ("Int.ble", "Int.le")
  let dec (a b : N) := isTrue (ap (.c d) [a, b])
  let goal (a b : N) := .pi "_" (ap (.c r) [a, b]) (dec a b)
  let lo (a : N) := if strict then succ a else a
  defn (d ++ ".complete") (.pi "a" int (.pi "b" int (goal (.v "a") (.v "b")))) <|
    .lam "a" int <|
      recInt (.lam "a" int (.pi "b" int (goal (.v "a") (.v "b")))) (.v "a") "m"
        (.lam "b" int <| recInt (.lam "b" int (goal (ofNat (.v "m")) (.v "b"))) (.v "b") "n"
          (.lam "h" (ap (.c r) [ofNat (.v "m"), ofNat (.v "n")])
            (ap (.c "Nat.ble.complete") [lo (.v "m"), .v "n", .v "h"]))
          (.lam "h" (ap (.c r) [ofNat (.v "m"), negSucc (.v "n")])
            (ap (.c "False.elim" [0]) [dec (ofNat (.v "m")) (negSucc (.v "n")), .v "h"])))
        (.lam "b" int <| recInt (.lam "b" int (goal (negSucc (.v "m")) (.v "b"))) (.v "b") "n"
          (.lam "h" (ap (.c r) [negSucc (.v "m"), ofNat (.v "n")]) (reflT bool yes))
          (.lam "h" (ap (.c r) [negSucc (.v "m"), negSucc (.v "n")])
            (ap (.c "Nat.ble.complete") [lo (.v "n"), .v "m", .v "h"])))

/-- `D a b = false -> !P a b`, from `D.complete` at the type `T` of the
operands and the proposition `P`. -/
def refute (d : String) (T : N) (P : N → N → N) : ProofKernel.Definition :=
  let dab := ap (.c d) [.v "a", .v "b"]
  defn (d ++ ".refute") (.pi "a" T (.pi "b" T (.pi "_" (eqT bool dab no) (notT (P (.v "a") (.v "b")))))) <|
    .lam "a" T <| .lam "b" T <| .lam "f" (eqT bool dab no) <| .lam "h" (P (.v "a") (.v "b")) <|
      falseNeTrue <| ap (.c "Eq.rec" [0, 1])
        [bool, dab, .lam "x" bool (.lam "_" (eqT bool dab (.v "x")) (isTrue (.v "x"))),
         ap (.c (d ++ ".complete")) [.v "a", .v "b", .v "h"], no, .v "f"]

/-- `False` from `h : true = false`. -/
def trueNeFalse (h : N) : N :=
  ap (.c "Eq.rec" [0, 1])
    [bool, yes, .lam "x" bool (.lam "_" (eqT bool yes (.v "x")) (casesBool prop (.v "x") (.c "False") (.c "True"))),
     .c "True.intro", no, h]

/-- `Bool.not b = v -> b = !v`, for `v` `true` (`Bool.not.true`) or
`false` (`Bool.not.false`): what a branch on `!=` knows of `==`'s
decider. -/
def notEq (v : Bool) : ProofKernel.Definition :=
  let (val, other) := if v then (yes, no) else (no, yes)
  let goal (b : N) := .pi "_" (eqT bool (.app (.c "Bool.not") b) val) (eqT bool b other)
  -- The case where `b` is `other` holds by reflexivity; in the other case
  -- the hypothesis computes to `!other = val`, which is `val = val`'s
  -- opposite.
  let bad (b : N) := .lam "h" (eqT bool (.app (.c "Bool.not") b) val)
    (ap (.c "False.elim" [0]) [eqT bool b other, if v then falseNeTrue (.v "h") else trueNeFalse (.v "h")])
  let good (b : N) := .lam "h" (eqT bool (.app (.c "Bool.not") b) val) (reflT bool other)
  defn (if v then "Bool.not.true" else "Bool.not.false") (.pi "b" bool (goal (.v "b"))) <|
    .lam "b" bool <|
      ap (.c "Bool.rec" [0]) [.lam "b" bool (goal (.v "b")),
        if v then good no else bad no, if v then bad yes else good yes, .v "b"]

/-- `b = v -> b = !v -> False` on `Bool`, for `v` `false`
(`Bool.eq_false.ne`) or `true` (`Bool.eq_true.ne`): a branch on a `bool`
place refutes the other outcome. The second equation is moved along the
first, giving `false = true` or `true = false`. -/
def eqNe (v : Bool) : ProofKernel.Definition :=
  let (val, other) := if v then (yes, no) else (no, yes)
  defn (if v then "Bool.eq_true.ne" else "Bool.eq_false.ne")
    (.pi "b" bool (.pi "_" (eqT bool (.v "b") val) (notT (eqT bool (.v "b") other)))) <|
      .lam "b" bool <| .lam "f" (eqT bool (.v "b") val) <| .lam "t" (eqT bool (.v "b") other) <|
        let moved := ap (.c "Eq.rec" [0, 1])
          [bool, .v "b", .lam "x" bool (.lam "_" (eqT bool (.v "b") (.v "x")) (eqT bool (.v "x") other)),
           .v "t", val, .v "f"]
        if v then trueNeFalse moved else falseNeTrue moved

/-! ## Division and remainder on `Nat`

`Nat.div` and `Nat.mod` are definitions, not kernel primitives, so both
kernels unfold them alike on open terms (owner's decision, 2026-12-10). The
recursion is on a fuel, `n + 1`, and doubles the divisor at each step:
`n % m` is `n` when `n < m`, and otherwise the remainder `r` of `n` by `2m`,
less `m` when `m <= r`; the quotient likewise, from the quotient by `2m`.
So a quotient of numerals unfolds in as many steps as the quotient has
bits. A zero divisor gives `n / 0 = 0` and `n % 0 = n` before any
recursion. The Rust kernel computes these two definitions natively on two
numerals, and only on two numerals; its tests compare that with the
unfolding. The facts proof search uses, `Nat.mod_lt` and `Nat.div_mod_eq`,
are proved in `NatLemmas` and exported. -/

def natFn2 : N := .pi "_" nat (.pi "_" nat nat)
def nble (a b : N) : N := ap (.c "Nat.ble") [a, b]
def bnat (falseCase trueCase x : N) : N :=
  ap (.c "Bool.rec" [1]) [.lam "_" (.c "Bool") nat, falseCase, trueCase, x]
def twice (m : N) : N := ap (.c "Nat.mul") [.nat 2, m]

def modGo : ProofKernel.Definition :=
  defn "Nat.modGo" (.pi "_" nat natFn2) <|
    .lam "fuel" nat <|
      ap (.c "Nat.rec" [1]) [.lam "_" nat natFn2, .lam "n" nat (.lam "_" nat (.v "n")),
        .lam "_" nat <| .lam "ih" natFn2 <| .lam "n" nat <| .lam "m" nat <|
          bnat (.app (.lam "r" nat (bnat (.v "r") (ap (.c "Nat.sub") [.v "r", .v "m"]) (nble (.v "m") (.v "r"))))
                  (ap (.v "ih") [.v "n", twice (.v "m")]))
            (.v "n") (nble (succ (.v "n")) (.v "m")),
        .v "fuel"]

def divGo : ProofKernel.Definition :=
  defn "Nat.divGo" (.pi "_" nat natFn2) <|
    .lam "fuel" nat <|
      ap (.c "Nat.rec" [1]) [.lam "_" nat natFn2, .lam "_" nat (.lam "_" nat (.nat 0)),
        .lam "_" nat <| .lam "ih" natFn2 <| .lam "n" nat <| .lam "m" nat <|
          bnat (.app (.lam "q" nat (ap (.c "Nat.add") [ap (.c "Nat.mul") [.v "q", .nat 2],
                    bnat (.nat 0) (.nat 1) (nble (.v "m")
                      (ap (.c "Nat.sub") [.v "n", ap (.c "Nat.mul") [.v "q", twice (.v "m")]]))]))
                  (ap (.v "ih") [.v "n", twice (.v "m")]))
            (.nat 0) (nble (succ (.v "n")) (.v "m")),
        .v "fuel"]

def natMod : ProofKernel.Definition :=
  defn "Nat.mod" natFn2 <| .lam "n" nat <| .lam "m" nat <|
    bnat (ap (.c "Nat.modGo") [succ (.v "n"), .v "n", .v "m"]) (.v "n") (ap (.c "Nat.beq") [.v "m", .nat 0])

def natDiv : ProofKernel.Definition :=
  defn "Nat.div" natFn2 <| .lam "n" nat <| .lam "m" nat <|
    bnat (ap (.c "Nat.divGo") [succ (.v "n"), .v "n", .v "m"]) (.nat 0) (ap (.c "Nat.beq") [.v "m", .nat 0])

/-! ## Bit operations on `Nat`

`Nat.land`, `Nat.lor` and `Nat.xor` are definitions too, so that their
results' bounds are proved, not assumed (`NatLemmas.bitwise_lt`). Each is
`Nat.bitwiseGo f` with its bit function `f` on `0` and `1`: the low bit is
`f (a % 2) (b % 2)`, added last so that a sum with an unknown bit stays stuck
without reducing the rest, and the rest is the operation on `a / 2` and `b / 2`,
stopping when both are `0`, on a fuel `a + b + 1` that the halving never
outruns. The Rust kernel computes them natively on two numerals, as it does
`Nat.div` and `Nat.mod`, and its tests compare that with the unfolding. -/

def bitwiseGo : ProofKernel.Definition :=
  defn "Nat.bitwiseGo" (.pi "_" natFn2 (.pi "_" nat natFn2)) <|
    .lam "f" natFn2 <| .lam "fuel" nat <|
      ap (.c "Nat.rec" [1]) [.lam "_" nat natFn2, .lam "a" nat (.lam "b" nat (.nat 0)),
        .lam "_" nat <| .lam "ih" natFn2 <| .lam "a" nat <| .lam "b" nat <|
          bnat (ap (.c "Nat.add") [twice (ap (.v "ih") [ap (.c "Nat.div") [.v "a", .nat 2], ap (.c "Nat.div") [.v "b", .nat 2]]),
                  ap (.v "f") [ap (.c "Nat.mod") [.v "a", .nat 2], ap (.c "Nat.mod") [.v "b", .nat 2]]])
            (.nat 0) (ap (.c "Nat.beq") [ap (.c "Nat.add") [.v "a", .v "b"], .nat 0]),
        .v "fuel"]

/-- `Nat.land`, `Nat.lor` or `Nat.xor`, by its bit function. -/
def bitwise (name : String) (bit : N → N → N) : ProofKernel.Definition :=
  defn name natFn2 <| .lam "a" nat <| .lam "b" nat <|
    ap (.c "Nat.bitwiseGo") [.lam "p" nat (.lam "q" nat (bit (.v "p") (.v "q"))),
      succ (ap (.c "Nat.add") [.v "a", .v "b"]), .v "a", .v "b"]

def natLand : ProofKernel.Definition := bitwise "Nat.land" fun p q => ap (.c "Nat.mul") [p, q]
def natLor : ProofKernel.Definition :=
  bitwise "Nat.lor" fun p q => ap (.c "Nat.sub") [ap (.c "Nat.add") [p, q], ap (.c "Nat.mul") [p, q]]
def natXor : ProofKernel.Definition :=
  bitwise "Nat.xor" fun p q => ap (.c "Nat.sub") [ap (.c "Nat.add") [p, q], twice (ap (.c "Nat.mul") [p, q])]

/-! ## Bit counts

The counts of a `W`-bit value's bits (`ops.int.bit-methods`), each a
recursion on the width `w`, so that it is at most `w` (`NatLemmas`): the one
bits among the low `w` (`count_ones`), the bits up to the highest one bit
(`leading_zeros` is `w` less it) and the zero bits below the lowest one bit
(`trailing_zeros`, `w` for `0`). -/

def natFn1 : N := .pi "_" nat nat

/-- A count by recursion on the width: `0` at width `0`, else `step` of the
count of the rest at `u / 2`. -/
def countDef (name : String) (step : N → N → N) : ProofKernel.Definition :=
  defn name natFn2 <| .lam "w" nat <|
    ap (.c "Nat.rec" [1]) [.lam "_" nat natFn1, .lam "u" nat (.nat 0),
      .lam "_" nat <| .lam "ih" natFn1 <| .lam "u" nat <|
        step (.v "u") (.app (.v "ih") (ap (.c "Nat.div") [.v "u", .nat 2])),
      .v "w"]

def countOnes : ProofKernel.Definition :=
  countDef "Nat.countOnes" fun u rest => ap (.c "Nat.add") [rest, ap (.c "Nat.mod") [u, .nat 2]]
def bitLength : ProofKernel.Definition :=
  countDef "Nat.bitLength" fun u rest => bnat (succ rest) (.nat 0) (ap (.c "Nat.beq") [u, .nat 0])
def trailingZeros : ProofKernel.Definition :=
  countDef "Nat.trailingZeros" fun u rest =>
    bnat (.nat 0) (succ rest) (ap (.c "Nat.beq") [ap (.c "Nat.mod") [u, .nat 2], .nat 0])

/-- Two's complement (`ops.int.wrapping`): `Int.toBits m x` is the
unsigned value below `m = 2^W` with the bits of `x`, and `Int.ofBits h r`
the signed value with the bits `r`, `h = 2^(W-1)` (`NatLemmas.ofBits`). -/
def toBits : ProofKernel.Definition :=
  defn "Int.toBits" (.pi "_" nat (.pi "_" int nat)) <|
    .lam "m" nat <| .lam "x" int <|
      casesInt nat (.v "x") "n" (.v "n") (ap (.c "Nat.sub") [.app (.c "Nat.pred") (.v "m"), .v "n"])

def ofBits : ProofKernel.Definition :=
  defn "Int.ofBits" (.pi "_" nat (.pi "_" nat int)) <|
    .lam "h" nat <| .lam "r" nat <|
      casesBool int (nble (succ (.v "r")) (.v "h"))
        (negSucc (ap (.c "Nat.sub") [.app (.c "Nat.pred") (ap (.c "Nat.add") [.v "h", .v "h"]), .v "r"]))
        (ofNat (.v "r"))

/-- The range of an integer type (`Kernel.fitsName`): `v <= 2^W - 1`, or
for a signed type its magnitude (`n` of `ofNat n` and `negSucc n`) at most
`2^(W-1) - 1`. Snapshot types name it rather than restate it. -/
def fits (width : Nat) (signed : Bool) : ProofKernel.Definition :=
  let max : N := .nat (2 ^ (if signed then width - 1 else width) - 1)
  let domain := if signed then int else nat
  let magnitude : N := if signed then casesInt nat (.v "v") "n" (.v "n") (.v "n") else .v "v"
  defn (fitsName width signed) (.pi "_" domain prop) <|
    .lam "v" domain (ap (.c "Nat.le") [magnitude, max])

def fitsAll : List ProofKernel.Definition :=
  [8, 16, 32, 64, 128].flatMap fun w => [fits w false, fits w true]

/-- The definitions, each after those it names. -/
def definitions : List ProofKernel.Definition :=
  fitsAll ++ [modGo, divGo, natMod, natDiv, bitwiseGo, natLand, natLor, natXor, countOnes, bitLength, trailingZeros, order false, order true, negOfNat, subNatNat, neg, add, sub, mul, tdiv, tmod, pow2, toNat, shl, shr,
   intLand, intLor, intXor, intLnot, intShl, intShr, intFdivNat, toBits,
   boolNot, boolAnd, boolOr, boolXor, intBeq, intOrder false, intOrder true,
   beqSound, zeroLe, succLeSucc, layoutOf, layoutAlign, layoutSize, layoutLog, layoutCount, layoutFitsProof, bleSound, intBeqSound, intOrderSound false, intOrderSound true,
   natRefl "Nat.beq", natRefl "Nat.ble", beqComplete, bleStep, bleComplete, intBeqComplete,
   intOrderComplete false, intOrderComplete true,
   refute "Nat.beq" nat (eqT nat), refute "Nat.ble" nat natLe, refute "Int.beq" int (eqT int),
   refute "Int.ble" int (fun a b => ap (.c "Int.le") [a, b]),
   refute "Int.blt" int (fun a b => ap (.c "Int.lt") [a, b]), notEq true, notEq false,
   eqNe true, eqNe false, ofBits] ++
   Exported.merge NatLemmas.definitions LinLemmas.definitions

/-- A program with integer order and arithmetic. -/
def withIntegers (P : Program) : Program :=
  { P with definitions := definitions ++ P.definitions }

end Proverb.CoreSpec.Kernel.Integers
