import Proverb.CoreSpec.Kernel
import Proverb.CoreSpec.BoolLemmas
import Proverb.CoreSpec.VariantLemmas
import Proverb.CoreSpec.NatLemmas
import Proverb.CoreSpec.LinLemmas
import Proverb.CoreSpec.LayoutLemmas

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
  | .c n us => .constant n (us.map ProofKernel.Univ.num)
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

/-- What a value of `Prop.classical` says of its proposition, from the two
halves of its law (`logic.classical`), in the form every decider has:
`.sound` and `.complete` are the halves, and `.refute` follows. -/
def classicalLemmas : List ProofKernel.Definition :=
  let p : N := .v "p"
  let value := .app (.c "Prop.classical") p
  let half (side : String) := ap (.c side)
    [.pi "_" (isTrue value) p, .pi "_" p (isTrue value), .app (.c "Prop.classical.law") p]
  let lemma (name : String) (premise result : N) (proof : N) :=
    defn ("Prop.classical." ++ name) (.pi "p" prop (.pi "_" premise result))
      (.lam "p" prop (.lam "h" premise proof))
  [lemma "sound" (isTrue value) p (.app (half "And.left") (.v "h")),
   lemma "complete" p (isTrue value) (.app (half "And.right") (.v "h")),
   lemma "refute" (eqT bool value no) (notT p) <| .lam "x" p <|
     falseNeTrue <| ap (.c "Eq.rec" [0, 1])
       [bool, value, .lam "b" bool (.lam "_" (eqT bool value (.v "b")) (isTrue (.v "b"))),
        .app (half "And.right") (.v "x"), no, .v "h"]]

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

/-! ### Layout (RFC 0082 `mach.value`, D167, layout-bound-by-target)

A type's layout `Layout max` is its spare values (`layout.spare`) and a pair
`(k, m)` of naturals, its alignment `2^k` and its size `m * 2^k`, with a proof
that the size is at most `max` and the alignment at most `max + 1`. An enum may
use the spare values of a variant in the place of a tag (`Layout.enum`), so the
size of a type alone does not give the size of an enum around it. `max` is the target's largest size of a
value, `isize::MAX` (`2^(W-1) - 1` at pointer width `W`), as Rust bounds a
type's size, so that `size_of` and `align_of` have their results by
definition (`Kernel.primValue`).

A concrete type's layout is computed from its parts' by the definitions
below (`Kernel.layoutTerm`), by the rule the backends place values with
(`Proverb.CoreSpec.Layout`). A type parameter's is a variable of its own: a
proof about it knows that the alignment is a power of two and divides the
size, and that both fit the target. Where the computed size is over `max`
the layout is the empty one: the backends refuse such a type. -/

/-- `a <= b`, as `Nat.le`. -/
def nle (a b : N) : N := ap (.c "Nat.le") [a, b]
def nadd (a b : N) : N := ap (.c "Nat.add") [a, b]
def nmul (a b : N) : N := ap (.c "Nat.mul") [a, b]
def npow (k : N) : N := .app (.c "pow2") k

/-- What a layout `(k, m)` meets at `max`: its size and its alignment fit. -/
def layoutFits (max k m : N) : N :=
  ap (.c "And") [nle (nmul m (npow k)) max, nle (npow k) (succ max)]

/-- `fun m => layoutFits max k m`. -/
def layoutMid (max k : N) : N := .lam "m" nat (layoutFits max k (.v "m"))

/-- `fun k => Σ' m, layoutFits max k m`, under the binder `max`. -/
def layoutInner (max : N) : N :=
  .lam "k" nat (ap (.c "PSigma" [1, 0]) [nat, layoutMid max (.v "k")])

/-! Pairs whose second type doesn't depend on the first part. -/

def pairTy (A B : N) : N := ap (.c "PSigma" [1, 1]) [A, .lam "_" A B]
def pairMk (A B a b : N) : N := ap (.c "PSigma.mk" [1, 1]) [A, .lam "_" A B, a, b]
def pairFst (A B p : N) : N := ap (.c "PSigma.fst" [1, 1]) [A, .lam "_" A B, p]
def pairSnd (A B p : N) : N := ap (.c "PSigma.snd" [1, 1]) [A, .lam "_" A B, p]

/-- The spare values of a type (`layout.spare`), `(at, bytes, count, never)`:
a number of `bytes` bytes at the offset `at` has `count` patterns that no value
of the type has there. All three are 0 where there are none. Which patterns they are has no
part in a size. `never` says that the type has no values
(`layout.enum.absent`). -/
def spareTy : N := .c "Layout.Spare"
def spareLast : N := pairTy nat bool
def spareRest : N := pairTy nat spareLast
def spareMk (start bytes count never : N) : N :=
  pairMk nat spareRest start (pairMk nat spareLast bytes (pairMk nat bool count never))
def spareAt (s : N) : N := pairFst nat spareRest s
def spareBytes (s : N) : N := pairFst nat spareLast (pairSnd nat spareRest s)
def spareCount (s : N) : N := pairFst nat bool (pairSnd nat spareLast (pairSnd nat spareRest s))
def spareNever (s : N) : N := pairSnd nat bool (pairSnd nat spareLast (pairSnd nat spareRest s))
/-- No spare values. -/
def spareNone (never : N) : N := spareMk (.nat 0) (.nat 0) (.nat 0) never

def layoutSpareTy : ProofKernel.Definition :=
  defn "Layout.Spare" (.sort 1) (pairTy nat spareRest)

def layoutNiche : ProofKernel.Definition :=
  defn "Layout.niche" (.pi "at" nat (.pi "bytes" nat (.pi "count" nat (.pi "never" bool spareTy)))) <|
    .lam "at" nat <| .lam "bytes" nat <| .lam "count" nat <| .lam "never" bool <|
      spareMk (.v "at") (.v "bytes") (.v "count") (.v "never")

def layoutNothing : ProofKernel.Definition :=
  defn "Layout.nothing" spareTy (spareNone no)

/-- The spare values of a type, and a bit that records whether every layout used
to construct this one was in range (`bytes.value`). Its projected size
alone cannot distinguish a genuine empty value from a size overflow. -/
def statusTy : N := pairTy spareTy bool
def statusMk (spare fits : N) : N := pairMk spareTy bool spare fits
def statusSpare (s : N) : N := pairFst spareTy bool s
def statusFits (s : N) : N := pairSnd spareTy bool s
def either (a b : N) : N := casesBool bool a b yes
def bothFit (a b : N) : N := casesBool bool a no b

/-- `fun _ => Σ' k, Σ' m, layoutFits max k m`: size and alignment, which
remain bounded even when the limit was exceeded. -/
def layoutExtent (max : N) : N :=
  .lam "_" statusTy (ap (.c "PSigma" [1, 1]) [nat, layoutInner max])

/-- `Layout max`. -/
def layoutTy (max : N) : N := .app (.c "Layout") max

/-- The layout of the extent `e` with the spare values `spare`. -/
def layoutAs (max spare valid e : N) : N :=
  ap (.c "PSigma.mk" [1, 1]) [statusTy, layoutExtent max, statusMk spare valid, e]

/-- `(k, m)` with the proof `h` that it fits. -/
def layoutMk (max k m h : N) : N :=
  layoutAs max (.c "Layout.nothing") yes (ap (.c "PSigma.mk" [1, 1]) [nat, layoutInner max, k,
    ap (.c "PSigma.mk" [1, 0]) [nat, layoutMid max k, m, h]])

def layoutFamily : ProofKernel.Definition :=
  defn "Layout" (.pi "max" nat (.sort 1)) <|
    .lam "max" nat (ap (.c "PSigma" [1, 1]) [statusTy, layoutExtent (.v "max")])

/-- `f max l` for a layout `l`. -/
def ofLayout (name : String) (R body : N) : ProofKernel.Definition :=
  defn name (.pi "max" nat (.pi "l" (layoutTy (.v "max")) R)) <|
    .lam "max" nat (.lam "l" (layoutTy (.v "max")) body)

def layoutStatus (max l : N) : N := ap (.c "PSigma.fst" [1, 1]) [statusTy, layoutExtent max, l]

/-- The spare values of a type of the layout. -/
def layoutSpare : ProofKernel.Definition :=
  ofLayout "Layout.spare" spareTy (statusSpare (layoutStatus (.v "max") (.v "l")))

def inRangeOf (max l : N) : N := statusFits (layoutStatus max l)

/-- `layout_fits<T>()` is stronger than the bound on the computed size. -/
def layoutInRange : ProofKernel.Definition :=
  ofLayout "Layout.in_range" (.sort 0) (isTrue (inRangeOf (.v "max") (.v "l")))

def spareOf (max l : N) : N := ap (.c "Layout.spare") [max, l]
def extentOf (max l : N) : N := ap (.c "PSigma.snd" [1, 1]) [statusTy, layoutExtent max, l]

/-- Keep the range condition of a part even when the result uses no
storage for it. The computed extent and spare values do not change. -/
def layoutInherit : ProofKernel.Definition :=
  let (m, l) : N × N := (.v "max", .v "l")
  defn "Layout.inherit" (.pi "max" nat (.pi "ok" bool (.pi "l" (layoutTy m) (layoutTy m)))) <|
    .lam "max" nat <| .lam "ok" bool <| .lam "l" (layoutTy m) <|
      layoutAs m (spareOf m l) (bothFit (.v "ok") (inRangeOf m l)) (extentOf m l)

def inheritRange (max ok l : N) : N := ap (.c "Layout.inherit") [max, ok, l]

/-- The exponent `k` of a layout's alignment `2^k`. -/
def layoutLog : ProofKernel.Definition :=
  let max : N := .v "max"
  ofLayout "Layout.log" nat (ap (.c "PSigma.fst" [1, 1]) [nat, layoutInner max, extentOf max (.v "l")])

def logOf (max l : N) : N := ap (.c "Layout.log") [max, l]
def restOf (max l : N) : N := ap (.c "PSigma.snd" [1, 1]) [nat, layoutInner max, extentOf max l]

/-- The count `m` of a layout's size `m * 2^k`. -/
def layoutCount : ProofKernel.Definition :=
  let max : N := .v "max"
  ofLayout "Layout.count" nat (ap (.c "PSigma.fst" [1, 0]) [nat, layoutMid max (logOf max (.v "l")), restOf max (.v "l")])

/-- `Layout.align max l` is `pow2 (Layout.log max l)` by definition, so that
a proof can state that the alignment is a power of two. -/
def layoutAlign : ProofKernel.Definition :=
  ofLayout "Layout.align" nat (npow (logOf (.v "max") (.v "l")))

/-- `Layout.size max l` is `Layout.count max l * Layout.align max l` by
definition, so that a proof can state that the alignment divides the
size. -/
def layoutSize : ProofKernel.Definition :=
  ofLayout "Layout.size" nat
    (nmul (ap (.c "Layout.count") [.v "max", .v "l"]) (ap (.c "Layout.align") [.v "max", .v "l"]))

/-- `Layout.size max l <= max` and `Layout.align max l <= max + 1`. -/
def layoutFitsProof : ProofKernel.Definition :=
  let max : N := .v "max"
  let l : N := .v "l"
  ofLayout "Layout.fits"
    (ap (.c "And") [nle (ap (.c "Layout.size") [max, l]) max, nle (ap (.c "Layout.align") [max, l]) (succ max)])
    (ap (.c "PSigma.snd" [1, 0]) [nat, layoutMid max (logOf max l), restOf max l])

/-- The layout of a type without bytes, `(0, 0)`: its size `0 * 1` is at
most `max`, and its alignment 1 at most `max + 1`. -/
def layoutZero : ProofKernel.Definition :=
  let max : N := .v "max"
  defn "Layout.zero" (.pi "max" nat (layoutTy max)) <|
    .lam "max" nat <| layoutMk max (.nat 0) (.nat 0)
      (ap (.c "And.intro")
        [nle (nmul (.nat 0) (npow (.nat 0))) max, nle (npow (.nat 0)) (succ max),
         .app (.c "Nat.zero_le") max,
         ap (.c "Nat.succ_le_succ") [.c "Nat.zero", max, .app (.c "Nat.zero_le") max]])

/-- Overflow has the extent of an empty value but fails `layout_fits`. -/
def layoutOverflow : ProofKernel.Definition :=
  defn "Layout.overflow" (.pi "max" nat (layoutTy (.v "max"))) <|
    .lam "max" nat (inheritRange (.v "max") no (.app (.c "Layout.zero") (.v "max")))

/-- `(k, m)` where it fits, else the extent is empty. -/
def layoutMake : ProofKernel.Definition :=
  let (max, k, m) : N × N × N := (.v "max", .v "k", .v "m")
  let (size, align, top) := (nmul m (npow k), npow k, succ max)
  let zero : N := .app (.c "Layout.overflow") max
  -- `if h : Nat.ble a b = true then yes h else zero`
  let given (a b : N) (h : String) (y : N) : N :=
    let test := ap (.c "Nat.ble") [a, b]
    .app (ap (.c "Bool.rec" [1]) [.lam "b" bool (.pi "_" (eqT bool test (.v "b")) (layoutTy max)),
        .lam "_" (eqT bool test no) zero, .lam h (isTrue test) y, test])
      (reflT bool test)
  let sound (a b h : N) := ap (.c "Nat.ble.sound") [a, b, h]
  defn "Layout.make" (.pi "max" nat (.pi "k" nat (.pi "m" nat (layoutTy max)))) <|
    .lam "max" nat <| .lam "k" nat <| .lam "m" nat <|
      given size max "h1" <| given align top "h2" <|
        layoutMk max k m (ap (.c "And.intro")
          [nle size max, nle align top, sound size max (.v "h1"), sound align top (.v "h2")])

/-- A value as large as it is aligned, `2^k`. -/
def layoutScalar : ProofKernel.Definition :=
  defn "Layout.scalar" (.pi "max" nat (.pi "k" nat (layoutTy (.v "max")))) <|
    .lam "max" nat <| .lam "k" nat <| ap (.c "Layout.make") [.v "max", .v "k", .nat 1]

/-- The layout `l` with the spare values `spare`, unless it has no bytes or
they are none. -/
def layoutSpared : ProofKernel.Definition :=
  let (max, s, l) : N × N × N := (.v "max", .v "spare", .v "l")
  let none := spareNone (spareNever s)
  defn "Layout.spared" (.pi "max" nat (.pi "spare" spareTy (.pi "l" (layoutTy max) (layoutTy max)))) <|
    .lam "max" nat <| .lam "spare" spareTy <| .lam "l" (layoutTy max) <|
      layoutAs max (casesNat spareTy (ap (.c "Layout.count") [max, l]) none "_"
          (casesNat spareTy (spareCount s) none "_" s))
        (inRangeOf max l) (extentOf max l)

def spared (max spare l : N) : N := ap (.c "Layout.spared") [max, spare, l]

/-- The layout `l` without spare values: what lies in a cell gives none
(`cell.bytes`). -/
def layoutBare : ProofKernel.Definition :=
  let (max, l) : N × N := (.v "max", .v "l")
  ofLayout "Layout.bare" (layoutTy max)
    (layoutAs max (spareNone (spareNever (spareOf max l))) (inRangeOf max l) (extentOf max l))

/-- The layout of a type without values, such as `!`. -/
def layoutNever : ProofKernel.Definition :=
  let max : N := .v "max"
  defn "Layout.never" (.pi "max" nat (layoutTy max)) <|
    .lam "max" nat (layoutAs max (spareNone yes) yes (extentOf max (.app (.c "Layout.zero") max)))

/-- A slice parameter still occupies a pair of words. Its range
condition, including at a trait's abstract Self, is the element's:
no value of the element type is stored in the descriptor. -/
def layoutSlice : ProofKernel.Definition :=
  let m : N := .v "max"
  defn "Layout.slice" (.pi "max" nat (.pi "elem" (layoutTy m) (.pi "descriptor" (layoutTy m) (layoutTy m)))) <|
    .lam "max" nat <| .lam "elem" (layoutTy m) <| .lam "descriptor" (layoutTy m) <|
      layoutAs m (spareOf m (.v "descriptor")) (inRangeOf m (.v "elem")) (extentOf m (.v "descriptor"))

/-- One pointer, of `2^k` bytes, which is never null. -/
def layoutPointer : ProofKernel.Definition :=
  defn "Layout.pointer" (.pi "max" nat (.pi "k" nat (layoutTy (.v "max")))) <|
    .lam "max" nat <| .lam "k" nat <|
      spared (.v "max") (spareMk (.nat 0) (npow (.v "k")) (.nat 1) no) (ap (.c "Layout.scalar") [.v "max", .v "k"])

/-- `n` elements of the layout `l`: `n` times its size, aligned as it, or to
1 where the size is 0. The spare values are those of element 0. -/
def layoutArray : ProofKernel.Definition :=
  let (max, l) : N × N := (.v "max", .v "l")
  let count := nmul (.v "n") (ap (.c "Layout.count") [max, l])
  defn "Layout.array" (.pi "max" nat (.pi "l" (layoutTy max) (.pi "n" nat (layoutTy max)))) <|
    .lam "max" nat <| .lam "l" (layoutTy max) <| .lam "n" nat <|
      let s := spareOf max l
      let never := casesNat bool (.v "n") no "_" (spareNever s)
      inheritRange max (inRangeOf max l) <| spared max (spareMk (spareAt s) (spareBytes s) (spareCount s) never) <|
        casesNat (layoutTy max) count (.app (.c "Layout.zero") max) "p"
          (ap (.c "Layout.make") [max, logOf max l, succ (.v "p")])

/-- The successful branch of Layout.make, abstracted over its tests. -/
def layoutPass (max k m : N) : N :=
  let (size, align, top) := (nmul m (npow k), npow k, succ max)
  let (a, b) := (ap (.c "Nat.ble") [size, max], ap (.c "Nat.ble") [align, top])
  .lam "h" (isTrue a) <| .lam "g" (isTrue b) <|
    layoutMk max k m (ap (.c "And.intro")
      [nle size max, nle align top, ap (.c "Nat.ble.sound") [size, max, .v "h"],
       ap (.c "Nat.ble.sound") [align, top, .v "g"]])

/-- A successful pair of bounds checks leaves exactly the proposed
size. The proof is independent of the proof fields of the extent. -/
def layoutMadeSize (bound : Bool) (nonempty : Bool := false) : ProofKernel.Definition :=
  let (max, k, m) : N × N × N := (.v "max", .v "k", .v "m")
  let (size, align, top) := (nmul m (npow k), npow k, succ max)
  let (a, b) := (ap (.c "Nat.ble") [size, max], ap (.c "Nat.ble") [align, top])
  let pass := layoutPass max k m
  let made := ap (.c "Layout.make") [max, k, m]
  if nonempty then
    let actual := ap (.c "Layout.size") [max, made]
    defn "Layout.nonempty_size"
      (.pi "max" nat <| .pi "k" nat <| .pi "m" nat <|
        .pi "_" (notT (eqT nat actual (.nat 0))) (eqT nat actual size)) <|
      .lam "max" nat <| .lam "k" nat <| .lam "m" nat <|
        ap (.c "Layout.nonempty_made") [layoutTy max, .app (.c "Layout.size") max, a, b,
          .app (.c "Layout.overflow") max, pass, size,
          reflT nat (.nat 0), .lam "_" (isTrue a) (.lam "_" (isTrue b) (reflT nat size))]
  else if bound then
    defn "Layout.bound_size"
      (.pi "max" nat <| .pi "k" nat <| .pi "m" nat <| nle (ap (.c "Layout.size") [max, made]) size) <|
      .lam "max" nat <| .lam "k" nat <| .lam "m" nat <|
        ap (.c "Layout.made_le") [layoutTy max, .app (.c "Layout.size") max, a, b,
          .app (.c "Layout.overflow") max, pass, size,
          reflT nat (.nat 0), .lam "_" (isTrue a) (.lam "_" (isTrue b) (reflT nat size))]
  else
    defn "Layout.made_size"
      (.pi "max" nat <| .pi "k" nat <| .pi "m" nat <|
        .pi "_" (isTrue (inRangeOf max made)) (eqT nat (ap (.c "Layout.size") [max, made]) size)) <|
      .lam "max" nat <| .lam "k" nat <| .lam "m" nat <|
        ap (.c "Layout.checked_size") [layoutTy max, .lam "l" (layoutTy max) (inRangeOf max (.v "l")),
          .app (.c "Layout.size") max, a, b, .app (.c "Layout.overflow") max, pass, size,
          reflT bool no, .lam "_" (isTrue a) (.lam "_" (isTrue b) (reflT nat size))]

/-- Over the actual layout, including the zero and overflow cases. -/
def layoutArraySize : ProofKernel.Definition :=
  let (max, l, n) : N × N × N := (.v "max", .v "l", .v "n")
  let k := logOf max l
  let arr := ap (.c "Layout.array") [max, l, n]
  let size := fun a => ap (.c "Layout.size") [max, a]
  defn "Layout.array_size"
    (.pi "max" nat <| .pi "l" (layoutTy max) <| .pi "n" nat <|
      .pi "_" (isTrue (inRangeOf max arr)) <|
        ap (.c "And") [isTrue (inRangeOf max l), eqT nat (size arr) (nmul n (size l))]) <|
    .lam "max" nat <| .lam "l" (layoutTy max) <| .lam "n" nat <|
      ap (.c "Layout.repeat_size")
        [layoutTy max, .lam "x" (layoutTy max) (inRangeOf max (.v "x")), .app (.c "Layout.size") max,
         .app (.c "Layout.zero") max, ap (.c "Layout.make") [max, k], npow k, reflT nat (.nat 0),
         ap (.c "Layout.made_size") [max, k], n, ap (.c "Layout.count") [max, l], inRangeOf max l]

/-- A nonempty representation of a repeated element still has
the product width, even when the element contains an oversized part. -/
def layoutNonemptyArray : ProofKernel.Definition :=
  let (max, l, n) : N × N × N := (.v "max", .v "l", .v "n")
  let k := logOf max l
  let size := fun a => ap (.c "Layout.size") [max, a]
  let actual := size (ap (.c "Layout.array") [max, l, n])
  defn "Layout.nonempty_array"
    (.pi "max" nat <| .pi "l" (layoutTy max) <| .pi "n" nat <|
      .pi "_" (notT (eqT nat actual (.nat 0))) (eqT nat actual (nmul n (size l)))) <|
    .lam "max" nat <| .lam "l" (layoutTy max) <| .lam "n" nat <|
      ap (.c "Layout.nonempty_repeat")
        [layoutTy max, .app (.c "Layout.size") max, .app (.c "Layout.zero") max,
         ap (.c "Layout.make") [max, k], npow k, reflT nat (.nat 0),
         ap (.c "Layout.nonempty_size") [max, k], n, ap (.c "Layout.count") [max, l]]

/-- Equal sizes and alignments imply equal array sizes, including
when the common extent exceeds the target limit. -/
def layoutSameArray : ProofKernel.Definition :=
  let (max, l, r, n) : N × N × N × N := (.v "max", .v "l", .v "r", .v "n")
  let size := fun a => ap (.c "Layout.size") [max, a]
  let align := fun a => ap (.c "Layout.align") [max, a]
  let array := fun a => ap (.c "Layout.array") [max, a, n]
  let clipped (a : N) : N :=
    let k := logOf max a
    let m : N := .v "m"
    let width := nmul m (npow k)
    let fits := ap (.c "Nat.ble") [width, max]
    let aligned := ap (.c "Nat.ble") [npow k, succ max]
    let law := ap (.c "Layout.made_clipped")
      [layoutTy max, .app (.c "Layout.size") max, fits, aligned, .app (.c "Layout.overflow") max,
       layoutPass max k m, width, reflT nat (.nat 0),
       .lam "_" (isTrue fits) (.lam "_" (isTrue aligned) (reflT nat width))]
    ap (.c "Layout.clipped_array")
      [layoutTy max, .app (.c "Layout.size") max, .app (.c "Layout.zero") max, max, npow k,
       ap (.c "Layout.make") [max, k], reflT nat (.nat 0), .lam "m" nat law, n,
       ap (.c "Layout.count") [max, a]]
  defn "Layout.same_array"
    (.pi "max" nat <| .pi "l" (layoutTy max) <| .pi "r" (layoutTy max) <| .pi "n" nat <|
      .pi "_" (eqT nat (size l) (size r)) <| .pi "_" (eqT nat (align l) (align r))
        (eqT nat (size (array l)) (size (array r)))) <|
    .lam "max" nat <| .lam "l" (layoutTy max) <| .lam "r" (layoutTy max) <| .lam "n" nat <|
      ap (.c "Layout.same_size") [max, size l, size r, align l, align r, n,
        size (array l), size (array r), clipped l, clipped r]

/-- Parts being placed, `(bytes, k, lead, spare)`: the bytes used so far, the
exponent of the largest alignment, one more than the exponent of the alignment
of the first part that has bytes, or 0 without one, and the spare values of the part that has
the most of them, with whether a part has no values. -/
def partsTy : N := .c "Layout.Parts"
def partsInner : N := pairTy nat statusTy
def partsOuter : N := pairTy nat partsInner
def partsMk (bytes k lead spare valid : N) : N :=
  pairMk nat partsOuter bytes (pairMk nat partsInner k (pairMk nat statusTy lead (statusMk spare valid)))
def partsBytes (p : N) : N := pairFst nat partsOuter p
def partsRest (p : N) : N := pairSnd nat partsOuter p
def partsLog (p : N) : N := pairFst nat partsInner (partsRest p)
def partsLead (p : N) : N := pairFst nat statusTy (pairSnd nat partsInner (partsRest p))
def partsStatus (p : N) : N := pairSnd nat statusTy (pairSnd nat partsInner (partsRest p))
def partsSpare (p : N) : N := statusSpare (partsStatus p)
def partsInRange (p : N) : N := statusFits (partsStatus p)

def layoutParts : ProofKernel.Definition :=
  defn "Layout.Parts" (.sort 1) (pairTy nat partsOuter)

/-- How many times `2^k` covers `n` bytes. -/
def units (n k : N) : N := ap (.c "Nat.div") [ap (.c "Nat.sub") [nadd n (npow k), .nat 1], npow k]
def larger (a b : N) : N := casesBool nat (ap (.c "Nat.ble") [a, b]) a b

/-- Parts that use `bytes` so far, `2^k` their largest alignment. -/
def layoutPlaced : ProofKernel.Definition :=
  defn "Layout.placed" (.pi "bytes" nat (.pi "k" nat (.pi "lead" nat (.pi "spare" spareTy partsTy)))) <|
    .lam "bytes" nat <| .lam "k" nat <| .lam "lead" nat <| .lam "spare" spareTy <|
      partsMk (.v "bytes") (.v "k") (.v "lead") (.v "spare") yes

def countOf (max l : N) : N := ap (.c "Layout.count") [max, l]

/-- `yes` where the size of the layout `l` is not 0, else `none`. -/
def ifBytes (R max l none yes : N) : N := casesNat R (countOf max l) none "_" yes

/-- Where a part of the layout `l` goes after `p`. -/
def nextAt (max p l : N) : N :=
  let k := logOf max l
  nmul (units (partsBytes p) k) (npow k)

/-- `p`, then a part of the layout `l`, by `place`, with the spare values `spare`. -/
def withPart (name : String) (place : N → N → N → N) (lead spare : N → N → N → N) : ProofKernel.Definition :=
  let (max, p, l) : N × N × N := (.v "max", .v "p", .v "l")
  defn name (.pi "max" nat (.pi "p" partsTy (.pi "l" (layoutTy max) partsTy))) <|
    .lam "max" nat <| .lam "p" partsTy <| .lam "l" (layoutTy max) <|
      partsMk (place (partsBytes p) (logOf max l) (ap (.c "Layout.size") [max, l]))
        (larger (partsLog p) (logOf max l)) (lead max p l) (spare max p l)
        (bothFit (partsInRange p) (inRangeOf max l))

/-- The next field: at the next multiple of its alignment. The first of the
fields with the most spare values gives those of all. -/
def layoutField : ProofKernel.Definition :=
  withPart "Layout.field" (fun bytes k size => nadd (nmul (units bytes k) (npow k)) size)
    (fun max p l => casesNat nat (partsLead p) (ifBytes nat max l (.nat 0) (succ (logOf max l))) "_" (partsLead p))
    fun max p l =>
      let (s, t) := (partsSpare p, spareOf max l)
      let pick (a b : N) : N := casesBool nat (nble (succ (spareCount s)) (spareCount t)) a b
      spareMk (pick (spareAt s) (nadd (nextAt max p l) (spareAt t))) (pick (spareBytes s) (spareBytes t))
        (pick (spareCount s) (spareCount t)) (either (spareNever s) (spareNever t))

/-- A layout whose size is the offset of the next field after `p`.
Use the record's entire layout for the size limit and the next field's
alignment for rounding. `Layout.fits` then bounds the result as for size. -/
def layoutOffset : ProofKernel.Definition :=
  let (max, p, l, record) : N × N × N × N := (.v "max", .v "p", .v "l", .v "record")
  let k := logOf max l
  let start := nmul (units (partsBytes p) k) (npow k)
  defn "Layout.offset" (.pi "max" nat (.pi "p" partsTy (.pi "l" (layoutTy max)
      (.pi "record" (layoutTy max) (layoutTy max))))) <|
    .lam "max" nat <| .lam "p" partsTy <| .lam "l" (layoutTy max) <| .lam "record" (layoutTy max) <|
      -- A leading field has offset zero even before the record is known.
      ap (.c "Layout.make") [max, .nat 0, casesNat nat (partsBytes p) (.nat 0) "_"
        (ifBytes nat max record (.nat 0) start)]


/-- The prefix `p` fits within the completed record `r`. This is a
proof obligation; no extra data goes in the layout. -/
def prefixBound (m p r : N) : N :=
  ap (.c "And") [isTrue (partsInRange p), nle (partsBytes p) (ap (.c "Layout.size") [m, r])]

/-- A prefix of identical fields. The whole record uses Layout.array,
while offset_of still places fields one at a time. -/
def uniformPrefix (m p l i : N) : N :=
  ap (.c "And") [isTrue (partsInRange p),
    eqT nat (partsBytes p) (nmul i (ap (.c "Layout.size") [m, l]))]

def layoutUniform (finish : Bool) : ProofKernel.Definition :=
  let (m, p, l, i, n) : N × N × N × N × N := (.v "max", .v "p", .v "l", .v "i", .v "n")
  let size := fun x => ap (.c "Layout.size") [m, x]
  let arr := ap (.c "Layout.array") [m, l, n]
  let full := ap (.c "Layout.field") [m, p, l]
  let valid := isTrue (inRangeOf m arr)
  let prev := uniformPrefix m p l i
  let sizes := ap (.c "Layout.array_size") [m, l, n, .v "h"]
  defn (if finish then "Layout.uniform_bound" else "Layout.uniform_next")
    (.pi "max" nat <| .pi "p" partsTy <| .pi "l" (layoutTy m) <| .pi "i" nat <| .pi "n" nat <|
      .pi "_" valid <| .pi "_" prev <|
        if finish then .pi "_" (nle i n) (prefixBound m p arr)
        else uniformPrefix m full l (succ i)) <|
    .lam "max" nat <| .lam "p" partsTy <| .lam "l" (layoutTy m) <| .lam "i" nat <| .lam "n" nat <|
      .lam "h" valid <| .lam "prev" prev <|
        if finish then ap (.c "Layout.uniform_end")
          [partsBytes p, size l, i, n, size arr, partsInRange p, inRangeOf m l, .v "prev", sizes]
        else ap (.c "Layout.uniform_step")
          [partsBytes p, logOf m l, countOf m l, i, partsInRange p, inRangeOf m l, .v "prev",
           ap (.c "And.left") [isTrue (inRangeOf m l), eqT nat (size arr) (nmul n (size l)), sizes]]

/-- The byte offset of field i in a record of n equal fields. Use the
    same prefix and size limit as a general record. -/
def layoutUniformOffset : ProofKernel.Definition :=
  let (m, p, l, i, n) : N × N × N × N × N := (.v "max", .v "p", .v "l", .v "i", .v "n")
  let size := fun x => ap (.c "Layout.size") [m, x]
  let arr := ap (.c "Layout.array") [m, l, n]
  let valid := isTrue (inRangeOf m arr)
  let prev := uniformPrefix m p l i
  let offset := ap (.c "Layout.offset") [m, p, l, arr]
  let k := logOf m l
  let start := nmul (units (partsBytes p) k) (npow k)
  let atByte := casesNat nat (partsBytes p) (.nat 0) "_" (ifBytes nat m arr (.nat 0) start)
  let haveOffset := ap (.c "Layout.made_offset")
    [layoutTy m, .app (.c "Layout.size") m, m, atByte, .app (.c "Layout.overflow") m,
     layoutPass m (.nat 0) atByte,
     .lam "_" (isTrue (nble (nmul atByte (.nat 1)) m))
       (.lam "_" (isTrue (nble (.nat 1) (succ m))) (reflT nat (nmul atByte (.nat 1))))]
  let bound := ap (.c "Layout.uniform_bound") [m, p, l, i, n, .v "h", .v "prev", .v "le"]
  let ok := isTrue (partsInRange p)
  let atIndex := eqT nat (partsBytes p) (nmul i (size l))
  let top := nle (ap (.c "Layout.align") [m, arr]) (succ m)
  defn "Layout.uniform_offset"
    (.pi "max" nat <| .pi "p" partsTy <| .pi "l" (layoutTy m) <| .pi "i" nat <| .pi "n" nat <|
      .pi "_" valid <| .pi "_" prev <| .pi "_" (nle i n) (eqT nat (size offset) (nmul i (size l)))) <|
    .lam "max" nat <| .lam "p" partsTy <| .lam "l" (layoutTy m) <| .lam "i" nat <| .lam "n" nat <|
      .lam "h" valid <| .lam "prev" prev <| .lam "le" (nle i n) <|
        ap (.c "Layout.uniform_offset_eq") [partsBytes p, k, countOf m l, i, countOf m arr,
          ap (.c "Layout.align") [m, arr], m, size offset,
          ap (.c "And.right") [ok, atIndex, .v "prev"],
          ap (.c "And.right") [ok, nle (partsBytes p) (size arr), bound],
          ap (.c "And.left") [nle (size arr) m, top, ap (.c "Layout.fits") [m, arr]],
          haveOffset]

def layoutWholeBound : ProofKernel.Definition :=
  let (m, p) : N × N := (.v "max", .v "p")
  let r := ap (.c "Layout.whole") [m, p]
  let k := partsLog p
  let u := units (partsBytes p) k
  let made := ap (.c "Layout.make") [m, k, u]
  defn "Layout.whole_bound"
    (.pi "max" nat <| .pi "p" partsTy <|
      .pi "_" (isTrue (inRangeOf m r)) (prefixBound m p r)) <|
    .lam "max" nat <| .lam "p" partsTy <|
      ap (.c "Layout.finish") [partsInRange p, inRangeOf m made, partsBytes p, k,
        ap (.c "Layout.size") [m, made], ap (.c "Layout.made_size") [m, k, u]]

/-- A prefix ending with field `l`: keep the preceding prefix or take
the bounds of that field, using the same offset as offset_of!. -/
def layoutFieldBound (last : Bool) : ProofKernel.Definition :=
  let (m, p, l, r) : N × N × N × N := (.v "max", .v "p", .v "l", .v "r")
  let k := logOf m l
  let full := ap (.c "Layout.field") [m, p, l]
  let size := fun x => ap (.c "Layout.size") [m, x]
  let offset := ap (.c "Layout.offset") [m, p, l, r]
  let start := nmul (units (partsBytes p) k) (npow k)
  let atByte := casesNat nat (partsBytes p) (.nat 0) "_" (ifBytes nat m r (.nat 0) start)
  let ok := prefixBound m full r
  let field := ap (.c "And") [isTrue (inRangeOf m l), nle (nadd (size offset) (size l)) (size r)]
  let args := [partsInRange p, inRangeOf m l, partsBytes p, k, size l, size r]
  defn (if last then "Layout.field_bound" else "Layout.before")
    (.pi "max" nat <| .pi "p" partsTy <| .pi "l" (layoutTy m) <| .pi "r" (layoutTy m) <|
      .pi "_" ok (if last then field else prefixBound m p r)) <|
    .lam "max" nat <| .lam "p" partsTy <| .lam "l" (layoutTy m) <| .lam "r" (layoutTy m) <|
      if last then .lam "h" ok <| ap (.c "Layout.inside")
        (args ++ [countOf m r, size offset, .v "h", ap (.c "Layout.bound_size") [m, .nat 0, atByte]])
      else ap (.c "Layout.previous") args

/-- One more variant: in the same bytes. -/
def layoutVariant : ProofKernel.Definition :=
  withPart "Layout.variant" (fun bytes _ size => larger bytes size) (fun _ _ _ => .nat 0) fun _ _ _ => spareNone no

/-- The layout of the parts `p`, by `whole`. -/
def ofParts (name : String) (whole : N → N → N → N → N) : ProofKernel.Definition :=
  let (max, p) : N × N := (.v "max", .v "p")
  defn name (.pi "max" nat (.pi "p" partsTy (layoutTy max))) <|
    .lam "max" nat <| .lam "p" partsTy <|
      inheritRange max (partsInRange p) (whole max (partsBytes p) (partsLog p) (partsSpare p))

/-- A struct of the fields, a tuple, or a union of the variants: the bytes
rounded up to the largest alignment. -/
def layoutWhole : ProofKernel.Definition :=
  ofParts "Layout.whole" fun max bytes k spare =>
    spared max spare (ap (.c "Layout.make") [max, k, units bytes k])

/-! #### Enums (`layout.enum`)

`Kernel.layoutTerm` applies `Layout.scan`, `Layout.beside` and `Layout.after` to
the variants in order, each on what the one before gives, and `Layout.enum`
chooses the layout. A variant is the parts of its fields, placed from offset 0. -/

/-- After some variants, `(held, heldAt, log, present, sole, low, high, valid)`: the
largest variant as a struct, the last of several, and its position; the exponent
of the largest alignment; how many variants are present, and the last of them; one more than the
position of the first variant that can have values, or 0 without one, and the position of the
last; whether all are in range. -/
def scanTypes (max : N) : List N := [layoutTy max, nat, nat, nat, layoutTy max, nat, nat]
def nested : List N → N
  | [] => bool
  | t :: ts => pairTy t (nested ts)
def nestedMk : List N → List N → N → N
  | t :: ts, x :: xs, last => pairMk t (nested ts) x (nestedMk ts xs last)
  | _, _, last => last
/-- Part `i` of a nested pair. -/
def part : List N → Nat → N → N
  | t :: ts, 0, p => pairFst t (nested ts) p
  | t :: ts, i + 1, p => part ts i (pairSnd t (nested ts) p)
  | [], _, p => p

def scanTy (max : N) : N := .app (.c "Layout.Scan") max
def scanPart (max : N) (i : Nat) (st : N) : N := part (scanTypes max) i st

def layoutScanTy : ProofKernel.Definition :=
  defn "Layout.Scan" (.pi "max" nat (.sort 1)) (.lam "max" nat (nested (scanTypes (.v "max"))))

def wholeOf (max p : N) : N := ap (.c "Layout.whole") [max, p]

/-- Before the first variant. -/
def layoutScanned : ProofKernel.Definition :=
  let max : N := .v "max"
  let zero : N := .app (.c "Layout.zero") max
  defn "Layout.scanned" (.pi "max" nat (scanTy max)) <| .lam "max" nat <|
    nestedMk (scanTypes max) [zero, .nat 0, .nat 0, .nat 0, .app (.c "Layout.never") max, .nat 0, .nat 0] yes

/-- `none` of a variant that is absent (`layout.enum.absent`), else `some`. -/
def ifPresent (R p absent present : N) : N :=
  casesBool R (spareNever (partsSpare p)) present (casesNat R (partsBytes p) absent "_" present)

/-- The variant `p` at position `i`. -/
def layoutScan : ProofKernel.Definition :=
  let (max, st, p, i) : N × N × N × N := (.v "max", .v "st", .v "p", .v "i")
  let w := wholeOf max p
  let now (i : Nat) := scanPart max i st
  let size (l : N) : N := ap (.c "Layout.size") [max, l]
  let most := nble (size (now 0)) (size w)
  let never := spareNever (partsSpare p)
  defn "Layout.scan" (.pi "max" nat (.pi "st" (scanTy max) (.pi "p" partsTy (.pi "i" nat (scanTy max))))) <|
    .lam "max" nat <| .lam "st" (scanTy max) <| .lam "p" partsTy <| .lam "i" nat <|
      nestedMk (scanTypes max)
        [casesBool (layoutTy max) most (now 0) w, casesBool nat most (now 1) i, larger (now 2) (logOf max w),
         ifPresent nat p (now 3) (succ (now 3)), ifPresent (layoutTy max) p (now 4) w,
         casesBool nat never (casesNat nat (now 5) (succ i) "_" (now 5)) (now 5),
         casesBool nat never i (now 6)]
        (bothFit (part (scanTypes max) 7 st) (inRangeOf max w))

/-- The variants beside the spare values of the one that `Layout.scan` holds,
`(from, to, fits)`: one more than the position of the first that is present, or
0 without one, the position of the last, and whether all fit. -/
def besideTypes : List N := [nat, nat]
def besideTy : N := .c "Layout.Beside"
def layoutBesideTy : ProofKernel.Definition := defn "Layout.Beside" (.sort 1) (nested besideTypes)
def layoutBesideNone : ProofKernel.Definition :=
  defn "Layout.beside_none" besideTy (nestedMk besideTypes [.nat 0, .nat 0] yes)

def layoutBeside : ProofKernel.Definition :=
  let (max, st, b, p, i) : N × N × N × N × N := (.v "max", .v "st", .v "b", .v "p", .v "i")
  let w := wholeOf max p
  let now (i : Nat) := part besideTypes i b
  let size (l : N) : N := ap (.c "Layout.size") [max, l]
  let held := scanPart max 0 st
  let s := spareOf max held
  let up (n k : N) := nmul (units n k) (npow k)
  let moved := up (nadd (spareAt s) (spareBytes s)) (logOf max w)
  let inside := either (nble (size w) (spareAt s))
    (nble (nadd moved (size w)) (up (size held) (scanPart max 2 st)))
  defn "Layout.beside" (.pi "max" nat (.pi "st" (scanTy max) (.pi "b" besideTy (.pi "p" partsTy (.pi "i" nat besideTy))))) <|
    .lam "max" nat <| .lam "st" (scanTy max) <| .lam "b" besideTy <| .lam "p" partsTy <| .lam "i" nat <|
      casesBool besideTy (ap (.c "Nat.beq") [scanPart max 1 st, i])
        (nestedMk besideTypes
          [ifPresent nat p (now 0) (casesNat nat (now 0) (succ i) "_" (now 0)), ifPresent nat p (now 1) i]
          (bothFit (now 2) inside))
        b

/-- The variants after a tag, `(bytes, k, lead)`: where the last byte of any of
them ends, the exponent of the largest alignment, and one more than the
smallest exponent of the alignment of a first field, or 0 if none has bytes.
`q` is the variant placed after the tag, and `p` from offset 0. -/
def afterTy : N := .c "Layout.After"
def afterRest : N := pairTy nat nat
def layoutAfterTy : ProofKernel.Definition := defn "Layout.After" (.sort 1) (pairTy nat afterRest)
def afterMk (bytes k lead : N) : N := pairMk nat afterRest bytes (pairMk nat nat k lead)
def afterBytes (a : N) : N := pairFst nat afterRest a
def afterLog (a : N) : N := pairFst nat nat (pairSnd nat afterRest a)
def afterLead (a : N) : N := pairSnd nat nat (pairSnd nat afterRest a)

/-- Nothing yet after a tag of `2^t` bytes. -/
def layoutTag : ProofKernel.Definition :=
  defn "Layout.tag" (.pi "t" nat afterTy) (.lam "t" nat (afterMk (npow (.v "t")) (.v "t") (.nat 0)))

def layoutAfter : ProofKernel.Definition :=
  let (max, a, p, q) : N × N × N × N := (.v "max", .v "a", .v "p", .v "q")
  let (x, y) := (afterLead a, partsLead q)
  -- a variant over the largest size counts as one without bytes
  let smaller := casesNat nat x y "_" (casesNat nat y x "_" (casesBool nat (nble x y) y x))
  let of (yes no : N) : N := ifBytes nat max (wholeOf max p) no yes
  defn "Layout.after" (.pi "max" nat (.pi "a" afterTy (.pi "p" partsTy (.pi "q" partsTy afterTy)))) <|
    .lam "max" nat <| .lam "a" afterTy <| .lam "p" partsTy <| .lam "q" partsTy <|
      afterMk (of (larger (afterBytes a) (partsBytes q)) (afterBytes a))
        (of (larger (afterLog a) (partsLog q)) (afterLog a)) (of smaller x)

/-- The exponent of the size of the tag, which has to hold the position of the last variant
that can have values. -/
def layoutTagLog : ProofKernel.Definition :=
  let (max, high) : N × N := (.v "max", scanPart (.v "max") 6 (.v "st"))
  defn "Layout.tag_log" (.pi "max" nat (.pi "st" (scanTy max) nat)) <|
    .lam "max" nat <| .lam "st" (scanTy max) <|
      casesBool nat (nble (.nat 256) high) (.nat 0) (casesBool nat (nble (.nat 65536) high) (.nat 1) (.nat 2))

/-- The layout of an enum (`layout.enum`): that of its one variant that is present, else with
a tag of `2^t` bytes, or in the spare values of the largest variant where that is smaller or as large
with more spare values left. `i64` and `i128` say whether an integer of 64 and one of 128 bits is
aligned to its size, so that the tag may grow to it. -/
def layoutEnum : ProofKernel.Definition :=
  let (max, st, b, a, t) : N × N × N × N × N := (.v "max", .v "st", .v "b", .v "a", .v "t")
  let R := layoutTy max
  let now (i : Nat) := scanPart max i st
  let (held, log, low, high) := (now 0, now 2, now 5, now 6)
  let never := casesNat bool low yes "_" no
  let s := spareOf max held
  let up (units k : N) := nmul units (npow k)
  -- in spare values
  let n := ap (.c "Nat.sub") [ap (.c "Nat.add") [part besideTypes 1 b, .nat 2], part besideTypes 0 b]
  let left := ap (.c "Nat.sub") [spareCount s, n]
  let count := units (ap (.c "Layout.size") [max, held]) log
  let inside := spared max (spareMk (spareAt s) (spareBytes s) left never) (ap (.c "Layout.make") [max, log, count])
  -- with a tag
  let grows := casesNat nat (afterLead a) t "l" <|
    casesBool nat
      (casesBool bool (nble (.v "l") (.nat 2))
        (casesBool bool (ap (.c "Nat.beq") [.v "l", .nat 3])
          (casesBool bool (ap (.c "Nat.beq") [.v "l", .nat 4]) no (.v "i128")) (.v "i64")) yes)
      t (larger t (.v "l"))
  let wide := npow grows
  let used := casesNat nat low (.nat 0) "l" (ap (.c "Nat.sub") [high, .v "l"])
  let others := ap (.c "Nat.sub") [ap (.c "Nat.pred") [npow (nmul (.nat 8) wide)], used]
  let tagCount := units (afterBytes a) (afterLog a)
  let tagged := spared max (spareMk (.nat 0) wide others never) (ap (.c "Layout.make") [max, afterLog a, tagCount])
  -- which of the two
  let (x, y) := (up count log, up tagCount (afterLog a))
  let better := casesBool bool (nble (succ x) y)
    (casesBool bool (ap (.c "Nat.beq") [x, y]) no (nble (succ others) left)) yes
  let possible := bothFit (part besideTypes 2 b) (nble n (spareCount s))
  let several := casesBool R (bothFit possible better) tagged inside
  defn "Layout.enum" (.pi "max" nat (.pi "i64" bool (.pi "i128" bool (.pi "st" (scanTy max)
      (.pi "b" besideTy (.pi "a" afterTy (.pi "t" nat R))))))) <|
    .lam "max" nat <| .lam "i64" bool <| .lam "i128" bool <| .lam "st" (scanTy max) <|
      .lam "b" besideTy <| .lam "a" afterTy <| .lam "t" nat <|
        inheritRange max (part (scanTypes max) 7 st) <|
          casesNat R (now 3) (now 4) "m" (casesNat R (.v "m") (now 4) "_" several)

/-- The exponent `k` of a power of two `n = 2^k` up to `2^28`, the largest
alignment a program can ask for; 0 of any other number. -/
def layoutExponent : ProofKernel.Definition :=
  defn "Layout.exponent" (.pi "n" nat nat) <|
    .lam "n" nat <| casesNat nat (.nat 28) (.nat 0) "k"
      (casesBool nat (ap (.c "Nat.beq") [.v "n", npow (succ (.v "k"))]) (.v "less") (succ (.v "k"))) "less"

/-- The layout `l` of a struct declared with the alignment `n`
(`layout.repr.align`): aligned to `n` where it would be to less, its bytes
rounded up to a multiple of that. One without bytes is as it was. -/
def layoutAligned : ProofKernel.Definition :=
  let (max, l) : N × N := (.v "max", .v "l")
  let k := ap (.c "Layout.exponent") [.v "n"]
  defn "Layout.aligned" (.pi "max" nat (.pi "n" nat (.pi "l" (layoutTy max) (layoutTy max)))) <|
    .lam "max" nat <| .lam "n" nat <| .lam "l" (layoutTy max) <|
      inheritRange max (inRangeOf max l) <| ifBytes (layoutTy max) max l l <|
        casesBool (layoutTy max) (ap (.c "Nat.ble") [k, logOf max l])
          (spared max (spareOf max l) (ap (.c "Layout.make") [max, k, units (ap (.c "Layout.size") [max, l]) k])) l

/-- The layout of a trait value: its payload, of the layout `l`, and the
member tables of its bounds, whose key is `K` (`Kernel.layoutTerm`).
Nothing is known of it but that the two determine it. Its value is the
empty layout, a definition and not an axiom, whose body the kernel does
not unfold. -/
def layoutPackage : ProofKernel.Definition :=
  let max : N := .v "max"
  { defn "Layout.package" (.pi "max" nat (.pi "K" (.c "TypeId") (.pi "l" (layoutTy max) (layoutTy max))))
      (.lam "max" nat (.lam "K" (.c "TypeId") (.lam "l" (layoutTy max) (.app (.c "Layout.zero") max)))) with
    opaqueBody := true }

def layoutDefinitions : List ProofKernel.Definition :=
  [layoutSpareTy, layoutNiche, layoutNothing, layoutFamily, layoutSpare, layoutInRange, layoutInherit, layoutLog, layoutCount, layoutAlign, layoutSize, layoutFitsProof, layoutZero,
   layoutOverflow, layoutMake, layoutScalar, layoutSpared, layoutBare, layoutNever, layoutSlice, layoutPointer, layoutArray, layoutParts, layoutPlaced, layoutField, layoutOffset,
   layoutVariant, layoutWhole, layoutScanTy, layoutScanned, layoutScan, layoutBesideTy, layoutBesideNone, layoutBeside, layoutAfterTy, layoutTag,
   layoutAfter, layoutTagLog, layoutEnum, layoutExponent, layoutAligned, layoutPackage]

/-- Three numbers of parts without spare values. -/
def layoutPlain : ProofKernel.Definition :=
  defn "Layout.plain" (.pi "bytes" nat (.pi "k" nat (.pi "valid" bool partsTy))) <|
    .lam "bytes" nat <| .lam "k" nat <| .lam "valid" bool <|
      partsMk (.v "bytes") (.v "k") (.nat 0) (spareNone no) (.v "valid")

def plainParts (bytes k valid : N) : N := ap (.c "Layout.plain") [bytes, k, valid]

/-- `Layout.extent max l`: the count, the exponent and the range flag of a
layout, without its spare values. -/
def layoutExtentOf : ProofKernel.Definition :=
  let (m, l) : N × N := (.v "max", .v "l")
  defn "Layout.extent" (.pi "max" nat (.pi "l" (layoutTy m) partsTy)) <|
    .lam "max" nat <| .lam "l" (layoutTy m) <| plainParts (countOf m l) (logOf m l) (inRangeOf m l)

/-- `Layout.reach p`, the same of parts being placed. -/
def layoutReach : ProofKernel.Definition :=
  let p : N := .v "p"
  defn "Layout.reach" (.pi "p" partsTy partsTy) <|
    .lam "p" partsTy <| plainParts (partsBytes p) (partsLog p) (partsInRange p)

def extentAt (m l : N) : N := ap (.c "Layout.extent") [m, l]
def reachOf (p : N) : N := .app (.c "Layout.reach") p

/-- `Layout.Same max a b`: two layouts of one extent. Only their spare values
may differ. -/
def layoutSame : ProofKernel.Definition :=
  let (m, a, b) : N × N × N := (.v "max", .v "a", .v "b")
  defn "Layout.Same" (.pi "max" nat (.pi "a" (layoutTy m) (.pi "b" (layoutTy m) prop))) <|
    .lam "max" nat <| .lam "a" (layoutTy m) <| .lam "b" (layoutTy m) <|
      eqT partsTy (extentAt m a) (extentAt m b)

/-- `Layout.PartsSame p q`, of parts being placed. -/
def layoutPartsSame : ProofKernel.Definition :=
  let (p, q) : N × N := (.v "p", .v "q")
  defn "Layout.PartsSame" (.pi "p" partsTy (.pi "q" partsTy prop)) <|
    .lam "p" partsTy <| .lam "q" partsTy <| eqT partsTy (reachOf p) (reachOf q)

def sameL (m a b : N) : N := ap (.c "Layout.Same") [m, a, b]
def sameP (p q : N) : N := ap (.c "Layout.PartsSame") [p, q]

/-- Reflexivity of the two relations, and transitivity. -/
def layoutSameLaws : List ProofKernel.Definition :=
  let (m, a, b, c) : N × N × N × N := (.v "max", .v "a", .v "b", .v "c")
  let T := layoutTy m
  [defn "Layout.same_refl" (.pi "max" nat <| .pi "a" T <| sameL m a a) <|
     .lam "max" nat <| .lam "a" T <| reflT partsTy (extentAt m a),
   defn "Layout.same_trans" (.pi "max" nat <| .pi "a" T <| .pi "b" T <| .pi "c" T <|
       .pi "_" (sameL m a b) <| .pi "_" (sameL m b c) <| sameL m a c) <|
     .lam "max" nat <| .lam "a" T <| .lam "b" T <| .lam "c" T <|
       .lam "h" (sameL m a b) <| .lam "g" (sameL m b c) <|
         ap (.c "Eq.rec" [0, 1]) [partsTy, extentAt m b,
           .lam "x" partsTy (.lam "_" (eqT partsTy (extentAt m b) (.v "x")) (eqT partsTy (extentAt m a) (.v "x"))),
           .v "h", extentAt m c, .v "g"],
   defn "Layout.parts_refl" (.pi "p" partsTy <| sameP (.v "p") (.v "p")) <|
     .lam "p" partsTy <| reflT partsTy (reachOf (.v "p"))]

/-- A record or a union with the extent of one layout `l` has just that. -/
def layoutWholeOf : ProofKernel.Definition :=
  let (m, l) : N × N := (.v "max", .v "l")
  let (k, n, ok, flag) : N × N × N × N := (logOf m l, countOf m l, inRangeOf m l, .v "ok")
  let of (r ok : N) : N := plainParts (countOf m r) (logOf m r) (bothFit ok (inRangeOf m r))
  let p := plainParts (ap (.c "Layout.size") [m, l]) k ok
  let pass := layoutPass m k (.v "n")
  let (a, b) := (ap (.c "Nat.ble") [nmul n (npow k), m], ap (.c "Nat.ble") [npow k, succ m])
  let claim (made ok : N) : N := eqT partsTy (plainParts n k (bothFit ok made)) (plainParts n k ok)
  defn "Layout.whole_of"
    (.pi "max" nat <| .pi "l" (layoutTy m) <| sameL m (ap (.c "Layout.whole") [m, p]) l) <|
    .lam "max" nat <| .lam "l" (layoutTy m) <|
      ap (.c "Layout.settled") [layoutTy m,
        .lam "r" (layoutTy m) (eqT partsTy (of (.v "r") ok) (extentAt m l)),
        m, k, n, .app (.c "Layout.overflow") m, .lam "n" nat pass,
        .lam "_" (isTrue a) (.lam "_" (isTrue b)
          (ap (.c "Bool.rec" [0]) [.lam "ok" bool (claim yes flag),
            reflT partsTy (plainParts n k no), reflT partsTy (plainParts n k yes), ok])),
        ap (.c "Layout.fits") [m, l]]

/-- A struct of one field, and a union with one payload, have the extent
of that part. -/
def layoutAlone (union : Bool) : ProofKernel.Definition :=
  let (m, l) : N × N := (.v "max", .v "l")
  let start := ap (.c "Layout.placed") [.nat 0, .nat 0, .nat 0, .c "Layout.nothing"]
  let p := ap (.c (if union then "Layout.variant" else "Layout.field")) [m, start, l]
  let size := ap (.c "Layout.size") [m, l]
  let q := plainParts size (logOf m l) (inRangeOf m l)
  let whole (p : N) : N := ap (.c "Layout.whole") [m, p]
  defn (if union then "Layout.only" else "Layout.alone")
    (.pi "max" nat <| .pi "l" (layoutTy m) <| sameL m (whole p) l) <|
    .lam "max" nat <| .lam "l" (layoutTy m) <|
      ap (.c "Layout.same_trans") [m, whole p, whole q, l,
        ap (.c "Layout.whole_same") [m, p, q,
          ap (.c (if union then "Layout.first_variant" else "Layout.first_field"))
            [partsTy, .lam "b" nat (.lam "k" nat (plainParts (.v "b") (.v "k") (inRangeOf m l))),
             logOf m l, size]],
        ap (.c "Layout.whole_of") [m, l]]

/-- One more field or variant keeps parts of one extent so. -/
def layoutPlacedSame (union : Bool) : ProofKernel.Definition :=
  let (m, p, q, a, b, x) : N × N × N × N × N × N := (.v "max", .v "p", .v "q", .v "a", .v "b", .v "x")
  let name := if union then "Layout.variant" else "Layout.field"
  let (bytes, k, size) : N × N × N := (partsBytes p, partsLog x, nmul (partsBytes x) (npow (partsLog x)))
  let place := if union then larger bytes size else nadd (nmul (units bytes k) (npow k)) size
  let put : N := .lam "p" partsTy <| .lam "x" partsTy <|
    plainParts place (larger (partsLog p) k) (bothFit (partsInRange p) (partsInRange x))
  defn (name ++ "_same")
    (.pi "max" nat <| .pi "p" partsTy <| .pi "q" partsTy <| .pi "a" (layoutTy m) <| .pi "b" (layoutTy m) <|
      .pi "_" (sameP p q) <| .pi "_" (sameL m a b) <|
        sameP (ap (.c name) [m, p, a]) (ap (.c name) [m, q, b])) <|
    .lam "max" nat <| .lam "p" partsTy <| .lam "q" partsTy <| .lam "a" (layoutTy m) <| .lam "b" (layoutTy m) <|
      ap (.c "Layout.congr_two") [partsTy, put, reachOf p, reachOf q, extentAt m a, extentAt m b]

/-- Records of parts of one extent, and arrays of such elements. -/
def layoutBuiltSame (array : Bool) : ProofKernel.Definition :=
  let (m, x, y, n) : N × N × N × N := (.v "max", .v "x", .v "y", .v "n")
  if array then
    let e : N := .v "e"
    let build : N := .lam "e" partsTy <| extentAt m <| inheritRange m (partsInRange e) <|
      casesNat (layoutTy m) (nmul n (partsBytes e)) (.app (.c "Layout.zero") m) "p"
        (ap (.c "Layout.make") [m, partsLog e, succ (.v "p")])
    let arr (l : N) : N := ap (.c "Layout.array") [m, l, n]
    defn "Layout.array_same"
      (.pi "max" nat <| .pi "x" (layoutTy m) <| .pi "y" (layoutTy m) <| .pi "n" nat <|
        .pi "_" (sameL m x y) <| sameL m (arr x) (arr y)) <|
      .lam "max" nat <| .lam "x" (layoutTy m) <| .lam "y" (layoutTy m) <| .lam "n" nat <|
        ap (.c "Layout.congr") [partsTy, partsTy, build, extentAt m x, extentAt m y]
  else
    let whole (p : N) : N := ap (.c "Layout.whole") [m, p]
    defn "Layout.whole_same"
      (.pi "max" nat <| .pi "x" partsTy <| .pi "y" partsTy <|
        .pi "_" (sameP x y) <| sameL m (whole x) (whole y)) <|
      .lam "max" nat <| .lam "x" partsTy <| .lam "y" partsTy <|
        ap (.c "Layout.congr") [partsTy, partsTy, .lam "p" partsTy (extentAt m (whole (.v "p"))),
          reachOf x, reachOf y]

/-- Two layouts of one extent have one size and one alignment, and each
fits where the other does. -/
def sameReadings (m a b : N) : N :=
  let fits (x : N) : N := ap (.c "Layout.in_range") [m, x]
  let same (f : String) : N := eqT nat (ap (.c f) [m, a]) (ap (.c f) [m, b])
  ap (.c "And") [same "Layout.size", ap (.c "And") [same "Layout.align",
    ap (.c "And") [.pi "_" (fits a) (fits b), .pi "_" (fits b) (fits a)]]]

def layoutSameRead : ProofKernel.Definition :=
  let (m, a, b, x) : N × N × N × N := (.v "max", .v "a", .v "b", .v "x")
  let read (body : N) : N := .lam "x" partsTy body
  defn "Layout.same_read"
    (.pi "max" nat <| .pi "a" (layoutTy m) <| .pi "b" (layoutTy m) <|
      .pi "_" (sameL m a b) (sameReadings m a b)) <|
    .lam "max" nat <| .lam "a" (layoutTy m) <| .lam "b" (layoutTy m) <|
      ap (.c "Layout.read_same") [partsTy, read (nmul (partsBytes x) (npow (partsLog x))),
        read (npow (partsLog x)), read (partsInRange x), extentAt m a, extentAt m b]

def layoutSameDefinitions : List ProofKernel.Definition :=
  [layoutPlain, layoutExtentOf, layoutReach, layoutSame, layoutPartsSame] ++ layoutSameLaws ++
  [layoutBuiltSame false, layoutWholeOf, layoutAlone false, layoutAlone true, layoutPlacedSame false,
   layoutPlacedSame true, layoutBuiltSame true, layoutSameRead]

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

/-- The low byte as a bounded snapshot, for the native-order digits of
an integer (`bytes.order`). Convert the
strict bound from `Nat.mod_lt` to the snapshot's inclusive bound. -/
def octet : ProofKernel.Definition :=
  let range := N.c (fitsName 8 false)
  let value := ap (.c "Nat.mod") [.v "n", .nat 256]
  let positive := ap (.c "Nat.ble.sound") [.nat 1, .nat 256, reflT bool yes]
  let lt := ap (.c "Nat.mod_lt") [.v "n", .nat 256, positive]
  let le := ap (.c "Nat.ble.sound") [value, .nat 255,
    ap (.c "Nat.ble.complete") [succ value, .nat 256, lt]]
  defn "Bytes.octet" (.pi "n" nat (ap (.c "PSigma" [1, 0]) [nat, range])) <|
    .lam "n" nat <| ap (.c "PSigma.mk" [1, 0]) [nat, range, value, le]

/-- When a snapshot pairs a value with a proof of its range, its
first component determines the snapshot. Transport the range proof
and use proof irrelevance and pair eta. -/
def sameSnapshot : ProofKernel.Definition :=
  let (a, b, x, y) : N × N × N × N := (.v "A", .v "B", .v "x", .v "y")
  let family := N.pi "_" a (.sort 0)
  let pair := ap (.c "PSigma" [1, 0]) [a, b]
  let fst := fun p => ap (.c "PSigma.fst" [1, 0]) [a, b, p]
  let make := fun v p => ap (.c "PSigma.mk" [1, 0]) [a, b, v, p]
  let h := eqT a (fst x) (fst y)
  let atValue := N.lam "v" a <| .lam "_" (eqT a (fst x) (.v "v")) <|
    .pi "q" (.app b (.v "v")) (eqT pair x (make (.v "v") (.v "q")))
  let base := N.lam "_" (.app b (fst x)) (reflT pair x)
  defn "Bytes.same_snapshot"
    (.pi "A" (.sort 1) <| .pi "B" family <| .pi "x" pair <| .pi "y" pair <|
      .pi "_" h (eqT pair x y)) <|
    .lam "A" (.sort 1) <| .lam "B" family <| .lam "x" pair <| .lam "y" pair <| .lam "h" h <|
      ap (.c "Eq.rec" [0, 1]) [a, fst x, atValue, base, fst y, .v "h",
        ap (.c "PSigma.snd" [1, 0]) [a, b, y]]

/-- The definitions, each after those it names. -/
def definitions : List ProofKernel.Definition :=
  fitsAll ++ [modGo, divGo, natMod, natDiv, bitwiseGo, natLand, natLor, natXor, countOnes, bitLength, trailingZeros, order false, order true, negOfNat, subNatNat, neg, add, sub, mul, tdiv, tmod, pow2, toNat, shl, shr,
   intLand, intLor, intXor, intLnot, intShl, intShr, intFdivNat, toBits,
   boolNot, boolAnd, boolOr, boolXor, intBeq, intOrder false, intOrder true,
   beqSound, zeroLe, succLeSucc, bleSound] ++ layoutDefinitions ++
  [intBeqSound, intOrderSound false, intOrderSound true,
   natRefl "Nat.beq", natRefl "Nat.ble", beqComplete, bleStep, bleComplete, intBeqComplete,
   intOrderComplete false, intOrderComplete true,
   refute "Nat.beq" nat (eqT nat), refute "Nat.ble" nat natLe, refute "Int.beq" int (eqT int),
   refute "Int.ble" int (fun a b => ap (.c "Int.le") [a, b]),
   refute "Int.blt" int (fun a b => ap (.c "Int.lt") [a, b]), notEq true, notEq false,
   eqNe true, eqNe false, ofBits] ++
  classicalLemmas ++
  Exported.merge (Exported.merge BoolLemmas.definitions
    (Exported.merge VariantLemmas.definitions <| Exported.merge NatLemmas.definitions LinLemmas.definitions)) LayoutLemmas.definitions ++
  [octet, sameSnapshot, layoutMadeSize false, layoutMadeSize true, layoutArraySize,
   layoutMadeSize false true, layoutNonemptyArray, layoutSameArray,
   layoutUniform false, layoutUniform true, layoutUniformOffset, layoutWholeBound, layoutFieldBound false, layoutFieldBound true] ++ layoutSameDefinitions

/-- A program with integer order and arithmetic. -/
def withIntegers (P : Program) : Program :=
  { P with definitions := definitions ++ P.definitions }

end Proverb.CoreSpec.Kernel.Integers
