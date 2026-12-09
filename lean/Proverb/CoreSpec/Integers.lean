import Proverb.CoreSpec.Kernel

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

/-- `a << n` on `Nat`, `a * 2^n` (`ops.int.bits`). -/
def shl : ProofKernel.Definition :=
  defn "shl" (.pi "_" nat (.pi "_" nat nat)) <|
    .lam "a" nat <| .lam "n" nat <| ap (.c "Nat.mul") [.v "a", .app (.c "pow2") (.v "n")]

/-- `a >> n` on `Nat`, `a / 2^n` (`ops.int.bits`). -/
def shr : ProofKernel.Definition :=
  defn "shr" (.pi "_" nat (.pi "_" nat nat)) <|
    .lam "a" nat <| .lam "n" nat <| ap (.c "Nat.div") [.v "a", .app (.c "pow2") (.v "n")]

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

/-- The definitions, each after those it names. -/
def definitions : List ProofKernel.Definition :=
  [order false, order true, negOfNat, subNatNat, neg, add, sub, mul, tdiv, tmod, pow2, shl, shr,
   boolNot, boolAnd, boolOr, intBeq, intOrder false, intOrder true]

/-- A program with integer order and arithmetic. -/
def withIntegers (P : Program) : Program :=
  { P with definitions := definitions ++ P.definitions }

end Proverb.CoreSpec.Kernel.Integers
