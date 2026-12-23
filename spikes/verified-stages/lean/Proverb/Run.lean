import Proverb.Prelude

/-!
What an exported Proverb function is in Lean, and the rules that carry a
Core proof over to it. Written by hand, and the part of the export a person
has to read and trust, together with the statement of each theorem: the
definitions here say what running means. The theorems need no trust, since
Lean checks them.
-/
set_option autoImplicit false
namespace Proverb

/-! ## Values: Core's own snapshot types, under readable names -/

abbrev U8 := PSigma u8.fits
abbrev U16 := PSigma u16.fits
abbrev U32 := PSigma u32.fits
abbrev U64 := PSigma u64.fits

def U8.lit (n : Nat) (h : Nat.ble n 255 = true := by rfl) : U8 := ⟨n, Nat.le_of_ble_eq_true h⟩
def U16.lit (n : Nat) (h : Nat.ble n 65535 = true := by rfl) : U16 := ⟨n, Nat.le_of_ble_eq_true h⟩
def U32.lit (n : Nat) (h : Nat.ble n 4294967295 = true := by rfl) : U32 := ⟨n, Nat.le_of_ble_eq_true h⟩
def U64.lit (n : Nat) (h : Nat.ble n 18446744073709551615 = true := by rfl) : U64 :=
  ⟨n, Nat.le_of_ble_eq_true h⟩

inductive OptionModel : Type → Type where
  | Some : (A : Type) → A → OptionModel A
  | None : (A : Type) → OptionModel A

def OptionModel.map {A B : Type} (f : A → B) : OptionModel A → OptionModel B
  | .Some _ a => .Some B (f a)
  | .None _ => .None B

/-- A `&[T]`: a list whose length fits a `usize`. -/
abbrev Slice (A : Type) := PSigma (fun l : List A => u64.fits (List.length A l))

def len {A : Type} (s : Slice A) : U64 := ⟨List.length A s.1, s.2⟩

/-- Core's `if a === b` in a logical function is Lean's. -/
theorem if_eq {A : Type} (a b : Nat) (x y : A) :
    @Bool.rec (fun c => Nat.beq a b = c → A) (fun _ => y) (fun _ => x) (Nat.beq a b) rfl =
      if a = b then x else y := by
  have key : ∀ (c : Bool) (e : Nat.beq a b = c),
      @Bool.rec (fun c => Nat.beq a b = c → A) (fun _ => y) (fun _ => x) c e = if a = b then x else y := by
    intro c e
    cases c with
    | false => exact (ite_eq_right (Nat.ne_of_beq_eq_false e)).symm
    | true => exact (ite_eq_left (Nat.eq_of_beq_eq_true e)).symm
  exact key _ rfl

/-! ## Running -/

/-- How a run ends. `fault` is undefined behaviour: the compiled program
does no check there. `fuel` is a run cut off, which says nothing. -/
inductive Run (A : Type) where
  | ret (a : A)
  | fault
  | fuel
  deriving Repr, DecidableEq

instance : Monad Run where
  pure := .ret
  bind m f := match m with
    | .ret a => f a
    | .fault => .fault
    | .fuel => .fuel

/-- What one turn of a loop does. -/
inductive Turn (S E A : Type) where
  | again (s : S)
  | exit (e : E)
  | done (a : A)

/-- `step` until it exits, then `after`; at most `fuel` turns. -/
def loop {S E A : Type} (fuel : Nat) (s : S) (step : S → Run (Turn S E A)) (after : E → Run A) : Run A :=
  match fuel with
  | 0 => .fuel
  | fuel + 1 => do
    match ← step s with
    | .again s => loop fuel s step after
    | .exit e => after e
    | .done a => .ret a

/-! ## The operations the compiler turns into bare instructions

Each is undefined behaviour outside its proved range. -/

def get {A : Type} (s : Slice A) (i : U64) : Run A :=
  if h : i.1 < List.length A s.1 then .ret (List.get A s.1 i.1 h) else .fault

section
variable (fits : Nat → Prop) (max : Nat)
/-- `x + y`, `x - y` and `x * y` with no overflow check. -/
def addAt (ok : ∀ n, n ≤ max → fits n) (a b : PSigma fits) : Run (PSigma fits) :=
  if h : a.1 + b.1 ≤ max then .ret ⟨a.1 + b.1, ok _ h⟩ else .fault
def subAt (ok : ∀ n m, n ≤ m → fits m → fits n) (a b : PSigma fits) : Run (PSigma fits) :=
  if b.1 ≤ a.1 then .ret ⟨a.1 - b.1, ok _ _ (Nat.sub_le ..) a.2⟩ else .fault
def mulAt (ok : ∀ n, n ≤ max → fits n) (a b : PSigma fits) : Run (PSigma fits) :=
  if h : a.1 * b.1 ≤ max then .ret ⟨a.1 * b.1, ok _ h⟩ else .fault
/-- `x / y` and `x % y`, with no check for zero. -/
def divAt (ok : ∀ n m, n ≤ m → fits m → fits n) (a b : PSigma fits) : Run (PSigma fits) :=
  if b.1 = 0 then .fault else .ret ⟨Nat.div a.1 b.1, ok _ _ (Nat.div_le ..) a.2⟩
def remAt (ok : ∀ n m, n ≤ m → fits m → fits n) (a b : PSigma fits) : Run (PSigma fits) :=
  if b.1 = 0 then .fault else .ret ⟨Nat.mod a.1 b.1, ok _ _ (Nat.mod_le ..) a.2⟩
end

def U32.add := addAt u32.fits 4294967295 (fun _ h => h)
def U32.sub := subAt u32.fits (fun _ _ h k => _root_.Nat.le_trans h k)
def U32.mul := mulAt u32.fits 4294967295 (fun _ h => h)
def U32.div := divAt u32.fits (fun _ _ h k => _root_.Nat.le_trans h k)
def U32.rem := remAt u32.fits (fun _ _ h k => _root_.Nat.le_trans h k)
def U64.add := addAt u64.fits 18446744073709551615 (fun _ h => h)
def U64.sub := subAt u64.fits (fun _ _ h k => _root_.Nat.le_trans h k)
def U64.mul := mulAt u64.fits 18446744073709551615 (fun _ h => h)
def U64.div := divAt u64.fits (fun _ _ h k => _root_.Nat.le_trans h k)
def U64.rem := remAt u64.fits (fun _ _ h k => _root_.Nat.le_trans h k)

/-- The result of a proved operation. -/
def U32.sum (a b : U32) (h : Nat.succ (a.1 + b.1) ≤ 4294967296) : U32 := ⟨a.1 + b.1, Nat.le_of_succ_le_succ h⟩
def U32.quotient (a b : U32) : U32 := ⟨Nat.div a.1 b.1, _root_.Nat.le_trans (Nat.div_le ..) a.2⟩
def U32.remainder (a b : U32) : U32 := ⟨Nat.mod a.1 b.1, _root_.Nat.le_trans (Nat.mod_le ..) a.2⟩
def U32.difference (a b : U32) : U32 := ⟨a.1 - b.1, _root_.Nat.le_trans (Nat.sub_le ..) a.2⟩
def U32.product (a b : U32) (h : Nat.succ (a.1 * b.1) ≤ 4294967296) : U32 :=
  ⟨a.1 * b.1, Nat.le_of_succ_le_succ h⟩
def U64.sum (a b : U64) (h : Nat.succ (a.1 + b.1) ≤ 18446744073709551616) : U64 :=
  ⟨a.1 + b.1, Nat.le_of_succ_le_succ h⟩
def U64.quotient (a b : U64) : U64 := ⟨Nat.div a.1 b.1, _root_.Nat.le_trans (Nat.div_le ..) a.2⟩
def U64.remainder (a b : U64) : U64 := ⟨Nat.mod a.1 b.1, _root_.Nat.le_trans (Nat.mod_le ..) a.2⟩
def U64.difference (a b : U64) : U64 := ⟨a.1 - b.1, _root_.Nat.le_trans (Nat.sub_le ..) a.2⟩
def U64.product (a b : U64) (h : Nat.succ (a.1 * b.1) ≤ 18446744073709551616) : U64 :=
  ⟨a.1 * b.1, Nat.le_of_succ_le_succ h⟩

/-! ## What a theorem about a run says -/

/-- The run does not fault, and what it returns satisfies `P`. -/
def Run.Sat {A : Type} (m : Run A) (P : A → Prop) : Prop :=
  match m with
  | .ret a => P a
  | .fault => False
  | .fuel => True

def Turn.Post {S E A : Type} (I : S → Prop) (Q : E → Prop) (P : A → Prop) : Turn S E A → Prop
  | .again s => I s
  | .exit e => Q e
  | .done a => P a

/-! ## The rules a Core proof uses, one per statement -/

theorem Sat.ret {A : Type} {a : A} {P : A → Prop} (h : P a) : Run.Sat (.ret a) P := h

/-- Lean reads `do let x ← m; return x` as `m`. -/
theorem Sat.last {A : Type} {m : Run A} {P : A → Prop} (h : (m >>= fun a => .ret a).Sat P) : m.Sat P := by
  cases m <;> exact h

theorem Sat.call {A B : Type} {m : Run A} {f : A → Run B} {Q : A → Prop} {P : B → Prop}
    (hm : m.Sat Q) (hf : ∀ a, Q a → (f a).Sat P) : (m >>= f).Sat P := by
  cases m with
  | ret a => exact hf a hm
  | fault => exact hm
  | fuel => trivial

theorem Sat.cond {A : Type} {c : Bool} {a b : Run A} {P : A → Prop}
    (ha : c = true → a.Sat P) (hb : c = false → b.Sat P) : (if c then a else b).Sat P := by
  cases c with
  | true => exact ha rfl
  | false => exact hb rfl

theorem Sat.turns {S E A : Type} {step : S → Run (Turn S E A)} {after : E → Run A} {P : A → Prop}
    (I : S → Prop) (Q : E → Prop)
    (hs : ∀ s, I s → (step s).Sat (Turn.Post I Q P)) (he : ∀ e, Q e → (after e).Sat P) :
    ∀ (fuel : Nat) (s : S), I s → (loop fuel s step after).Sat P
  | 0, _, _ => trivial
  | fuel + 1, s, i => Sat.call (hs s i) fun t ht => match t, ht with
    | .again s, i => Sat.turns I Q hs he fuel s i
    | .exit e, q => he e q
    | .done _, p => p

/-- `I` holds at the head of each turn and `Q` where the loop exits. -/
theorem Sat.loop {S E A : Type} {fuel : Nat} {s : S} {step : S → Run (Turn S E A)} {after : E → Run A}
    {P : A → Prop} (I : S → Prop) (Q : E → Prop) (start : I s)
    (hs : ∀ s, I s → (step s).Sat (Turn.Post I Q P)) (he : ∀ e, Q e → (after e).Sat P) :
    (loop fuel s step after).Sat P := Sat.turns I Q hs he fuel s start

theorem Sat.get {A B : Type} {s : Slice A} {i : U64} {f : A → Run B} {P : B → Prop}
    (h : Nat.succ i.1 ≤ List.length A s.1) (hf : (f (List.get A s.1 i.1 h)).Sat P) :
    (get s i >>= f).Sat P := by
  rw [show Proverb.get s i = .ret (List.get A s.1 i.1 h) from dite_eq_left h]
  exact hf

theorem Sat.arith {A B : Type} {m : Run A} {v : A} {f : A → Run B} {P : B → Prop}
    (h : m = .ret v) (hf : (f v).Sat P) : (m >>= f).Sat P := by rw [h]; exact hf

theorem U32.add_ok (a b : U32) (h : Nat.succ (a.1 + b.1) ≤ 4294967296) : U32.add a b = .ret (U32.sum a b h) :=
  dite_eq_left (Nat.le_of_succ_le_succ h)
theorem U32.div_ok (a b : U32) (h : b.1 = 0 → False) : U32.div a b = .ret (U32.quotient a b) := ite_eq_right h
theorem U32.rem_ok (a b : U32) (h : b.1 = 0 → False) : U32.rem a b = .ret (U32.remainder a b) := ite_eq_right h
theorem U32.sub_ok (a b : U32) (h : b.1 ≤ a.1) : U32.sub a b = .ret (U32.difference a b) := ite_eq_left h
theorem U32.mul_ok (a b : U32) (h : Nat.succ (a.1 * b.1) ≤ 4294967296) : U32.mul a b = .ret (U32.product a b h) :=
  dite_eq_left (Nat.le_of_succ_le_succ h)
theorem U64.add_ok (a b : U64) (h : Nat.succ (a.1 + b.1) ≤ 18446744073709551616) : U64.add a b = .ret (U64.sum a b h) :=
  dite_eq_left (Nat.le_of_succ_le_succ h)
theorem U64.div_ok (a b : U64) (h : b.1 = 0 → False) : U64.div a b = .ret (U64.quotient a b) := ite_eq_right h
theorem U64.rem_ok (a b : U64) (h : b.1 = 0 → False) : U64.rem a b = .ret (U64.remainder a b) := ite_eq_right h
theorem U64.sub_ok (a b : U64) (h : b.1 ≤ a.1) : U64.sub a b = .ret (U64.difference a b) := ite_eq_left h
theorem U64.mul_ok (a b : U64) (h : Nat.succ (a.1 * b.1) ≤ 18446744073709551616) : U64.mul a b = .ret (U64.product a b h) :=
  dite_eq_left (Nat.le_of_succ_le_succ h)

end Proverb
