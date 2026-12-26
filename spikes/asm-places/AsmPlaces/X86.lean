import AsmPlaces.Borrow
import AsmPlaces.Mem
/-!
# A small x86-64

Enough instructions for the examples. The register names are a parameter, so
the same definitions serve real registers and registers still to be chosen.
-/
namespace Asm.X86
open Asm

/-- General registers `R`, three of which some instructions insist on. -/
class Regs (R : Type) where
  rax : R
  rdx : R
  rsp : R

inductive Feature | avx2 | bmi2 | adx
  deriving DecidableEq

/-- What does not change while the code runs: which bytes it may read and
write, and what the processor supports. -/
structure Env where
  rd : W64 → Bool
  wr : W64 → Bool
  has : Feature → Bool

structure St (R V : Type) where
  gpr : R → W64
  vec : V → BitVec 256
  cf : Bool
  zf : Bool
  sf : Bool
  of : Bool
  mem : Mem

structure Addr (R : Type) where
  base : R
  index : Option (R × W64) := none
  disp : W64 := 0

inductive Src (R : Type) where
  | reg (r : R)
  | imm (v : W64)
  | mem (a : Addr R)

inductive Op (R V : Type) where
  | mov (d : R) (s : Src R)
  | store (a : Addr R) (s : R)
  | lea (d : R) (a : Addr R)
  | xor (d : R) (s : Src R)
  | xor32 (d : R) (s : R)
  | add (d : R) (s : Src R)
  | adc (d : R) (s : Src R)
  | sub (d : R) (s : Src R)
  | cmp (a : R) (s : Src R)
  | inc (d : R)
  | dec (d : R)
  | neg (d : R)
  | mul (s : Src R)
  | mulx (hi lo : R) (s : Src R)
  | adcx (d : R) (s : Src R)
  | adox (d : R) (s : Src R)
  | vpxor (d a b : V)
  | vpaddd (d a b : V)

inductive Cond | b | ae | e | ne | be | a
inductive Ind (R : Type) | reg (r : R) | mem (a : Addr R)

variable {R V : Type} [DecidableEq R] [DecidableEq V] [Regs R]

def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a b) : upd f a b a = b := by
  simp [upd]
@[simp] theorem upd_ne {α β : Type} [DecidableEq α] (f : α → β) {a x} (b) (h : x ≠ a) :
    upd f a b x = f x := by simp [upd, h]

def St.set (s : St R V) (d : R) (v : W64) : St R V := { s with gpr := upd s.gpr d v }
def St.setv (s : St R V) (d : V) (v : BitVec 256) : St R V := { s with vec := upd s.vec d v }

def Addr.at (a : Addr R) (s : St R V) : W64 :=
  s.gpr a.base + (match a.index with | some (r, k) => s.gpr r * k | none => 0) + a.disp

variable (env : Env)

def Src.val (s : St R V) : Src R → Option W64
  | .reg r => some (s.gpr r)
  | .imm v => some v
  | .mem a => if all8 env.rd (a.at s) then some (read64 s.mem (a.at s)) else none

/-- `x + y + c`, and the carry out. -/
def addc (x y : W64) (c : Bool) : W64 × Bool :=
  (x + y + (if c then 1 else 0), 2^64 ≤ x.toNat + y.toNat + c.toNat)

def St.flags (s : St R V) (c o : Bool) (r : W64) : St R V :=
  { s with cf := c, zf := r = 0, sf := r.msb, of := o }

def lanes8 (f : BitVec 32 → BitVec 32 → BitVec 32) (x y : BitVec 256) : BitVec 256 :=
  let g (i : Nat) := f (x.extractLsb' (32*i) 32) (y.extractLsb' (32*i) 32)
  g 7 ++ g 6 ++ g 5 ++ g 4 ++ g 3 ++ g 2 ++ g 1 ++ g 0

def need (b : Bool) (s : St R V) : Option (St R V) := if b then some s else none

def exec : Op R V → St R V → Option (St R V)
  | .mov d x, s => (x.val env s).map (s.set d)
  | .store a r, s => if all8 env.wr (a.at s) then
      some { s with mem := write64 s.mem (a.at s) (s.gpr r) } else none
  | .lea d a, s => some (s.set d (a.at s))
  | .xor d x, s => (x.val env s).map fun v =>
      let r := s.gpr d ^^^ v; (s.set d r).flags false false r
  | .xor32 d x, s =>
      let r := ((s.gpr d).setWidth 32 ^^^ (s.gpr x).setWidth 32).setWidth 64
      some { (s.set d r) with cf := false, zf := r = 0, sf := r.getLsbD 31, of := false }
  | .add d x, s => (x.val env s).map fun v =>
      let r := addc (s.gpr d) v false; (s.set d r.1).flags r.2 ((s.gpr d).saddOverflow v) r.1
  | .adc d x, s => (x.val env s).map fun v =>
      let r := addc (s.gpr d) v s.cf
      (s.set d r.1).flags r.2 ((s.gpr d).msb = v.msb && r.1.msb ≠ v.msb) r.1
  | .sub d x, s => (x.val env s).map fun v =>
      let r := s.gpr d - v; (s.set d r).flags ((s.gpr d).ult v) ((s.gpr d).ssubOverflow v) r
  | .cmp a x, s => (x.val env s).map fun v =>
      s.flags ((s.gpr a).ult v) ((s.gpr a).ssubOverflow v) (s.gpr a - v)
  | .inc d, s => let r := s.gpr d + 1; some ((s.set d r).flags s.cf (r = BitVec.intMin 64) r)
  | .dec d, s => let r := s.gpr d - 1; some ((s.set d r).flags s.cf (r = BitVec.intMax 64) r)
  | .neg d, s => let r := 0 - s.gpr d
      some ((s.set d r).flags (s.gpr d ≠ 0) (s.gpr d = BitVec.intMin 64) r)
  | .mul x, s => (x.val env s).map fun v =>
      let r := (s.gpr Regs.rax).setWidth 128 * v.setWidth 128
      let hi := r.extractLsb' 64 64
      ((s.set Regs.rax (r.setWidth 64)).set Regs.rdx hi).flags (hi ≠ 0) (hi ≠ 0) hi
  | .mulx hi lo x, s => if env.has .bmi2 then (x.val env s).map fun v =>
      let r := (s.gpr Regs.rdx).setWidth 128 * v.setWidth 128
      (s.set lo (r.setWidth 64)).set hi (r.extractLsb' 64 64) else none
  | .adcx d x, s => if env.has .adx then (x.val env s).map fun v =>
      let r := addc (s.gpr d) v s.cf; { (s.set d r.1) with cf := r.2 } else none
  | .adox d x, s => if env.has .adx then (x.val env s).map fun v =>
      let r := addc (s.gpr d) v s.of; { (s.set d r.1) with of := r.2 } else none
  | .vpxor d a b, s => need (env.has .avx2) (s.setv d (s.vec a ^^^ s.vec b))
  | .vpaddd d a b, s => need (env.has .avx2) (s.setv d (lanes8 (· + ·) (s.vec a) (s.vec b)))

def Cond.holds (s : St R V) : Cond → Bool
  | .b => s.cf | .ae => !s.cf | .e => s.zf | .ne => !s.zf
  | .be => s.cf || s.zf | .a => !s.cf && !s.zf

/-- The architecture. An indirect jump through unreadable memory goes nowhere:
its target is past every program. -/
def arch (R V : Type) [DecidableEq R] [DecidableEq V] [Regs R] (env : Env) : Arch where
  S := St R V
  Op := Op R V
  Cond := Cond
  Ind := Ind R
  exec := exec env
  holds c s := c.holds s
  target e s := match e with
    | .reg r => (s.gpr r).toNat
    | .mem a => if all8 env.rd (a.at s) then (read64 s.mem (a.at s)).toNat else 2^64
  push n s := let a := s.gpr Regs.rsp - 8
    if all8 env.wr a then some { s.set Regs.rsp a with mem := write64 s.mem a (BitVec.ofNat 64 n) } else none
  pop s := let a := s.gpr Regs.rsp
    if all8 env.rd a then some ((read64 s.mem a).toNat, s.set Regs.rsp (a + 8)) else none

/-! ## Places -/

inductive Place (R V : Type) where
  | reg (r : R) | vec (v : V) | cf | zf | sf | of | byte (a : W64)

def Place.Val : Place R V → Type
  | .reg _ => W64 | .vec _ => BitVec 256 | .byte _ => BitVec 8 | _ => Bool

def get (s : St R V) : (x : Place R V) → x.Val
  | .reg r => s.gpr r | .vec v => s.vec v | .cf => s.cf | .zf => s.zf | .sf => s.sf
  | .of => s.of | .byte a => s.mem a

def isFlag : Place R V → Prop
  | .cf | .zf | .sf | .of => True
  | _ => False

/-- What each instruction takes by `&mut`. A store may change any byte the code
was lent for writing. -/
def writes : Op R V → Place R V → Prop
  | .mov d _, x | .lea d _, x => x = .reg d
  | .store _ _, x => ∃ a, x = .byte a ∧ env.wr a = true
  | .xor d _, x | .xor32 d _, x | .add d _, x | .adc d _, x | .sub d _, x | .neg d, x =>
      x = .reg d ∨ isFlag x
  | .cmp _ _, x => isFlag x
  | .inc d, x | .dec d, x => x = .reg d ∨ x = .zf ∨ x = .sf ∨ x = .of
  | .mul _, x => x = .reg Regs.rax ∨ x = .reg Regs.rdx ∨ isFlag x
  | .mulx hi lo _, x => x = .reg hi ∨ x = .reg lo
  | .adcx d _, x => x = .reg d ∨ x = .cf
  | .adox d _, x => x = .reg d ∨ x = .of
  | .vpxor d _ _, x | .vpaddd d _ _, x => x = .vec d

theorem frame {o : Op R V} {s s' : St R V} {x : Place R V} (h : exec env o s = some s')
    (hw : ¬ writes env o x) : get s' x = get s x := by
  have reg {d : R} {t : St R V} {v : W64} (hx : x ≠ .reg d) : get (t.set d v) x = get t x := by
    cases x with
    | reg r => exact upd_ne _ _ (fun e => hx (by rw [e]))
    | _ => rfl
  have vec {d : V} {t : St R V} {v} (hx : x ≠ .vec d) : get (t.setv d v) x = get t x := by
    cases x with
    | vec r => exact upd_ne _ _ (fun e => hx (by rw [e]))
    | _ => rfl
  have flg {t : St R V} {c o r} (hx : ¬ isFlag x) : get (t.flags c o r) x = get t x := by
    cases x <;> first | rfl | exact absurd trivial hx
  cases o with
  | store a r =>
    simp only [exec] at h
    split at h
    · rename_i ha
      cases h
      cases x with
      | byte b => exact write64_other fun hb => hw ⟨b, rfl, all8_inWord ha hb⟩
      | _ => rfl
    · cases h
  | lea d a => cases h; exact reg hw
  | xor32 d r =>
    cases h
    simp only [writes, not_or] at hw
    cases x with
    | reg r => exact upd_ne _ _ (fun e => hw.1 (by rw [e]))
    | vec _ | byte _ => rfl
    | _ => exact absurd trivial hw.2
  | neg d =>
    cases h
    simp only [writes, not_or] at hw
    exact (flg hw.2).trans (reg hw.1)
  | inc d | dec d =>
    cases h
    simp only [writes, not_or] at hw
    cases x with
    | reg r => exact upd_ne _ _ (fun e => hw.1 (by rw [e]))
    | vec _ | byte _ | cf => rfl
    | zf => exact absurd rfl hw.2.1
    | sf => exact absurd rfl hw.2.2.1
    | of => exact absurd rfl hw.2.2.2
  | vpxor d a b | vpaddd d a b =>
    simp only [exec, need] at h
    split at h <;> cases h
    exact vec hw
  | mov d y =>
    simp only [exec, Option.map_eq_some_iff] at h
    obtain ⟨v, _, rfl⟩ := h
    exact reg hw
  | cmp a y =>
    simp only [exec, Option.map_eq_some_iff] at h
    obtain ⟨v, _, rfl⟩ := h
    exact flg hw
  | xor d y | add d y | adc d y | sub d y =>
    simp only [exec, Option.map_eq_some_iff] at h
    obtain ⟨v, _, rfl⟩ := h
    simp only [writes, not_or] at hw
    exact (flg hw.2).trans (reg hw.1)
  | mul y =>
    simp only [exec, Option.map_eq_some_iff] at h
    obtain ⟨v, _, rfl⟩ := h
    simp only [writes, not_or] at hw
    exact (flg hw.2.2).trans ((reg hw.2.1).trans (reg hw.1))
  | mulx hi lo y =>
    simp only [exec] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨v, _, rfl⟩ := h
      simp only [writes, not_or] at hw
      exact (reg hw.1).trans (reg hw.2)
    · cases h
  | adcx d y | adox d y =>
    simp only [exec] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨v, _, rfl⟩ := h
      simp only [writes, not_or] at hw
      cases x with
      | reg r => exact upd_ne _ _ (fun e => hw.1 (by rw [e]))
      | cf | of => first | rfl | exact absurd rfl hw.2
      | _ => rfl
    · cases h

def places (R V : Type) [DecidableEq R] [DecidableEq V] [Regs R] (env : Env) :
    Places (arch R V env) where
  Place := Place R V
  Val := Place.Val
  get := get
  writes := writes env
  frame h hw := frame env h hw

end Asm.X86
