import AsmPlaces.Borrow
import AsmPlaces.Mem
/-!
# A small 64-bit RISC-V

No flags: a branch compares two registers. `x0` always reads as zero.
-/
namespace Asm.RiscV
open Asm

structure Env where
  rd : W64 → Bool
  wr : W64 → Bool

inductive Reg | zero | ra | sp | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | s0 | s1
  deriving DecidableEq, Repr

structure St where
  gpr : Reg → W64
  mem : Mem

def St.get (s : St) (r : Reg) : W64 := if r = .zero then 0 else s.gpr r
def St.set (s : St) (d : Reg) (v : W64) : St :=
  { s with gpr := fun x => if x = d then v else s.gpr x }

@[simp] theorem get_set_same {s : St} {d : Reg} {v : W64} (h : d ≠ .zero) :
    (s.set d v).get d = v := by simp [St.get, St.set, h]
@[simp] theorem get_set_ne {s : St} {d x : Reg} {v : W64} (h : x ≠ d) :
    (s.set d v).get x = s.get x := by simp [St.get, St.set, h]

inductive Op where
  | li (d : Reg) (v : W64)
  | mv (d a : Reg)
  | addi (d a : Reg) (v : W64)
  | add (d a b : Reg)
  | sub (d a b : Reg)
  | mul (d a b : Reg)
  | mulhu (d a b : Reg)
  | sltu (d a b : Reg)
  | ld (d a : Reg) (off : W64)
  | sd (v a : Reg) (off : W64)

inductive Cond | bne (a b : Reg) | beq (a b : Reg) | bltu (a b : Reg)

variable (env : Env)

def exec : Op → St → Option St
  | .li d v, s => some (s.set d v)
  | .mv d a, s => some (s.set d (s.get a))
  | .addi d a v, s => some (s.set d (s.get a + v))
  | .add d a b, s => some (s.set d (s.get a + s.get b))
  | .sub d a b, s => some (s.set d (s.get a - s.get b))
  | .mul d a b, s => some (s.set d (s.get a * s.get b))
  | .mulhu d a b, s => some (s.set d (BitVec.ofNat 64 ((s.get a).toNat * (s.get b).toNat / 2^64)))
  | .sltu d a b, s => some (s.set d (if (s.get a).toNat < (s.get b).toNat then 1 else 0))
  | .ld d a off, s =>
      if all8 env.rd (s.get a + off) then some (s.set d (read64 s.mem (s.get a + off))) else none
  | .sd v a off, s =>
      if all8 env.wr (s.get a + off) then some { s with mem := write64 s.mem (s.get a + off) (s.get v) }
      else none

def arch : Arch where
  S := St
  Op := Op
  Cond := Cond
  Ind := Reg
  exec := exec env
  holds c s := match c with
    | .bne a b => s.get a ≠ s.get b
    | .beq a b => s.get a = s.get b
    | .bltu a b => (s.get a).toNat < (s.get b).toNat
  target r s := (s.get r).toNat
  push n s := some (s.set .ra (BitVec.ofNat 64 n))
  pop s := some ((s.get .ra).toNat, s)

inductive Place | reg (r : Reg) | byte (a : W64)
def Place.Val : Place → Type | .reg _ => W64 | .byte _ => BitVec 8
def get (s : St) : (x : Place) → x.Val | .reg r => s.gpr r | .byte a => s.mem a

def writes : Op → Place → Prop
  | .li d _, x | .mv d _, x | .addi d _ _, x | .add d _ _, x | .sub d _ _, x | .mul d _ _, x
  | .mulhu d _ _, x | .sltu d _ _, x | .ld d _ _, x => x = .reg d
  | .sd _ _ _, x => ∃ a, x = .byte a ∧ env.wr a = true

theorem frame {o : Op} {s s' : St} {x : Place} (h : exec env o s = some s')
    (hw : ¬ writes env o x) : get s' x = get s x := by
  have reg {d : Reg} {v : W64} (hx : x ≠ .reg d) : get (s.set d v) x = get s x := by
    cases x with
    | reg r => exact ite_eq_right (fun e => hx (by rw [e]))
    | byte _ => rfl
  cases o with
  | ld d a off =>
    simp only [exec] at h; split at h <;> cases h
    exact reg hw
  | sd v a off =>
    simp only [exec] at h; split at h
    · rename_i ha
      cases h
      cases x with
      | reg _ => rfl
      | byte b => exact write64_other fun hb => hw ⟨b, rfl, all8_inWord ha hb⟩
    · cases h
  | _ => cases h; exact reg hw

def places : Places (arch env) where
  Place := Place
  Val := Place.Val
  get := get
  writes := writes env
  frame h hw := frame env h hw

end Asm.RiscV
