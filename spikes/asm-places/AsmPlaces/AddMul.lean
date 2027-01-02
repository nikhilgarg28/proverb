import AsmPlaces.RiscV
import AsmPlaces.Limbs
/-!
# GMP's `__gmpn_addmul_1` for RISC-V, as shipped

`(r, u, n, v)` arrive in `a0..a3`. It adds `u * v` to `r` and returns the high
limb. There is no carry flag, so the carries are worked out with `sltu`.
-/
namespace Asm.RiscV.AddMul
open Asm

variable (env : Env)

def body : Prog (arch env) :=
  [ .op (.li .a6 0),
    .label "top",
    .op (.ld .a7 .a1 0),
    .op (.addi .a1 .a1 8),
    .op (.ld .a4 .a0 0),
    .op (.addi .a0 .a0 8),
    .op (.mul .a5 .a7 .a3),
    .op (.addi .a2 .a2 (-1)),
    .op (.mulhu .a7 .a7 .a3),
    .op (.add .a5 .a5 .a4),
    .op (.add .a6 .a6 .a5),
    .op (.sltu .a4 .a5 .a4),
    .op (.add .a4 .a4 .a7),
    .op (.sltu .a5 .a6 .a5),
    .op (.sd .a6 .a0 (-8)),
    .op (.add .a6 .a4 .a5),
    .jcc (.bne .a2 .zero) "top",
    .op (.mv .a0 .a6),
    .exit ]

structure Needs (n : Nat) (s : St) : Prop where
  pos : 0 < n
  fits : 8 * n ≤ 2 ^ 64
  count : s.gpr .a2 = BitVec.ofNat 64 n
  rdU : ∀ i < n, all8 env.rd (limb (s.gpr .a1) i) = true
  rdR : ∀ i < n, all8 env.rd (limb (s.gpr .a0) i) = true
  wrR : ∀ i < n, all8 env.wr (limb (s.gpr .a0) i) = true
  apart : ∀ i j, i < j → j < n → Apart (limb (s.gpr .a0) i) (limb (s.gpr .a1) j)

def Gives (n : Nat) (s0 s : St) : Prop :=
  val s.mem (s0.gpr .a0) n + (s.gpr .a0).toNat * 2 ^ (64 * n) =
    val s0.mem (s0.gpr .a0) n + val s0.mem (s0.gpr .a1) n * (s0.gpr .a3).toNat

structure Top (n : Nat) (s0 s : St) (i : Nat) : Prop where
  lt : i < n
  a0 : s.gpr .a0 = limb (s0.gpr .a0) i
  a1 : s.gpr .a1 = limb (s0.gpr .a1) i
  a2 : s.gpr .a2 = BitVec.ofNat 64 (n - i)
  a3 : s.gpr .a3 = s0.gpr .a3
  sum : val s.mem (s0.gpr .a0) i + (s.gpr .a6).toNat * 2 ^ (64 * i) =
    val s0.mem (s0.gpr .a0) i + val s0.mem (s0.gpr .a1) i * (s0.gpr .a3).toNat
  r : ∀ j, i ≤ j → j < n → read64 s.mem (limb (s0.gpr .a0) j) = read64 s0.mem (limb (s0.gpr .a0) j)
  u : ∀ j, i ≤ j → j < n → read64 s.mem (limb (s0.gpr .a1) j) = read64 s0.mem (limb (s0.gpr .a1) j)

def facts (n : Nat) (s0 : St) : Label → St → Prop := fun _ s => ∃ i, Top n s0 s i

theorem limb_succ (a : W64) (i : Nat) : limb a i + 8 = limb a (i+1) := by simp only [limb]; bv_omega
theorem limb_back (a : W64) (i : Nat) : limb a i + 8 + -8 = limb a i := by simp only [limb]; bv_omega

/-- One limb of the product. `u*v + r + c` fits in two limbs, so the high limb
never overflows. -/
theorem step (u v r c : W64) :
    let lo := u * v
    let hi := BitVec.ofNat 64 (u.toNat * v.toNat / 2^64)
    let t := lo + r
    let w := c + t
    let k1 : W64 := if t.toNat < r.toNat then 1 else 0
    let k2 : W64 := if w.toNat < t.toNat then 1 else 0
    w.toNat + (k1 + hi + k2).toNat * 2^64 = u.toNat * v.toNat + r.toNat + c.toNat := by
  have hu := u.isLt; have hv := v.isLt; have hr := r.isLt; have hc := c.isLt
  have hq : u.toNat * v.toNat ≤ (2^64-1) * (2^64-1) := Nat.mul_le_mul (by omega) (by omega)
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have e0 : (0 : W64).toNat = 0 := rfl
  have e1 : (1 : W64).toNat = 1 := rfl
  split <;> split <;> rename_i h1 h2 <;> simp only [e0, e1] <;>
    generalize u.toNat * v.toNat = q at * <;> omega

/-- There are no calls here. -/
theorem calls : callsOk (body env) := by
  intro a b l k e
  have : (Line.call l k : Line _) ∈ body env := by rw [e]; simp
  simp [body] at this

theorem checked {n : Nat} {s0 : St} (h : Needs env n s0) :
    Checked (A := arch env) (body env) (facts n s0) (· = s0) (Gives n s0) := by
  refine ⟨?_, ?_, calls env⟩
  · rintro s rfl
    refine ⟨_, rfl, 0, h.pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [St.set, limb, val, h.count]
  · refine ⟨?_, trivial⟩
    rintro s ⟨i, t⟩
    have aU : s.gpr .a1 + 0 = limb (s0.gpr .a1) i := by rw [t.a1]; exact BitVec.add_zero _
    have aR : s.gpr .a0 + 0 = limb (s0.gpr .a0) i := by rw [t.a0]; exact BitVec.add_zero _
    refine ⟨_, ite_eq_left ?_, _, rfl, _, ite_eq_left ?_, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl,
      _, rfl, _, rfl, _, rfl, _, ite_eq_left ?_, _, rfl, ?_⟩
    · exact (congrArg _ aU).trans (h.rdU i t.lt)
    · exact (congrArg _ aR).trans (h.rdR i t.lt)
    · refine Eq.trans (congrArg (all8 env.wr) ?_) (h.wrR i t.lt)
      exact (congrArg (· + 8 + -8) t.a0).trans (limb_back _ _)
    -- What the loop has done by the time it reaches `bnez`.
    have w1 := step (read64 s.mem (limb (s0.gpr .a1) i)) (s.gpr .a3)
      (read64 s.mem (limb (s0.gpr .a0) i)) (s.gpr .a6)
    have lt := t.lt
    have fits := h.fits
    suffices key : ∀ (u : St) (w c : W64),
        w.toNat + c.toNat * 2^64 = (read64 s.mem (limb (s0.gpr .a1) i)).toNat * (s.gpr .a3).toNat +
          (read64 s.mem (limb (s0.gpr .a0) i)).toNat + (s.gpr .a6).toNat →
        u.gpr .a0 = s.gpr .a0 + 8 → u.gpr .a1 = s.gpr .a1 + 8 → u.gpr .a2 = s.gpr .a2 + -1 →
        u.gpr .a3 = s.gpr .a3 → u.gpr .a6 = c → u.mem = write64 s.mem (limb (s0.gpr .a0) i) w →
        wp (A := arch env) (at_ (body env)) (defined (body env)) (facts n s0) (Gives n s0)
          [.jcc (.bne .a2 .zero) "top", .op (.mv .a0 .a6), .exit] u by
      refine key _ _ _ w1 ?_ ?_ ?_ ?_ ?_ ?_
      · simp [St.set, St.get]
      · simp [St.set, St.get]
      · simp [St.set, St.get]
      · simp [St.set, St.get]
      · simp [St.set, St.get, t.a0, t.a1]
      · simp [St.set, St.get, t.a0, t.a1]
        rw [show ∀ x : W64, x + 8#64 + 18446744073709551608#64 = x by intro x; bv_omega]
    intro u w c hw u0 u1 u2 u3 u6 um
    have cnt : u.gpr .a2 = BitVec.ofNat 64 (n - (i+1)) := by rw [u2, t.a2]; bv_omega
    have sum' : val u.mem (s0.gpr .a0) (i+1) + c.toNat * 2 ^ (64 * (i+1)) =
        val s0.mem (s0.gpr .a0) (i+1) + val s0.mem (s0.gpr .a1) (i+1) * (s0.gpr .a3).toNat := by
      have old := t.sum
      rw [um, val_write fits lt]
      simp only [val, ← t.r i (Nat.le_refl _) lt, ← t.u i (Nat.le_refl _) lt]
      rw [t.a3] at hw
      have e : 2 ^ (64 * (i+1)) = 2^64 * 2 ^ (64 * i) := by rw [← Nat.pow_add]; congr 1; omega
      rw [e]
      have := congrArg (· * 2 ^ (64 * i)) hw
      simp only [Nat.add_mul, Nat.mul_assoc] at this ⊢
      rw [Nat.mul_comm (2 ^ (64 * i)) (s0.gpr .a3).toNat]
      omega
    refine ⟨fun hc => ⟨by simp [defined, body, addr], i+1, ?_⟩, fun hc => ⟨_, rfl, ?_⟩⟩
    · have hz : decide (u.gpr .a2 ≠ 0) = true := hc
      have ne : i + 1 ≠ n := fun e => by
        rw [cnt, e, Nat.sub_self] at hz; exact absurd hz (by decide)
      refine ⟨by omega, by rw [u0, t.a0, limb_succ], by rw [u1, t.a1, limb_succ], cnt,
        u3.trans t.a3, by rw [u6]; exact sum', ?_, ?_⟩
      · intro j h1 h2
        rw [um, ← t.r j (by omega) h2]
        exact read64_write64_apart (limb_apart fits lt h2 (by omega))
      · intro j h1 h2
        rw [um, ← t.u j (by omega) h2]
        exact read64_write64_apart (h.apart i j (by omega) h2)
    · have hz : decide (u.gpr .a2 ≠ 0) = false := hc
      have e : i + 1 = n := by
        have : u.gpr .a2 = 0 := by simpa using hz
        rw [cnt] at this; bv_omega
      subst e
      show val u.mem _ _ + (u.gpr .a6).toNat * _ = _
      rw [u6, sum']

/-- Everything a caller of the shipped machine code may rely on. -/
theorem correct {env : Env} {n : Nat} {s0 : St} (h : Needs env n s0) (k : Nat) :
    match steps (link (body env)) k (.run 0 s0) with
    | .fault => False
    | .done s => Gives n s0 s ∧
        s.gpr .ra = s0.gpr .ra ∧ s.gpr .sp = s0.gpr .sp ∧ s.gpr .s0 = s0.gpr .s0 ∧
        s.gpr .s1 = s0.gpr .s1 ∧ ∀ a, env.wr a = false → s.mem a = s0.mem a
    | .run _ _ => True := by
  have hs := sound (checked env h) (s := s0) rfl k
  generalize hc : steps (link (body env)) k (.run 0 s0) = c at hs
  cases c with
  | fault => exact hs
  | run _ _ => trivial
  | done s =>
    let L := places env
    let W : L.Place → Prop := fun x => match x with
      | .reg r => r = .a0 ∨ r = .a1 ∨ r = .a2 ∨ r = .a4 ∨ r = .a5 ∨ r = .a6 ∨ r = .a7
      | .byte a => env.wr a = true
    have within : Within L W (body env) := by
      refine ⟨trivial, ?_⟩
      show ∀ o ∈ ops (body env), ∀ x, writes env o x → W x
      repeat' first
        | exact List.forall_mem_nil _
        | refine List.forall_mem_cons.2 ⟨?_, ?_⟩
      all_goals intro x hx; cases x <;> simp_all [writes, W]
    have keep := fun x hx => unchanged L within hc (x := x) hx
    exact ⟨hs, keep (.reg .ra) (by simp [W]), keep (.reg .sp) (by simp [W]),
      keep (.reg .s0) (by simp [W]), keep (.reg .s1) (by simp [W]),
      fun a ha => keep (.byte a) (by simp [W, ha])⟩

end Asm.RiscV.AddMul
