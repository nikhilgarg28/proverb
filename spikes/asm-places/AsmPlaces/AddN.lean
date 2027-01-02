import AsmPlaces.X86
import AsmPlaces.Limbs
/-!
# libgcrypt's `_gcry_mpih_add_n`, as shipped

`(p, a, b, n)` arrive in `rdi, rsi, rdx, rcx`. The carry flag stays live across
the loop: `inc` and `jne` are chosen because they leave it alone.
-/
namespace Asm.X86.AddN
open Asm

inductive Reg | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

instance : Regs Reg := ⟨.rax, .rdx, .rsp⟩

abbrev S := St Reg (Fin 16)
def at8 (b i : Reg) : Addr Reg := ⟨b, some (i, 8), 0⟩

variable (env : Env)
abbrev A := arch Reg (Fin 16) env

def body : Prog (A env) :=
  [ .op (.lea .rsi (at8 .rsi .rcx)),
    .op (.lea .rdi (at8 .rdi .rcx)),
    .op (.lea .rdx (at8 .rdx .rcx)),
    .op (.neg .rcx),
    .op (.xor32 .rax .rax),
    .label "top",
    .op (.mov .rax (.mem (at8 .rsi .rcx))),
    .op (.mov .r10 (.mem (at8 .rdx .rcx))),
    .op (.adc .rax (.reg .r10)),
    .op (.store (at8 .rdi .rcx) .rax),
    .op (.inc .rcx),
    .jcc .ne "top",
    .op (.mov .rax (.reg .rcx)),
    .op (.adc .rax (.reg .rax)),
    .exit ]

/-- What the caller owes. The result may be one of the inputs, or apart from them. -/
structure Needs (n : Nat) (s : S) : Prop where
  pos : 0 < n
  fits : 8 * n ≤ 2 ^ 64
  count : s.gpr .rcx = BitVec.ofNat 64 n
  rdA : ∀ i < n, all8 env.rd (limb (s.gpr .rsi) i) = true
  rdB : ∀ i < n, all8 env.rd (limb (s.gpr .rdx) i) = true
  wrP : ∀ i < n, all8 env.wr (limb (s.gpr .rdi) i) = true
  apA : ∀ i j, i < j → j < n → Apart (limb (s.gpr .rdi) i) (limb (s.gpr .rsi) j)
  apB : ∀ i j, i < j → j < n → Apart (limb (s.gpr .rdi) i) (limb (s.gpr .rdx) j)

/-- The sum, with the carry out in `rax`. -/
def Gives (n : Nat) (s0 s : S) : Prop :=
  val s.mem (s0.gpr .rdi) n + (s.gpr .rax).toNat * 2 ^ (64 * n) =
    val s0.mem (s0.gpr .rsi) n + val s0.mem (s0.gpr .rdx) n

/-- What `top` needs: `i` limbs are done and the carry is in the flag. -/
structure Top (n : Nat) (s0 s : S) (i : Nat) : Prop where
  lt : i < n
  rsi : s.gpr .rsi = s0.gpr .rsi + BitVec.ofNat 64 (8 * n)
  rdi : s.gpr .rdi = s0.gpr .rdi + BitVec.ofNat 64 (8 * n)
  rdx : s.gpr .rdx = s0.gpr .rdx + BitVec.ofNat 64 (8 * n)
  rcx : s.gpr .rcx = BitVec.ofNat 64 i - BitVec.ofNat 64 n
  sum : val s.mem (s0.gpr .rdi) i + s.cf.toNat * 2 ^ (64 * i) =
    val s0.mem (s0.gpr .rsi) i + val s0.mem (s0.gpr .rdx) i
  a : ∀ j, i ≤ j → j < n → read64 s.mem (limb (s0.gpr .rsi) j) = read64 s0.mem (limb (s0.gpr .rsi) j)
  b : ∀ j, i ≤ j → j < n → read64 s.mem (limb (s0.gpr .rdx) j) = read64 s0.mem (limb (s0.gpr .rdx) j)

def facts (n : Nat) (s0 : S) : Label → S → Prop := fun _ s => ∃ i, Top n s0 s i

theorem addc_eq (x y : W64) (c : Bool) :
    (addc x y c).1.toNat + (addc x y c).2.toNat * 2^64 = x.toNat + y.toNat + c.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have hc : ((if c then 1 else 0 : W64)).toNat = c.toNat := by cases c <;> rfl
  have hb : c.toNat ≤ 1 := by cases c <;> decide
  by_cases h : 2^64 ≤ x.toNat + y.toNat + c.toNat
  · simp only [addc, h, decide_true, Bool.toNat_true, BitVec.toNat_add, hc]; omega
  · simp only [addc, h, decide_false, Bool.toNat_false, BitVec.toNat_add, hc]; omega

theorem limb_end (a c : W64) (i n : Nat) (hc : c = BitVec.ofNat 64 i - BitVec.ofNat 64 n) :
    a + BitVec.ofNat 64 (8 * n) + c * 8 + 0 = limb a i := by
  subst hc; simp only [limb]; bv_omega

theorem at_label {n i : Nat} {s0 s : S} (h : Top n s0 s i) {r : Reg} {x : W64}
    (hr : s.gpr r = x + BitVec.ofNat 64 (8 * n)) : (at8 r .rcx).at s = limb x i := by
  simp only [at8, Addr.at, hr]; exact limb_end _ _ _ _ h.rcx

theorem exec_load {d : Reg} {a : Addr Reg} {s : S} {x : W64} (ha : a.at s = x)
    (hr : all8 env.rd x = true) :
    exec env (.mov d (.mem a)) s = some (s.set d (read64 s.mem x)) := by
  simp [exec, Src.val, ha, hr]

theorem exec_store {r : Reg} {a : Addr Reg} {s : S} {x : W64} (ha : a.at s = x)
    (hr : all8 env.wr x = true) :
    exec env (.store a r) s = some { s with mem := write64 s.mem x (s.gpr r) } := by
  simp [exec, ha, hr]

/-- There are no calls here. -/
theorem calls : callsOk (body env) := by
  intro a b l k e
  have : (Line.call l k : Line _) ∈ body env := by rw [e]; simp
  simp [body] at this

variable {env} in
theorem checked {n : Nat} {s0 : S} (h : Needs env n s0) :
    Checked (A := A env) (body env) (facts n s0) (· = s0) (Gives n s0) := by
  refine ⟨?_, ?_, calls env⟩
  · rintro s rfl
    refine ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl, ?_⟩
    refine ⟨0, h.pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [St.set, St.flags, upd, at8, Addr.at, h.count, val] <;> bv_omega
  · refine ⟨?_, trivial⟩
    rintro s ⟨i, t⟩
    have ha := h.rdA i t.lt
    have hb := h.rdB i t.lt
    have hp := h.wrP i t.lt
    have aA := at_label t t.rsi
    have aB := at_label t t.rdx
    have aP := at_label t t.rdi
    -- The four instructions that touch memory, and what each leaves behind.
    refine ⟨_, exec_load env aA ha, _, exec_load env (d := .r10) (x := limb (s0.gpr .rdx) i) ?_ hb,
      _, rfl, _, exec_store env (x := limb (s0.gpr .rdi) i) ?_ hp, _, rfl, ?_⟩
    · simpa [at8, Addr.at, St.set, upd] using aB
    · simpa [at8, Addr.at, St.set, St.flags, upd] using aP
    have step := addc_eq (read64 s.mem (limb (s0.gpr .rsi) i)) (read64 s.mem (limb (s0.gpr .rdx) i)) s.cf
    have vw := val_write (m := s.mem) (a := s0.gpr .rdi)
      (v := (addc (read64 s.mem (limb (s0.gpr .rsi) i)) (read64 s.mem (limb (s0.gpr .rdx) i)) s.cf).1) h.fits t.lt
    have sum' : val (write64 s.mem (limb (s0.gpr .rdi) i)
          (addc (read64 s.mem (limb (s0.gpr .rsi) i)) (read64 s.mem (limb (s0.gpr .rdx) i)) s.cf).1)
          (s0.gpr .rdi) (i+1) +
        (addc (read64 s.mem (limb (s0.gpr .rsi) i)) (read64 s.mem (limb (s0.gpr .rdx) i)) s.cf).2.toNat
          * 2 ^ (64 * (i+1)) =
        val s0.mem (s0.gpr .rsi) (i+1) + val s0.mem (s0.gpr .rdx) (i+1) := by
      have old := t.sum
      rw [vw]
      simp only [val, ← t.a i (Nat.le_refl _) t.lt, ← t.b i (Nat.le_refl _) t.lt]
      generalize addc _ _ _ = r at *
      generalize (read64 s.mem _).toNat = x at *
      generalize (read64 s.mem _).toNat = y at *
      have e : 2 ^ (64 * (i+1)) = 2^64 * 2 ^ (64 * i) := by rw [← Nat.pow_add]; congr 1; omega
      rw [e]
      have := congrArg (· * 2 ^ (64 * i)) step
      simp only [Nat.add_mul, Nat.mul_assoc] at this
      omega
    generalize hr : addc _ _ _ = r at *
    have rc : s.gpr .rcx + 1 = BitVec.ofNat 64 (i+1) - BitVec.ofNat 64 n := by rw [t.rcx]; bv_omega
    have fits := h.fits
    have lt := t.lt
    -- Zero after `inc` means every limb is done.
    have last : (s.gpr .rcx + 1 = 0) ↔ i + 1 = n := by rw [rc]; constructor <;> intro _ <;> bv_omega
    -- What the loop has done by the time it reaches `jne`.
    suffices key : ∀ u : S, u.gpr .rcx = s.gpr .rcx + 1 → u.cf = r.2 →
        u.zf = decide (s.gpr .rcx + 1 = 0) → u.mem = write64 s.mem (limb (s0.gpr .rdi) i) r.1 →
        u.gpr .rsi = s.gpr .rsi → u.gpr .rdi = s.gpr .rdi → u.gpr .rdx = s.gpr .rdx →
        wp (A := A env) (at_ (body env)) (defined (body env)) (facts n s0) (Gives n s0)
          [.jcc .ne "top", .op (.mov .rax (.reg .rcx)), .op (.adc .rax (.reg .rax)), .exit] u by
      refine key _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [St.set, St.flags, upd, hr]
    intro u ucx ucf uzf umem usi udi udx
    refine ⟨fun hc => ⟨by simp [defined, body, addr], i+1, ?_⟩, fun hc => ⟨_, rfl, _, rfl, ?_⟩⟩
    · have hz : (!u.zf) = true := hc
      rw [uzf] at hz
      have ne : i + 1 ≠ n := fun e => by rw [last.2 e] at hz; exact absurd hz (by decide)
      refine ⟨by omega, usi.trans t.rsi, udi.trans t.rdi, udx.trans t.rdx, ucx.trans rc,
        by rw [umem, ucf]; exact sum', ?_, ?_⟩
      · intro j h1 h2
        rw [umem, ← t.a j (by omega) h2]
        exact read64_write64_apart (h.apA i j (by omega) h2)
      · intro j h1 h2
        rw [umem, ← t.b j (by omega) h2]
        exact read64_write64_apart (h.apB i j (by omega) h2)
    · have hz : (!u.zf) = false := hc
      rw [uzf] at hz
      have e : i + 1 = n := last.1 (by simpa using hz)
      subst e
      show val u.mem _ _ + (addc (u.gpr .rcx) (u.gpr .rcx) u.cf).1.toNat * _ = _
      rw [← sum', ucx, last.2 rfl, ucf, umem]
      cases r.2 <;> rfl

/-- Everything a caller of the shipped machine code may rely on: it never
faults, and when it finishes, `p` holds the sum, `rax` the carry, and every
register, flag and byte the body does not write is as it was. -/
theorem correct {env : Env} {n : Nat} {s0 : S} (h : Needs env n s0) (k : Nat) :
    match steps (link (body env)) k (.run 0 s0) with
    | .fault => False
    | .done s => Gives n s0 s ∧
        (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → r ≠ .rdi → r ≠ .r10 → s.gpr r = s0.gpr r) ∧
        s.vec = s0.vec ∧ ∀ a, env.wr a = false → s.mem a = s0.mem a
    | .run _ _ => True := by
  have hs := sound (checked h) (s := s0) rfl k
  generalize hc : steps (link (body env)) k (.run 0 s0) = c at hs
  cases c with
  | fault => exact hs
  | run _ _ => trivial
  | done s =>
    let L := places Reg (Fin 16) env
    let W : L.Place → Prop := fun x => match x with
      | .reg r => r = .rax ∨ r = .rcx ∨ r = .rdx ∨ r = .rsi ∨ r = .rdi ∨ r = .r10
      | .vec _ => False
      | .byte a => env.wr a = true
      | _ => True
    have within : Within L W (body env) := by
      refine ⟨trivial, ?_⟩
      show ∀ o ∈ ops (body env), ∀ x, writes env o x → W x
      repeat' first
        | exact List.forall_mem_nil _
        | refine List.forall_mem_cons.2 ⟨?_, ?_⟩
      all_goals intro x hx; cases x <;> simp_all [writes, isFlag, W]
    have keep := fun x hx => unchanged L within hc (x := x) hx
    refine ⟨hs, fun r h1 h2 h3 h4 h5 h6 => keep (.reg r) (by simp [W, *]),
      funext fun v => keep (.vec v) (by simp [W]), fun a ha => keep (.byte a) (by simp [W, ha])⟩

end Asm.X86.AddN
