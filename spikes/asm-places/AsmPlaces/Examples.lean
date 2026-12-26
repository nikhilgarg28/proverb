import AsmPlaces.AddN
import AsmPlaces.AddMul
import AsmPlaces.Rename
import AsmPlaces.Calls
/-! # Small checks that the rules say what they should -/
namespace Asm

/-! ## Processor features -/
namespace X86
variable {R V : Type} [DecidableEq R] [DecidableEq V] [Regs R] {env : Env}

/-- Without the fact that the processor has AVX2, code that uses it cannot be
checked, whatever promise is asked of it. -/
theorem needs_avx2 {f dom Γ Q} {d a b : V} {r : Prog (arch R V env)} {s : St R V}
    (h : wp (A := arch R V env) f dom Γ Q (.op (.vpaddd d a b) :: r) s) : env.has .avx2 = true := by
  obtain ⟨s', hx, _⟩ := h
  simp only [arch, exec, need] at hx
  split at hx
  · assumption
  · cases hx

/-- With the fact, it runs and leaves the flags and general registers alone. -/
example (h : env.has .avx2 = true) (d a b : V) (s : St R V) :
    wp (A := arch R V env) (fun _ => 0) (fun _ => False) (fun _ _ => False)
      (fun t => t.vec d = lanes8 (· + ·) (s.vec a) (s.vec b) ∧ t.gpr = s.gpr ∧ t.cf = s.cf)
      [.op (.vpaddd d a b)] s :=
  ⟨s.setv d _, by simp only [arch, exec, need, h, ite_true], upd_same _ _ _, rfl, rfl⟩

/-! ## Two open registers must not become one -/

inductive Two | rax | rdx | rsp | x | y deriving DecidableEq
instance : Regs Two := ⟨.rax, .rdx, .rsp⟩

/-- `x = 1; y = 2; x += y` for any registers `x` and `y`. -/
def three (x y : R) : Prog (arch R V env) :=
  [.op (.mov x (.imm 1)), .op (.mov y (.imm 2)), .op (.add x (.reg y))]

theorem three_ok (f dom Γ) (s : St Two V) :
    wp (A := arch Two V env) f dom Γ (fun t => t.gpr .x = 3) (three .x .y) s :=
  ⟨_, rfl, _, rfl, _, rfl, by simp [wp, St.set, St.flags, upd, addc]⟩

/-- So it holds for every pair of different real registers. -/
theorem three_real {R' V' : Type} [DecidableEq R'] [DecidableEq V'] [Regs R'] (m : Assign Two V R' V')
    (f dom) (s : St R' V') :
    wp (A := arch R' V' env) f dom (fun _ _ => False) (fun t => t.gpr (m.r .x) = 3)
      (three (m.r .x) (m.r .y)) s :=
  Emb.wp (m.emb env) (Γ := fun _ _ => False) (three_ok f dom _ (m.pull s))

/-- Mapping both to one register gives 4. This is why two `&mut` must differ. -/
theorem three_aliased (r : R) (f dom Γ) (s : St R V) :
    wp (A := arch R V env) f dom Γ (fun t => t.gpr r = 4) (three r r) s :=
  ⟨_, rfl, _, rfl, _, rfl, by simp [wp, St.set, St.flags, upd, addc]⟩

/-- Reading and writing one register in one instruction is fine: the source is
read before the write. -/
theorem double_ok (r : R) (f dom Γ) (s : St R V) :
    wp (A := arch R V env) f dom Γ (fun t => t.gpr r = s.gpr r + s.gpr r) [.op (.add r (.reg r))] s :=
  ⟨_, rfl, by simp [wp, St.set, St.flags, upd, addc]⟩

/-! ## The shipped add, in any other registers -/

theorem AddN.any_registers {n : Nat} {s0 : S} (h : Needs env n s0) (m : Assign Reg (Fin 16) Reg (Fin 16)) :
    Checked (A := A env) ((m.emb env).prog (body env)) (fun l t => facts n s0 l (m.pull t))
      (fun t => m.pull t = s0) (fun t => Gives n s0 (m.pull t)) :=
  Emb.checked (m.emb env) (checked h)

/-! ## Reading past the end, inside a page -/

/-- Protection covers whole pages. -/
def PageWise (p : W64 → Bool) : Prop := ∀ x y : W64, x.toNat / 4096 = y.toNat / 4096 → p x = p y

/-- A load that stays inside one page does not fault if one byte of it may be
read. `strlen` depends on this in two ways: it checks the offset in the page
before its first load, and after that its loads are aligned. -/
theorem load_in_page {p : W64 → Bool} (h : PageWise p) {a : W64} {n i : Nat}
    (ha : a.toNat % 4096 + n ≤ 4096) (hi : i < n) (hp : p (a + BitVec.ofNat 64 i) = true) :
    ∀ j < n, p (a + BitVec.ofNat 64 j) = true := by
  intro j hj
  rw [← hp]
  apply h
  have := a.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem aligned_load {p : W64 → Bool} (h : PageWise p) {a : W64} (ha : a.toNat % 32 = 0) {i : Nat}
    (hi : i < 32) (hp : p (a + BitVec.ofNat 64 i) = true) :
    ∀ j < 32, p (a + BitVec.ofNat 64 j) = true :=
  load_in_page h (by omega) hi hp

end X86

/-! ## Calls: `quad` calls `dbl` twice, and `quad2` tail-calls `quad` -/
namespace RiscV.Quad
variable (env : Env)

def body : Prog (arch env) :=
  [ .label "dbl", .op (.add .a0 .a0 .a0), .ret,
    .label "quad", .op (.mv .a4 .ra), .call "dbl" "k1",
    .label "k1", .call "dbl" "k2",
    .label "k2", .op (.mv .ra .a4), .ret,
    .label "quad2", .op (.addi .a0 .a0 1), .jmp "quad" ]

def prog : Prog (arch env) := body env ++ [.label "halt"]

def fns : Fns (arch env) where
  isFn l := l = "dbl" ∨ l = "quad" ∨ l = "quad2"
  needs _ _ := True
  gives f s0 s := (f = "dbl" → s.gpr .a0 = 2 * s0.gpr .a0 ∧ s.gpr .a4 = s0.gpr .a4) ∧
    (f = "quad" → s.gpr .a0 = 4 * s0.gpr .a0) ∧ (f = "quad2" → s.gpr .a0 = 4 * (s0.gpr .a0 + 1))
  inside f s0 l s := f = "quad" ∧ s.gpr .a4 = s0.gpr .ra ∧
    (l = "k1" ∧ s.gpr .a0 = 2 * s0.gpr .a0 ∨ l = "k2" ∧ s.gpr .a0 = 4 * s0.gpr .a0)
  ra s := (s.gpr .ra).toNat

theorem ok : FnsOk (fns env) (prog env) := by
  have at1 : at_ (prog env) "k1" = 4 := by simp [prog, body, at_, addr]
  have at2 : at_ (prog env) "k2" = 5 := by simp [prog, body, at_, addr]
  have def_ : ∀ l, l = "dbl" ∨ l = "quad" ∨ l = "k1" ∨ l = "k2" → defined (prog env) l := by
    rintro l (rfl | rfl | rfl | rfl) <;> simp [prog, body, defined, addr]
  refine ⟨fun a b f e hf s _ => ?_, fun a b l e f s0 s hf hi => ?_, callsOk_of ?_⟩
  · have hm : (f, b) ∈ after (prog env) := e ▸ mem_after
    simp only [prog, body, after, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨_, rfl, _, rfl, ?_⟩
      simp [fns, St.set, St.get]; bv_omega
    · refine ⟨_, rfl, _, rfl, def_ _ (by simp), by simp [fns], trivial, def_ _ (by simp), ?_, ?_⟩
      · rw [at1]; rfl
      · intro s2 h2; have := h2.1 rfl
        simp [fns, St.set, St.get] at this ⊢; exact ⟨this.2, this.1⟩
    · simp [fns] at hf
    · simp [fns] at hf
    · refine ⟨_, rfl, def_ _ (by simp), Or.inr ⟨by simp [fns], trivial, rfl, ?_⟩⟩
      intro s' h
      have := h.2.1 rfl
      simp [fns, St.set, St.get] at this ⊢; exact this
    · simp [fns] at hf
  · have hm : (l, b) ∈ after (prog env) := e ▸ mem_after
    obtain ⟨rfl, hs, ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩ := hi <;>
      simp [prog, body, after] at hm <;> subst hm
    · refine ⟨_, rfl, def_ _ (by simp), by simp [fns], trivial, def_ _ (by simp), ?_, ?_⟩
      · rw [at2]; rfl
      · intro s2 h2; have := h2.1 rfl
        simp [fns, St.set] at this ⊢
        exact ⟨this.2.trans hs, by rw [this.1, h1]; bv_omega⟩
    · refine ⟨_, rfl, s.set .ra (s.get .a4), ?_, ?_⟩
      · simp [arch, St.set, St.get, fns, hs]
      · simp [fns, St.set, h1]
  · simp [prog, body, returns, at_, addr]

/-- So the linked code of all three can be called from outside. -/
theorem quad2_correct {s : St} (hr : (s.gpr .ra).toNat = at_ (prog env) "halt") (n : Nat) :
    Good (A := arch env) (fun s' => s'.gpr .a0 = 4 * (s.gpr .a0 + 1))
      (steps (link (prog env)) n (.run (at_ (prog env) "quad2") s)) := by
  have := calls_sound (F := fns env) (halt := "halt") (body := body env) (ok env)
    (by simp [body, defined, addr]) (by simp [fns]) (by simp [fns])
    (f := "quad2") (by simp [fns]) (by simp [body, defined, addr]) (s := s) trivial hr n
  revert this
  show Good _ (steps (link (prog env)) n (.run (at_ (prog env) "quad2") s)) → _
  generalize steps (link (prog env)) n _ = c
  cases c with
  | done s' => intro h; exact h.2.2 rfl
  | _ => exact id

end RiscV.Quad
end Asm
