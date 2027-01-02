import AsmPlaces.X86
/-!
# Choosing registers later

A body checked once with registers left open stays checked after each one is
mapped to a real register. The map must keep different registers different and
send fixed ones, such as `rax` for `mul`, to themselves.
-/
namespace Asm
set_option linter.unusedSectionVars false

/-- `V` runs inside `M`: each `V` instruction does to the view `pull` what its
image does to the machine. -/
structure Emb (V M : Arch) where
  op : V.Op → M.Op
  cond : V.Cond → M.Cond
  ind : V.Ind → M.Ind
  pull : M.S → V.S
  exec : ∀ o s, V.exec o (pull s) = (M.exec (op o) s).map pull
  holds : ∀ c s, V.holds c (pull s) = M.holds (cond c) s
  target : ∀ e s, V.target e (pull s) = M.target (ind e) s
  push : ∀ n s, V.push n (pull s) = (M.push n s).map pull
  pop : ∀ s, V.pop (pull s) = (M.pop s).map fun x => (x.1, pull x.2)

variable {V M : Arch} (E : Emb V M)

def Emb.line : Line V → Line M
  | .op o => .op (E.op o)
  | .label l => .label l
  | .jcc c l => .jcc (E.cond c) l
  | .jmp l => .jmp l
  | .jind e => .jind (E.ind e)
  | .call l k => .call l k
  | .ret => .ret
  | .exit => .exit

def Emb.prog (p : Prog V) : Prog M := p.map E.line

theorem Emb.addr (p : Prog V) (l : Label) : Asm.addr (E.prog p) l = Asm.addr p l := by
  induction p with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all [Emb.prog, Emb.line, Asm.addr]

variable {f : Label → Nat} {dom : Label → Prop} {Γ : Label → V.S → Prop} {Q : V.S → Prop}

theorem Emb.wp {p : Prog V} {s : M.S} (h : Asm.wp f dom Γ Q p (E.pull s)) :
    Asm.wp f dom (fun l t => Γ l (E.pull t)) (fun t => Q (E.pull t)) (E.prog p) s := by
  induction p generalizing s with
  | nil => exact h
  | cons x xs ih =>
    cases x with
    | op o =>
      obtain ⟨s', hx, hw⟩ := h
      rw [E.exec] at hx
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact ⟨t, ht, ih hw⟩
    | label l => exact h
    | jcc c l => exact ⟨fun hc => h.1 (by rw [E.holds]; exact hc), fun hc => ih (h.2 (by rw [E.holds]; exact hc))⟩
    | jmp l => exact h
    | jind e => obtain ⟨l, hd, ht, hg⟩ := h; exact ⟨l, hd, by rw [← ht, E.target], hg⟩
    | call l k =>
      obtain ⟨s', hx, hd, hg⟩ := h
      rw [E.push] at hx
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact ⟨t, ht, hd, hg⟩
    | ret =>
      obtain ⟨l, s', hx, hd, hg⟩ := h
      rw [E.pop] at hx
      obtain ⟨⟨a, t⟩, ht, he⟩ := Option.map_eq_some_iff.1 hx
      cases he
      exact ⟨l, t, ht, hd, hg⟩
    | exit => exact h

theorem Emb.size (p : Prog V) : Asm.size (E.prog p) = Asm.size p := by
  induction p with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all [Emb.prog, Emb.line, Asm.size]

theorem Emb.labels {p : Prog V} (h : labelsOk f dom Γ Q p) :
    labelsOk f dom (fun l t => Γ l (E.pull t)) (fun t => Q (E.pull t)) (E.prog p) := by
  induction p with
  | nil => trivial
  | cons x xs ih =>
    cases x with
    | label l => exact ⟨fun s hs => E.wp (h.1 _ hs), ih h.2⟩
    | op _ | jcc _ _ | jmp _ | jind _ | call _ _ | ret | exit => exact ih h

/-- Checked once, checked for every choice of registers. -/
theorem Emb.checked {p : Prog V} {P : V.S → Prop} (h : Checked p Γ P Q) :
    Checked (E.prog p) (fun l t => Γ l (E.pull t)) (fun t => P (E.pull t)) (fun t => Q (E.pull t)) := by
  have ha : at_ (E.prog p) = at_ p := by funext l; simp [at_, E.addr]
  have hd : defined (E.prog p) = defined p := by funext l; simp [defined, E.addr]
  constructor
  · intro s hs; rw [ha, hd]; exact E.wp (h.entry _ hs)
  · rw [ha, hd]; exact E.labels h.labels
  · intro a b l k e
    rw [ha]
    obtain ⟨a', b', e', ea, eb⟩ := List.map_eq_append_iff.1 e
    obtain ⟨x, c, e2, ex, ec⟩ := List.map_eq_cons_iff.1 eb
    cases x <;> simp [Emb.line] at ex
    obtain ⟨rfl, rfl⟩ := ex
    rw [h.calls a' c _ _ (by rw [e', e2]), ← ea]
    exact congrArg (· + 1) (E.size a').symm

namespace X86

variable {R V R' V' : Type} [DecidableEq R] [DecidableEq V] [Regs R]
  [DecidableEq R'] [DecidableEq V'] [Regs R']

/-- An assignment of registers: no two share one, and fixed ones stay put. -/
structure Assign (R V R' V' : Type) [Regs R] [Regs R'] where
  r : R → R'
  v : V → V'
  r_inj : ∀ a b, r a = r b → a = b
  v_inj : ∀ a b, v a = v b → a = b
  rax : r Regs.rax = Regs.rax
  rdx : r Regs.rdx = Regs.rdx
  rsp : r Regs.rsp = Regs.rsp

variable (m : Assign R V R' V')

def Assign.addr (a : Addr R) : Addr R' := ⟨m.r a.base, a.index.map fun x => (m.r x.1, x.2), a.disp⟩
def Assign.src : Src R → Src R'
  | .reg r => .reg (m.r r) | .imm v => .imm v | .mem a => .mem (m.addr a)

def Assign.op : Op R V → Op R' V'
  | .mov d s => .mov (m.r d) (m.src s)
  | .store a s => .store (m.addr a) (m.r s)
  | .lea d a => .lea (m.r d) (m.addr a)
  | .xor d s => .xor (m.r d) (m.src s)
  | .xor32 d s => .xor32 (m.r d) (m.r s)
  | .add d s => .add (m.r d) (m.src s)
  | .adc d s => .adc (m.r d) (m.src s)
  | .sub d s => .sub (m.r d) (m.src s)
  | .cmp a s => .cmp (m.r a) (m.src s)
  | .inc d => .inc (m.r d)
  | .dec d => .dec (m.r d)
  | .neg d => .neg (m.r d)
  | .mul s => .mul (m.src s)
  | .mulx h l s => .mulx (m.r h) (m.r l) (m.src s)
  | .adcx d s => .adcx (m.r d) (m.src s)
  | .adox d s => .adox (m.r d) (m.src s)
  | .vpxor d a b => .vpxor (m.v d) (m.v a) (m.v b)
  | .vpaddd d a b => .vpaddd (m.v d) (m.v a) (m.v b)

def Assign.pull (s : St R' V') : St R V :=
  { gpr := fun r => s.gpr (m.r r), vec := fun v => s.vec (m.v v)
    cf := s.cf, zf := s.zf, sf := s.sf, of := s.of, mem := s.mem }

theorem Assign.pull_set (s : St R' V') (d : R) (v : W64) :
    m.pull (s.set (m.r d) v) = (m.pull s).set d v := by
  simp only [pull, St.set, St.mk.injEq, and_true]
  funext x; simp only [upd]
  by_cases h : x = d
  · simp [h]
  · have : m.r x ≠ m.r d := fun e => h (m.r_inj _ _ e)
    simp [h, this]

theorem Assign.pull_setv (s : St R' V') (d : V) (v) :
    m.pull (s.setv (m.v d) v) = (m.pull s).setv d v := by
  simp only [pull, St.setv, St.mk.injEq, and_true, true_and]
  funext x; simp only [upd]
  by_cases h : x = d
  · simp [h]
  · have : m.v x ≠ m.v d := fun e => h (m.v_inj _ _ e)
    simp [h, this]

theorem Assign.pull_at (a : Addr R) (s : St R' V') : (m.addr a).at s = a.at (m.pull s) := by
  rcases a with ⟨b, i, d⟩; cases i <;> rfl

theorem Assign.pull_src (env : Env) (x : Src R) (s : St R' V') :
    (m.src x).val env s = x.val env (m.pull s) := by
  cases x with
  | mem a => simp only [src, Src.val, m.pull_at]; rfl
  | _ => rfl

theorem Assign.pull_flags (s : St R' V') (c o r) :
    m.pull (s.flags c o r) = (m.pull s).flags c o r := rfl

theorem Assign.exec (env : Env) (o : Op R V) (s : St R' V') :
    X86.exec env o (m.pull s) = (X86.exec env (m.op o) s).map m.pull := by
  have g (r : R) : (m.pull s).gpr r = s.gpr (m.r r) := rfl
  have gv (r : V) : (m.pull s).vec r = s.vec (m.v r) := rfl
  cases o with
  | store a r =>
    simp only [X86.exec, op, m.pull_at]; split <;> rfl
  | lea d a => simp only [X86.exec, op, m.pull_at, Option.map_some, m.pull_set]
  | xor32 d r => 
    simp only [X86.exec, op, Option.map_some, g]
    generalize (BitVec.setWidth 64 _ : W64) = v
    exact congrArg (fun t : St R V => some
      { t with cf := false, zf := decide (v = 0), sf := v.getLsbD 31, of := false })
      (m.pull_set s d v).symm
  | neg d | inc d | dec d =>
    simp only [X86.exec, op, Option.map_some, g, m.pull_flags, m.pull_set]; try all_goals rfl
  | vpxor d a b | vpaddd d a b =>
    simp only [X86.exec, op, need, gv]; split <;> simp [m.pull_setv]
  | mul x =>
    simp only [X86.exec, op, m.pull_src, Option.map_map, g, ← m.rax, ← m.rdx]
    congr 1; funext v; simp only [Function.comp, m.pull_flags, m.pull_set]
  | mulx h l x =>
    simp only [X86.exec, op, m.pull_src, g, ← m.rdx]
    split
    · rw [Option.map_map]; congr 1; funext v; simp only [Function.comp, m.pull_set]
    · rfl
  | adcx d x | adox d x =>
    simp only [X86.exec, op, m.pull_src, g]
    split
    · rw [Option.map_map]; congr 1; funext v
      simp only [Function.comp, ← m.pull_set]; rfl
    · rfl
  | _ =>
    simp only [X86.exec, op, m.pull_src, Option.map_map, g]
    refine congrArg (fun k => Option.map k _) (funext fun v => ?_)
    simp only [Function.comp, m.pull_flags, m.pull_set]
    try all_goals rfl

theorem Assign.pull_rsp (s : St R' V') (v : W64) :
    (m.pull s).set Regs.rsp v = m.pull (s.set Regs.rsp v) := by rw [← m.pull_set, m.rsp]

theorem Assign.push (env : Env) (n : Nat) (s : St R' V') :
    (arch R V env).push n (m.pull s) = ((arch R' V' env).push n s).map m.pull := by
  have h : (m.pull s).gpr Regs.rsp = s.gpr Regs.rsp := by rw [← m.rsp]; rfl
  simp only [arch, h]
  split
  · simp only [Option.map_some, m.pull_rsp]; rfl
  · rfl

theorem Assign.pop (env : Env) (s : St R' V') :
    (arch R V env).pop (m.pull s) = ((arch R' V' env).pop s).map fun x => (x.1, m.pull x.2) := by
  have h : (m.pull s).gpr Regs.rsp = s.gpr Regs.rsp := by rw [← m.rsp]; rfl
  simp only [arch, h]
  split
  · simp only [Option.map_some, m.pull_rsp]; rfl
  · rfl

def Assign.emb (env : Env) : Emb (arch R V env) (arch R' V' env) where
  op := m.op
  cond := id
  ind | .reg r => .reg (m.r r) | .mem a => .mem (m.addr a)
  pull := m.pull
  exec := m.exec env
  holds c s := by cases c <;> rfl
  target e s := by
    cases e with
    | reg r => rfl
    | mem a =>
      have h : (m.addr a).at s = a.at (m.pull s) := m.pull_at a s
      show (if all8 env.rd (a.at (m.pull s)) then _ else _) = if all8 env.rd ((m.addr a).at s) then _ else _
      rw [h]; rfl
  push := m.push env
  pop := m.pop env

end X86
end Asm
