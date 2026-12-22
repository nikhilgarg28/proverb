/-!
# Labels, jumps and the machine

An `asm` body is a list of lines. `link` drops the labels and turns each jump
into a jump to an instruction index, which is all an assembler does. `sound`
says that a body whose labels carry facts, checked line by line, runs on the
linked code without a fault and ends with its promise.
-/
namespace Asm

abbrev Label := String

/-- What the checker needs to know about a processor. `exec` returns `none`
when the instruction faults. `target` is the destination of an indirect jump.
`push` and `pop` are what a call and a return do with the return address: x86-64
keeps it on the stack, ARM and RISC-V in a register. -/
structure Arch where
  S : Type
  Op : Type
  Cond : Type
  Ind : Type
  exec : Op → S → Option S
  holds : Cond → S → Bool
  target : Ind → S → Nat
  push : Nat → S → Option S
  pop : S → Option (Nat × S)

variable {A : Arch}

inductive Line (A : Arch) where
  | op (o : A.Op)
  | label (l : Label)
  | jcc (c : A.Cond) (l : Label)
  | jmp (l : Label)
  | jind (e : A.Ind)
  /-- A call. `k` names the line it returns to, which is the next one. -/
  | call (l k : Label)
  | ret
  | exit

abbrev Prog (A : Arch) := List (Line A)

/-- A machine instruction: the same line with the label resolved. -/
inductive MI (A : Arch) where
  | op (o : A.Op)
  | jcc (c : A.Cond) (t : Nat)
  | jmp (t : Nat)
  | jind (e : A.Ind)
  | call (t : Nat)
  | ret
  | exit

def Line.isLabel : Line A → Bool
  | .label _ => true
  | _ => false

/-- How many machine instructions a list of lines becomes. -/
def size : Prog A → Nat
  | [] => 0
  | .label _ :: r => size r
  | _ :: r => size r + 1

/-- The index of the first instruction after a label. -/
def addr : Prog A → Label → Option Nat
  | [], _ => none
  | .label k :: r, l => if k = l then some 0 else addr r l
  | .op _ :: r, l | .jcc _ _ :: r, l | .jmp _ :: r, l | .jind _ :: r, l
  | .call _ _ :: r, l | .ret :: r, l | .exit :: r, l => (addr r l).map (· + 1)

def enc (at_ : Label → Nat) : Line A → Option (MI A)
  | .op o => some (.op o)
  | .label _ => none
  | .jcc c l => some (.jcc c (at_ l))
  | .jmp l => some (.jmp (at_ l))
  | .jind e => some (.jind e)
  | .call l _ => some (.call (at_ l))
  | .ret => some .ret
  | .exit => some .exit

def at_ (p : Prog A) (l : Label) : Nat := (addr p l).getD 0

/-- The machine code: one instruction for each line that is not a label. -/
def link (p : Prog A) : List (MI A) := p.filterMap (enc (at_ p))

inductive Cfg (A : Arch) where
  | run (pc : Nat) (s : A.S)
  | done (s : A.S)
  | fault

def step (code : List (MI A)) : Cfg A → Cfg A
  | .done s => .done s
  | .fault => .fault
  | .run pc s =>
    match code[pc]? with
    | none => if pc = code.length then .done s else .fault
    | some (.op o) => match A.exec o s with
      | some s' => .run (pc + 1) s'
      | none => .fault
    | some (.jcc c t) => if A.holds c s then .run t s else .run (pc + 1) s
    | some (.jmp t) => .run t s
    | some (.jind e) => .run (A.target e s) s
    | some (.call t) => match A.push (pc + 1) s with
      | some s' => .run t s'
      | none => .fault
    | some .ret => match A.pop s with
      | some (t, s') => .run t s'
      | none => .fault
    | some .exit => .done s

def steps (code : List (MI A)) : Nat → Cfg A → Cfg A
  | 0, c => c
  | n + 1, c => steps code n (step code c)

/-! ## The checker's view -/

/-- What must hold before `r` so that every step is allowed and `Q` holds at
the end. `Γ` gives the facts each label needs. A jump to an address that is
only known at run time must land on a label. -/
def wp (at_ : Label → Nat) (dom : Label → Prop) (Γ : Label → A.S → Prop) (Q : A.S → Prop) :
    Prog A → A.S → Prop
  | [], s => Q s
  | .op o :: r, s => ∃ s', A.exec o s = some s' ∧ wp at_ dom Γ Q r s'
  | .label l :: _, s => Γ l s
  | .jcc c l :: r, s =>
      (A.holds c s = true → dom l ∧ Γ l s) ∧ (A.holds c s = false → wp at_ dom Γ Q r s)
  | .jmp l :: _, s => dom l ∧ Γ l s
  | .jind e :: _, s => ∃ l, dom l ∧ A.target e s = at_ l ∧ Γ l s
  | .call l k :: _, s => ∃ s', A.push (at_ k) s = some s' ∧ dom l ∧ Γ l s'
  | .ret :: _, s => ∃ l s', A.pop s = some (at_ l, s') ∧ dom l ∧ Γ l s'
  | .exit :: _, s => Q s

def defined (p : Prog A) (l : Label) : Prop := (addr p l).isSome

/-- Each label's facts are enough for the code that follows it. -/
def labelsOk (at_ : Label → Nat) (dom : Label → Prop) (Γ : Label → A.S → Prop) (Q : A.S → Prop) :
    Prog A → Prop
  | [] => True
  | .label l :: r => (∀ s, Γ l s → wp at_ dom Γ Q r s) ∧ labelsOk at_ dom Γ Q r
  | _ :: r => labelsOk at_ dom Γ Q r

/-- Every call names the line right after it as its return point. -/
def callsOk (p : Prog A) : Prop :=
  ∀ a b l k, p = a ++ .call l k :: b → at_ p k = size a + 1

structure Checked (p : Prog A) (Γ : Label → A.S → Prop) (P Q : A.S → Prop) : Prop where
  entry : ∀ s, P s → wp (at_ p) (defined p) Γ Q p s
  labels : labelsOk (at_ p) (defined p) Γ Q p
  calls : callsOk p

/-! ## Soundness -/

theorem size_append (a b : Prog A) : size (a ++ b) = size a + size b := by
  induction a with
  | nil => simp [size]
  | cons x xs ih => cases x <;> simp [size, ih] <;> omega

theorem length_filterMap_enc (f : Label → Nat) (p : Prog A) :
    (p.filterMap (enc f)).length = size p := by
  induction p with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [List.filterMap_cons, enc, size, ih]

theorem link_length (p : Prog A) : (link p).length = size p := length_filterMap_enc _ p

theorem addr_split {p : Prog A} {l : Label} {n : Nat} (h : addr p l = some n) :
    ∃ a b, p = a ++ .label l :: b ∧ size a = n := by
  induction p generalizing n with
  | nil => simp [addr] at h
  | cons x xs ih =>
    cases x with
    | label k =>
      by_cases hk : k = l
      · subst hk; simp [addr] at h; subst h; exact ⟨[], xs, rfl, rfl⟩
      · simp [addr, hk] at h
        obtain ⟨a, b, e, hs⟩ := ih h
        exact ⟨.label k :: a, b, by simp [e], by simp [size, hs]⟩
    | op _ | jcc _ _ | jmp _ | jind _ | call _ _ | ret | exit =>
      simp [addr] at h
      obtain ⟨m, hm, rfl⟩ := h
      obtain ⟨a, b, e, hs⟩ := ih hm
      exact ⟨_ :: a, b, by rw [e]; rfl, by simp [size, hs]⟩

theorem labelsOk_suffix {f dom Γ} {Q : A.S → Prop} {a b : Prog A}
    (h : labelsOk f dom Γ Q (a ++ b)) : labelsOk f dom Γ Q b := by
  induction a with
  | nil => exact h
  | cons x xs ih => cases x <;> simp [labelsOk] at h <;> first | exact ih h | exact ih h.2

theorem link_at {p a b : Prog A} {x : Line A} {m : MI A} (hp : p = a ++ x :: b)
    (hx : enc (at_ p) x = some m) : (link p)[size a]? = some m := by
  have : link p = a.filterMap (enc (at_ p)) ++ m :: b.filterMap (enc (at_ p)) := by
    unfold link
    generalize enc (at_ p) = f at hx
    subst hp
    simp [List.filterMap_append, hx]
  rw [this, List.getElem?_append_right (by simp [length_filterMap_enc])]
  simp [length_filterMap_enc]

section
variable {p : Prog A} {Γ : Label → A.S → Prop} {P Q : A.S → Prop}

/-- The machine is at some point of the source whose requirement holds. -/
def Inv (p : Prog A) (Γ : Label → A.S → Prop) (Q : A.S → Prop) : Cfg A → Prop
  | .fault => False
  | .done s => Q s
  | .run pc s => ∃ a b, p = a ++ b ∧ size a = pc ∧ wp (at_ p) (defined p) Γ Q b s

theorem inv_label (hl : labelsOk (at_ p) (defined p) Γ Q p) {l s} (hd : defined p l) (h : Γ l s) :
    Inv p Γ Q (.run (at_ p l) s) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨a, b, e, hs⟩ := addr_split hn
  have h2 : labelsOk (at_ p) (defined p) Γ Q (.label l :: b) := labelsOk_suffix (a := a) (e ▸ hl)
  refine ⟨a ++ [.label l], b, by simp [e], ?_, h2.1 s h⟩
  simp [size_append, size, hs, at_, hn]

/-- Labels take no space, so the machine is always about to run an instruction. -/
theorem skip_labels (hl : labelsOk (at_ p) (defined p) Γ Q p) (b : Prog A) :
    ∀ a s, p = a ++ b → wp (at_ p) (defined p) Γ Q b s →
      ∃ a' b', p = a' ++ b' ∧ size a' = size a ∧ wp (at_ p) (defined p) Γ Q b' s ∧
        ∀ l r, b' ≠ .label l :: r := by
  induction b with
  | nil => intro a s e h; exact ⟨a, [], e, rfl, h, by simp⟩
  | cons x xs ih =>
    intro a s e h
    cases x with
    | label l =>
      have h2 : labelsOk (at_ p) (defined p) Γ Q (.label l :: xs) := labelsOk_suffix (a := a) (e ▸ hl)
      obtain ⟨a', b', e', hs, hw, hn⟩ := ih (a ++ [.label l]) s (by simp [e]) (h2.1 s h)
      exact ⟨a', b', e', by simpa [size_append, size] using hs, hw, hn⟩
    | op _ | jcc _ _ | jmp _ | jind _ | call _ _ | ret | exit => exact ⟨a, _, e, rfl, h, by simp⟩

theorem inv_step (hl : labelsOk (at_ p) (defined p) Γ Q p) (hk : callsOk p) (c : Cfg A) (h : Inv p Γ Q c) :
    Inv p Γ Q (step (link p) c) := by
  cases c with
  | fault => exact h
  | done s => exact h
  | run pc s =>
    obtain ⟨a0, b0, e0, hs0, hw0⟩ := h
    obtain ⟨a, b, e, hs, hw, hn⟩ := skip_labels hl b0 a0 s e0 hw0
    have hpc : size a = pc := hs.trans hs0
    subst hpc
    cases b with
    | nil =>
      have : size a = (link p).length := by rw [link_length, e, size_append]; simp [size]
      simp [step, this, Inv]; exact hw
    | cons x xs =>
      cases x with
      | label l => exact absurd rfl (hn l xs)
      | op o =>
        have hc := link_at (m := .op o) e rfl
        obtain ⟨s', hx, hw'⟩ := hw
        simp only [step, hc, hx]
        exact ⟨a ++ [.op o], xs, by simp [e], by simp [size_append, size], hw'⟩
      | jcc c l =>
        have hc := link_at (m := .jcc c (at_ p l)) e rfl
        simp only [step, hc]
        cases hh : A.holds c s with
        | true => simpa using inv_label hl (hw.1 hh).1 (hw.1 hh).2
        | false =>
          exact ⟨a ++ [.jcc c l], xs, by simp [e], by simp [size_append, size], hw.2 hh⟩
      | jmp l =>
        have hc := link_at (m := .jmp (at_ p l)) e rfl
        simp only [step, hc]; exact inv_label hl hw.1 hw.2
      | jind i =>
        have hc := link_at (m := .jind i) e rfl
        obtain ⟨l, hd, ht, hg⟩ := hw
        simp only [step, hc, ht]; exact inv_label hl hd hg
      | call l k =>
        have hc := link_at (m := .call (at_ p l)) e rfl
        obtain ⟨s', hx, hd, hg⟩ := hw
        rw [hk a xs l k e] at hx
        simp only [step, hc, hx]; exact inv_label hl hd hg
      | ret =>
        have hc := link_at (m := .ret) e rfl
        obtain ⟨l, s', hx, hd, hg⟩ := hw
        simp only [step, hc, hx]; exact inv_label hl hd hg
      | exit =>
        have hc := link_at (m := .exit) e rfl
        simp only [step, hc]; exact hw

/-- What a run from `c` may show. -/
def Good (Q : A.S → Prop) : Cfg A → Prop
  | .fault => False
  | .done s => Q s
  | .run _ _ => True

theorem good_of_inv (hl : labelsOk (at_ p) (defined p) Γ Q p) (hk : callsOk p) (n : Nat) (c : Cfg A)
    (h : Inv p Γ Q c) : Good Q (steps (link p) n c) := by
  have all : ∀ n c, Inv p Γ Q c → Inv p Γ Q (steps (link p) n c) := by
    intro n; induction n with
    | zero => intro c h; exact h
    | succ n ih => intro c hc; exact ih _ (inv_step hl hk c hc)
  have := all n c h
  cases hr : steps (link p) n c with
  | fault => rw [hr] at this; exact this
  | done s' => rw [hr] at this; exact this
  | run _ _ => trivial

/-- A checked body never faults, and if it finishes, its promise holds. -/
theorem sound (h : Checked p Γ P Q) {s : A.S} (hs : P s) (n : Nat) :
    Good Q (steps (link p) n (.run 0 s)) :=
  good_of_inv h.labels h.calls n _ ⟨[], p, rfl, rfl, h.entry s hs⟩
end

/-! ## Exactness -/

/-- The instructions written, in order, without the labels. -/
def written (p : Prog A) : List (Line A) := p.filter (!·.isLabel)

/-- What the author wrote for a machine instruction, forgetting where jumps go. -/
inductive Same (f : Label → Nat) : Line A → MI A → Prop
  | op (o) : Same f (.op o) (.op o)
  | jcc (c l) : Same f (.jcc c l) (.jcc c (f l))
  | jmp (l) : Same f (.jmp l) (.jmp (f l))
  | jind (e) : Same f (.jind e) (.jind e)
  | call (l k) : Same f (.call l k) (.call (f l))
  | ret : Same f .ret .ret
  | exit : Same f .exit .exit

/-- Two lists of the same length whose elements match in order. -/
inductive Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pairs R [] []
  | cons {a b as bs} : R a b → Pairs R as bs → Pairs R (a :: as) (b :: bs)

/-- The machine code is the written instructions, one for one and in order. -/
theorem exact (p : Prog A) : Pairs (Same (at_ p)) (written p) (link p) := by
  unfold written link
  generalize at_ p = f
  induction p with
  | nil => exact .nil
  | cons x xs ih =>
    cases x <;> simp [Line.isLabel, enc, List.filterMap_cons] <;> first | exact ih | exact .cons (by constructor) ih

end Asm
