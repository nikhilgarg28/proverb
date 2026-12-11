/-
Split stacks for fibers: the record layout checker and its soundness
(design/async.md, "Dense tasks: split stacks"; decisions C11 to C15).

One function is modelled at a time. Every call is an adversary: it may
overwrite every register, every record byte at or past the call's extent,
and every slot whose address has been lent, and then it returns some value.
A suspension inside the call is the worst case of such a call, so recursion
and whole programs need no separate treatment.

Two semantics are given for the same instructions.

* The reference semantics (`RStep`). Every slot has storage of its own,
  registers survive a call, and a call changes only the slots that have
  been lent.
* The layout semantics (`LStep`). Slots are ranges of cells in one record,
  and may share cells. A call destroys what a park may destroy.

The checker (`Ok`) is a translation validator. The compiler supplies the
layout and a certificate: the registers and slots live before each
instruction, and the slots that may have been lent by then. The checker
tests local conditions at each instruction and computes no fixed point.
The layout algorithm is not modelled; it may change freely.

`sound` is the claim: for a checked function, every trace of the layout
semantics is a trace of the reference semantics.

## What is assumed

These are stated here because the theorem is about this file's two
semantics, and says nothing about machine code unless they hold.

* **A1, registers and native stack (B1, B3).** The machine code computes
  what the instructions say. Between an instruction before a call and one
  after it, it carries no value in a register or a native-stack slot. In
  the model a call replaces every register by junk, and the checker
  requires that no register but the call's result is live after it. The
  backend's own temporaries are not in the model: that it adds none across
  a call is the calling convention, and it is trusted.
* **A2, the record is found again (B2).** After a call the function reaches
  its record at the same address. The model addresses cells by their
  distance from the start of the record and keeps no `rec_sp`: that the
  callee and the runtime restore it is trusted.
* **A3, what a call may destroy.** A callee, and any park inside it, writes
  only registers, native-stack bytes other than the links, record cells at
  or past the call's extent, and slots lent by this function. It does not
  write this function's other cells below the extent. For a callee compiled
  from Proverb this is the same theorem one frame down; for the runtime it
  is trusted.
* **A4, lending ends with the scope.** After `scope s`, nothing writes `s`
  through an address taken before it. This is the source language's rule
  that a reference does not outlive what it refers to.
* **A5, addresses are not values.** `lend` records that a slot's address
  has left the function; the address itself is not a register value. A
  program that computes with addresses is outside the model.

## What the model does not show

A lent slot must lie below the call's extent (L3). The checker requires it,
but the theorem does not need it: the model's callee rewrites lent slots
arbitrarily in both semantics, so it cannot tell a callee that wrote a lent
slot on purpose from one whose own record overlapped it.
-/
namespace Proverb.SplitStack

abbrev Val := Nat
abbrev Reg := Nat
abbrev Slot := Nat

/-- The instructions of one function. A label is an index into its code. -/
inductive Instr where
  | const (r : Reg) (v : Val)
  | add (r a b : Reg)
  /-- `r := s[i]` -/
  | load (r : Reg) (s : Slot) (i : Nat)
  /-- `s[i] := a` -/
  | store (s : Slot) (i : Nat) (a : Reg)
  /-- `s` starts a new scope: its contents are undefined and it is not lent. -/
  | scope (s : Slot)
  /-- The address of `s` leaves the function. -/
  | lend (s : Slot)
  /-- `r := f(args)`. The callee may push records and may suspend. -/
  | call (r : Reg) (f : Nat) (args : List Reg)
  | jmp (l : Nat)
  /-- To `l₁` when `a` is not zero, otherwise to `l₂`. -/
  | br (a : Reg) (l₁ l₂ : Nat)
  | ret (a : Reg)
  deriving Repr, DecidableEq

structure Fn where
  code : List Instr
  /-- The number of cells of each slot. -/
  size : Slot → Nat
  params : List Reg

/-- Where each slot lies in the record, and the extent at each call.

Cells are numbered by their distance from the start of the record, the end
nearest the caller. The callee's records occupy cells at or past the
extent. On a record stack that grows down, cell `c` is the address
`base - 1 - c`, and `rec_sp` at a call is `base - extent`. -/
structure Layout where
  off : Slot → Nat
  /-- The extent at the call at this index. -/
  extent : Nat → Nat

/-- What the compiler claims, for the state before each instruction. -/
structure Cert where
  liveR : Nat → List Reg
  liveS : Nat → List Slot
  /-- The slots that may have been lent in their current scope. -/
  lent : Nat → List Slot

def set (f : Nat → Val) (k : Nat) (v : Val) : Nat → Val :=
  fun x => if x = k then v else f x

/-- What can be seen of a step from outside the function. -/
inductive Label where
  | silent
  /-- A call: the callee, its arguments, the lent slots as the callee finds
  them, and its result. -/
  | call (f : Nat) (args : List Val) (seen : Slot → Nat → Val) (result : Val)
  | ret (v : Val)

/-! ## The reference semantics -/

structure RState where
  pc : Nat
  regs : Reg → Val
  slots : Slot → Nat → Val
  lent : List Slot

/-- The lent slots, as a callee finds them. -/
def RState.seen (fn : Fn) (σ : RState) : Slot → Nat → Val :=
  fun s i => if s ∈ σ.lent ∧ i < fn.size s then σ.slots s i else 0

inductive RStep (fn : Fn) : RState → Label → RState → Prop where
  | const {σ r v} : fn.code[σ.pc]? = some (.const r v) →
      RStep fn σ .silent { σ with pc := σ.pc + 1, regs := set σ.regs r v }
  | add {σ r a b} : fn.code[σ.pc]? = some (.add r a b) →
      RStep fn σ .silent
        { σ with pc := σ.pc + 1, regs := set σ.regs r (σ.regs a + σ.regs b) }
  | load {σ r s i} : fn.code[σ.pc]? = some (.load r s i) →
      RStep fn σ .silent
        { σ with pc := σ.pc + 1, regs := set σ.regs r (σ.slots s i) }
  | store {σ s i a} : fn.code[σ.pc]? = some (.store s i a) →
      RStep fn σ .silent
        { σ with pc := σ.pc + 1,
                 slots := fun t => if t = s then set (σ.slots s) i (σ.regs a) else σ.slots t }
  /-- The new scope's contents `w` are arbitrary. -/
  | scope {σ s} (w : Nat → Val) : fn.code[σ.pc]? = some (.scope s) →
      RStep fn σ .silent
        { σ with pc := σ.pc + 1,
                 slots := fun t => if t = s then w else σ.slots t,
                 lent := σ.lent.filter (· ≠ s) }
  | lend {σ s} : fn.code[σ.pc]? = some (.lend s) →
      RStep fn σ .silent { σ with pc := σ.pc + 1, lent := s :: σ.lent }
  /-- The callee returns any `v` and leaves any `w` in the lent slots. It
  changes nothing else. -/
  | call {σ r f args} (v : Val) (w : Slot → Nat → Val) :
      fn.code[σ.pc]? = some (.call r f args) →
      RStep fn σ (.call f (args.map σ.regs) (σ.seen fn) v)
        { σ with pc := σ.pc + 1, regs := set σ.regs r v,
                 slots := fun s i =>
                   if s ∈ σ.lent ∧ i < fn.size s then w s i else σ.slots s i }
  | jmp {σ l} : fn.code[σ.pc]? = some (.jmp l) →
      RStep fn σ .silent { σ with pc := l }
  | br {σ a l₁ l₂} : fn.code[σ.pc]? = some (.br a l₁ l₂) →
      RStep fn σ .silent { σ with pc := if σ.regs a ≠ 0 then l₁ else l₂ }
  | ret {σ a} : fn.code[σ.pc]? = some (.ret a) →
      RStep fn σ (.ret (σ.regs a)) { σ with pc := fn.code.length }

/-! ## The layout semantics -/

structure LState where
  pc : Nat
  regs : Reg → Val
  /-- The cells of the record stack, from the start of this function's
  record on. -/
  mem : Nat → Val
  /-- Which slots are lent. Not machine state: it says which cells a callee
  may write through an address it was given. -/
  lent : List Slot

/-- Cell `c` belongs to a lent slot. -/
def covered (fn : Fn) (L : Layout) (lent : List Slot) (c : Nat) : Prop :=
  ∃ s ∈ lent, L.off s ≤ c ∧ c < L.off s + fn.size s

instance (fn : Fn) (L : Layout) (lent : List Slot) (c : Nat) :
    Decidable (covered fn L lent c) := by
  unfold covered; infer_instance

def LState.seen (fn : Fn) (L : Layout) (σ : LState) : Slot → Nat → Val :=
  fun s i => if s ∈ σ.lent ∧ i < fn.size s then σ.mem (L.off s + i) else 0

inductive LStep (fn : Fn) (L : Layout) : LState → Label → LState → Prop where
  | const {σ r v} : fn.code[σ.pc]? = some (.const r v) →
      LStep fn L σ .silent { σ with pc := σ.pc + 1, regs := set σ.regs r v }
  | add {σ r a b} : fn.code[σ.pc]? = some (.add r a b) →
      LStep fn L σ .silent
        { σ with pc := σ.pc + 1, regs := set σ.regs r (σ.regs a + σ.regs b) }
  | load {σ r s i} : fn.code[σ.pc]? = some (.load r s i) →
      LStep fn L σ .silent
        { σ with pc := σ.pc + 1, regs := set σ.regs r (σ.mem (L.off s + i)) }
  | store {σ s i a} : fn.code[σ.pc]? = some (.store s i a) →
      LStep fn L σ .silent
        { σ with pc := σ.pc + 1, mem := set σ.mem (L.off s + i) (σ.regs a) }
  /-- A new scope writes nothing. -/
  | scope {σ s} : fn.code[σ.pc]? = some (.scope s) →
      LStep fn L σ .silent
        { σ with pc := σ.pc + 1, lent := σ.lent.filter (· ≠ s) }
  | lend {σ s} : fn.code[σ.pc]? = some (.lend s) →
      LStep fn L σ .silent { σ with pc := σ.pc + 1, lent := s :: σ.lent }
  /-- The call returns any `v`. It leaves junk in every register, and any
  `g` in every cell at or past the extent and in every cell of a lent
  slot. -/
  | call {σ r f args} (v : Val) (junk : Reg → Val) (g : Nat → Val) :
      fn.code[σ.pc]? = some (.call r f args) →
      LStep fn L σ (.call f (args.map σ.regs) (σ.seen fn L) v)
        { σ with pc := σ.pc + 1, regs := set junk r v,
                 mem := fun c =>
                   if L.extent σ.pc ≤ c ∨ covered fn L σ.lent c then g c
                   else σ.mem c }
  | jmp {σ l} : fn.code[σ.pc]? = some (.jmp l) →
      LStep fn L σ .silent { σ with pc := l }
  | br {σ a l₁ l₂} : fn.code[σ.pc]? = some (.br a l₁ l₂) →
      LStep fn L σ .silent { σ with pc := if σ.regs a ≠ 0 then l₁ else l₂ }
  | ret {σ a} : fn.code[σ.pc]? = some (.ret a) →
      LStep fn L σ (.ret (σ.regs a)) { σ with pc := fn.code.length }

/-! ## The checker -/

/-- Slots `s` and `t` share no cell. -/
def Disj (fn : Fn) (L : Layout) (s t : Slot) : Prop :=
  L.off s + fn.size s ≤ L.off t ∨ L.off t + fn.size t ≤ L.off s

instance (fn : Fn) (L : Layout) (s t : Slot) : Decidable (Disj fn L s t) := by
  unfold Disj; infer_instance

/-- Every member of `a` is in `b`. -/
def Sub (a b : List Nat) : Prop := ∀ x ∈ a, x ∈ b

/-- Every member of `a` other than `x` is in `b`. -/
def SubExcept (a : List Nat) (x : Nat) (b : List Nat) : Prop :=
  ∀ y ∈ a, y ≠ x → y ∈ b

instance (a b : List Nat) : Decidable (Sub a b) := by unfold Sub; infer_instance
instance (a : List Nat) (x : Nat) (b : List Nat) : Decidable (SubExcept a x b) := by
  unfold SubExcept; infer_instance

/-- What is live at `l` is live at `pc`, and what may be lent at `pc` may
be lent at `l`. -/
def Flow (C : Cert) (pc l : Nat) : Prop :=
  Sub (C.liveR l) (C.liveR pc) ∧ Sub (C.liveS l) (C.liveS pc) ∧
  Sub (C.lent pc) (C.lent l)

instance (C : Cert) (pc l : Nat) : Decidable (Flow C pc l) := by
  unfold Flow; infer_instance

/-- The condition on the instruction `i` at index `pc`. -/
def OkAt (fn : Fn) (L : Layout) (C : Cert) (pc : Nat) : Instr → Prop
  | .const r _ =>
      SubExcept (C.liveR (pc + 1)) r (C.liveR pc) ∧
      Sub (C.liveS (pc + 1)) (C.liveS pc) ∧ Sub (C.lent pc) (C.lent (pc + 1))
  | .add r a b =>
      a ∈ C.liveR pc ∧ b ∈ C.liveR pc ∧
      SubExcept (C.liveR (pc + 1)) r (C.liveR pc) ∧
      Sub (C.liveS (pc + 1)) (C.liveS pc) ∧ Sub (C.lent pc) (C.lent (pc + 1))
  | .load r s i =>
      i < fn.size s ∧ s ∈ C.liveS pc ∧
      SubExcept (C.liveR (pc + 1)) r (C.liveR pc) ∧
      Sub (C.liveS (pc + 1)) (C.liveS pc) ∧ Sub (C.lent pc) (C.lent (pc + 1))
  | .store s i a =>
      i < fn.size s ∧ a ∈ C.liveR pc ∧
      Sub (C.liveR (pc + 1)) (C.liveR pc) ∧
      -- Every other slot live after the store was live before it, and
      -- shares no cell with the slot written.
      (∀ t ∈ C.liveS (pc + 1), t ≠ s → t ∈ C.liveS pc ∧ Disj fn L s t) ∧
      -- A store defines the whole slot only when the slot is one cell.
      (s ∈ C.liveS (pc + 1) → s ∈ C.liveS pc ∨ fn.size s = 1) ∧
      Sub (C.lent pc) (C.lent (pc + 1))
  | .scope s =>
      Sub (C.liveR (pc + 1)) (C.liveR pc) ∧
      SubExcept (C.liveS (pc + 1)) s (C.liveS pc) ∧
      SubExcept (C.lent pc) s (C.lent (pc + 1))
  | .lend s =>
      Sub (C.liveR (pc + 1)) (C.liveR pc) ∧
      Sub (C.liveS (pc + 1)) (C.liveS pc) ∧
      Sub (C.lent pc) (C.lent (pc + 1)) ∧ s ∈ C.lent (pc + 1)
  | .call r _ args =>
      (∀ a ∈ args, a ∈ C.liveR pc) ∧
      -- B1: no register but the result is live after the call.
      (∀ x ∈ C.liveR (pc + 1), x = r) ∧
      Sub (C.liveS (pc + 1)) (C.liveS pc) ∧
      -- L1: a slot that may be lent is live across the call.
      Sub (C.lent pc) (C.liveS pc) ∧
      Sub (C.lent pc) (C.lent (pc + 1)) ∧
      -- L3: every slot live across the call lies below its extent.
      (∀ t ∈ C.liveS (pc + 1), L.off t + fn.size t ≤ L.extent pc) ∧
      (∀ t ∈ C.lent pc, L.off t + fn.size t ≤ L.extent pc) ∧
      -- L2: a slot the callee may write shares no cell with another slot
      -- live across the call.
      (∀ s ∈ C.lent pc, ∀ t ∈ C.liveS (pc + 1), s ≠ t → Disj fn L s t)
  | .jmp l => Flow C pc l
  | .br a l₁ l₂ => a ∈ C.liveR pc ∧ Flow C pc l₁ ∧ Flow C pc l₂
  | .ret a => a ∈ C.liveR pc

instance (fn : Fn) (L : Layout) (C : Cert) (pc : Nat) (i : Instr) :
    Decidable (OkAt fn L C pc i) := by
  cases i <;> unfold OkAt <;> infer_instance

/-- The condition at index `pc`, whatever instruction is there. -/
def OkPc (fn : Fn) (L : Layout) (C : Cert) (pc : Nat) : Prop :=
  match fn.code[pc]? with
  | none => True
  | some i => OkAt fn L C pc i

instance (fn : Fn) (L : Layout) (C : Cert) (pc : Nat) :
    Decidable (OkPc fn L C pc) := by
  unfold OkPc; split <;> infer_instance

/-- The layout `L` and the certificate `C` are acceptable for `fn`.

On entry no slot is live, so a slot is written or given a scope before it
is read, and only the parameters are live registers. -/
def Ok (fn : Fn) (L : Layout) (C : Cert) : Prop :=
  C.liveS 0 = [] ∧ Sub (C.liveR 0) fn.params ∧
  ∀ pc ∈ List.range fn.code.length, OkPc fn L C pc

instance (fn : Fn) (L : Layout) (C : Cert) : Decidable (Ok fn L C) := by
  unfold Ok; infer_instance

/-- The checker. -/
def check (fn : Fn) (L : Layout) (C : Cert) : Bool := decide (Ok fn L C)

/-! ## Soundness -/

/-- The two states agree on what the certificate says is live. -/
structure Rel (fn : Fn) (L : Layout) (C : Cert) (ρ : RState) (σ : LState) : Prop where
  pc : ρ.pc = σ.pc
  regs : ∀ r ∈ C.liveR σ.pc, ρ.regs r = σ.regs r
  slots : ∀ s ∈ C.liveS σ.pc, ∀ i, i < fn.size s → ρ.slots s i = σ.mem (L.off s + i)
  lent : ρ.lent = σ.lent
  lentOk : ∀ s ∈ σ.lent, s ∈ C.lent σ.pc

theorem Ok.at {fn : Fn} {L : Layout} {C : Cert} (h : Ok fn L C) {pc : Nat} {i : Instr}
    (hi : fn.code[pc]? = some i) : OkAt fn L C pc i := by
  have hlt : pc < fn.code.length := by
    rcases List.getElem?_eq_some_iff.mp hi with ⟨h, _⟩; exact h
  have := h.2.2 pc (List.mem_range.mpr hlt)
  unfold OkPc at this
  rw [hi] at this
  exact this

/-- One step of the layout semantics is matched by one step of the
reference semantics with the same label. -/
theorem step_sim {fn : Fn} {L : Layout} {C : Cert} (ok : Ok fn L C)
    {ρ : RState} {σ σ' : LState} {lab : Label}
    (rel : Rel fn L C ρ σ) (st : LStep fn L σ lab σ') :
    ∃ ρ', RStep fn ρ lab ρ' ∧
      (Rel fn L C ρ' σ' ∨ (ρ'.pc = fn.code.length ∧ σ'.pc = fn.code.length)) := by
  obtain ⟨hpc, hregs, hslots, hlent, hlentOk⟩ := rel
  cases st with
  | @const r v hi =>
    obtain ⟨hR, hS, hT⟩ := ok.at hi
    refine ⟨_, RStep.const (hpc ▸ hi), Or.inl ⟨by simp [hpc], ?_, ?_, hlent, ?_⟩⟩
    · intro x hx
      by_cases hxr : x = r
      · simp [set, hxr]
      · simp [set, hxr]; exact hregs x (hR x hx hxr)
    · intro s hs i hi'; exact hslots s (hS s hs) i hi'
    · intro s hs; exact hT s (hlentOk s hs)
  | @add r a b hi =>
    obtain ⟨ha, hb, hR, hS, hT⟩ := ok.at hi
    refine ⟨_, RStep.add (hpc ▸ hi), Or.inl ⟨by simp [hpc], ?_, ?_, hlent, ?_⟩⟩
    · intro x hx
      by_cases hxr : x = r
      · simp [set, hxr, hregs a ha, hregs b hb]
      · simp [set, hxr]; exact hregs x (hR x hx hxr)
    · intro s hs i hi'; exact hslots s (hS s hs) i hi'
    · intro s hs; exact hT s (hlentOk s hs)
  | @load r s i hi =>
    obtain ⟨hb, hs, hR, hS, hT⟩ := ok.at hi
    refine ⟨_, RStep.load (hpc ▸ hi), Or.inl ⟨by simp [hpc], ?_, ?_, hlent, ?_⟩⟩
    · intro x hx
      by_cases hxr : x = r
      · simp [set, hxr, hslots s hs i hb]
      · simp [set, hxr]; exact hregs x (hR x hx hxr)
    · intro t ht j hj; exact hslots t (hS t ht) j hj
    · intro t ht; exact hT t (hlentOk t ht)
  | @store s i a hi =>
    obtain ⟨hb, ha, hR, hO, hW, hT⟩ := ok.at hi
    refine ⟨_, RStep.store (hpc ▸ hi), Or.inl ⟨by simp [hpc], ?_, ?_, hlent, ?_⟩⟩
    · intro x hx; exact hregs x (hR x hx)
    · intro t ht j hj
      by_cases hts : t = s
      · subst hts
        by_cases hji : j = i
        · simp [set, hji, hregs a ha]
        · have hne : L.off t + j ≠ L.off t + i := by omega
          have hgoal : ρ.slots t j = σ.mem (L.off t + j) := by
            rcases hW ht with hlive | hone
            · exact hslots t hlive j hj
            · omega
          simpa [set, hji, hne] using hgoal
      · obtain ⟨hlive, hd⟩ := hO t ht hts
        have hne : L.off t + j ≠ L.off s + i := by
          unfold Disj at hd; omega
        simp only [set, hts, hne, ite_false]
        exact hslots t hlive j hj
    · intro t ht; exact hT t (hlentOk t ht)
  | @scope s hi =>
    obtain ⟨hR, hS, hT⟩ := ok.at hi
    refine ⟨_, RStep.scope (fun i => σ.mem (L.off s + i)) (hpc ▸ hi),
      Or.inl ⟨by simp [hpc], ?_, ?_, by simp [hlent], ?_⟩⟩
    · intro x hx; exact hregs x (hR x hx)
    · intro t ht j hj
      by_cases hts : t = s
      · simp [hts]
      · simp only [hts, ite_false]; exact hslots t (hS t ht hts) j hj
    · intro t ht
      obtain ⟨hm, hne⟩ := List.mem_filter.mp ht
      exact hT t (hlentOk t hm) (by simpa using hne)
  | @lend s hi =>
    obtain ⟨hR, hS, hT, hs⟩ := ok.at hi
    refine ⟨_, RStep.lend (hpc ▸ hi), Or.inl ⟨by simp [hpc], ?_, ?_, by simp [hlent], ?_⟩⟩
    · intro x hx; exact hregs x (hR x hx)
    · intro t ht j hj; exact hslots t (hS t ht) j hj
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | hm
      · exact hs
      · exact hT t (hlentOk t hm)
  | @call r f args v junk g hi =>
    obtain ⟨hargs, hR, hS, hLS, hT, hE, _, hD⟩ := ok.at hi
    have hargsEq : args.map ρ.regs = args.map σ.regs :=
      List.map_congr_left (fun a ha => hregs a (hargs a ha))
    have hseen : ρ.seen fn = σ.seen fn L := by
      funext s i
      unfold RState.seen LState.seen
      rw [hlent]
      by_cases hc : s ∈ σ.lent ∧ i < fn.size s
      · simp only [hc, and_self, ite_true]
        exact hslots s (hLS s (hlentOk s hc.1)) i hc.2
      · simp only [hc, ite_false]
    have hstep := RStep.call (fn := fn) (σ := ρ) v (fun s i => g (L.off s + i)) (hpc ▸ hi)
    rw [hargsEq, hseen] at hstep
    refine ⟨_, hstep, Or.inl ⟨by simp [hpc], ?_, ?_, hlent, ?_⟩⟩
    · intro x hx
      have := hR x hx
      simp [set, this]
    · intro t ht j hj
      show (if t ∈ ρ.lent ∧ j < fn.size t then g (L.off t + j) else ρ.slots t j) =
        (if L.extent σ.pc ≤ L.off t + j ∨ covered fn L σ.lent (L.off t + j)
          then g (L.off t + j) else σ.mem (L.off t + j))
      rw [hlent]
      by_cases hl : t ∈ σ.lent
      · have hcov : covered fn L σ.lent (L.off t + j) := ⟨t, hl, by omega, by omega⟩
        simp [hl, hj, hcov]
      · have hext : ¬ L.extent σ.pc ≤ L.off t + j := by
          have := hE t ht; omega
        have hcov : ¬ covered fn L σ.lent (L.off t + j) := by
          rintro ⟨s, hs, h1, h2⟩
          have hne : s ≠ t := fun e => hl (e ▸ hs)
          have hd := hD s (hlentOk s hs) t ht hne
          unfold Disj at hd; omega
        simp only [hl, false_and, ite_false, hext, hcov, or_self]
        exact hslots t (hS t ht) j hj
    · intro t ht; exact hT t (hlentOk t ht)
  | @jmp l hi =>
    obtain ⟨hR, hS, hT⟩ := ok.at hi
    refine ⟨_, RStep.jmp (hpc ▸ hi), Or.inl ⟨rfl, ?_, ?_, hlent, ?_⟩⟩
    · intro x hx; exact hregs x (hR x hx)
    · intro t ht j hj; exact hslots t (hS t ht) j hj
    · intro t ht; exact hT t (hlentOk t ht)
  | @br a l₁ l₂ hi =>
    obtain ⟨ha, ⟨hR1, hS1, hT1⟩, ⟨hR2, hS2, hT2⟩⟩ := ok.at hi
    refine ⟨_, RStep.br (hpc ▸ hi), ?_⟩
    left
    rw [hregs a ha]
    by_cases hz : σ.regs a ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
      exact ⟨rfl, fun x hx => hregs x (hR1 x hx),
        fun t ht j hj => hslots t (hS1 t ht) j hj, hlent,
        fun t ht => hT1 t (hlentOk t ht)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
      exact ⟨rfl, fun x hx => hregs x (hR2 x hx),
        fun t ht j hj => hslots t (hS2 t ht) j hj, hlent,
        fun t ht => hT2 t (hlentOk t ht)⟩
  | @ret a hi =>
    have ha : a ∈ C.liveR σ.pc := ok.at hi
    have hstep := RStep.ret (fn := fn) (σ := ρ) (hpc ▸ hi)
    rw [hregs a ha] at hstep
    exact ⟨_, hstep, Or.inr ⟨rfl, rfl⟩⟩

/-- The states are related, or both have returned. -/
def Sim (fn : Fn) (L : Layout) (C : Cert) (ρ : RState) (σ : LState) : Prop :=
  Rel fn L C ρ σ ∨ (ρ.pc = fn.code.length ∧ σ.pc = fn.code.length)

/-- Runs: the labels of a sequence of steps, in order. -/
inductive RRun (fn : Fn) : RState → List Label → RState → Prop where
  | nil {ρ} : RRun fn ρ [] ρ
  | cons {ρ ρ' ρ'' lab labs} : RStep fn ρ lab ρ' → RRun fn ρ' labs ρ'' →
      RRun fn ρ (lab :: labs) ρ''

inductive LRun (fn : Fn) (L : Layout) : LState → List Label → LState → Prop where
  | nil {σ} : LRun fn L σ [] σ
  | cons {σ σ' σ'' lab labs} : LStep fn L σ lab σ' → LRun fn L σ' labs σ'' →
      LRun fn L σ (lab :: labs) σ''

theorem LStep.in_code {fn : Fn} {L : Layout} {σ σ' : LState} {lab : Label}
    (st : LStep fn L σ lab σ') : σ.pc < fn.code.length := by
  cases st <;> rename_i hi <;>
    exact (List.getElem?_eq_some_iff.mp hi).1

theorem run_sim {fn : Fn} {L : Layout} {C : Cert} (ok : Ok fn L C)
    {ρ : RState} {σ σ' : LState} {labs : List Label}
    (sim : Sim fn L C ρ σ) (run : LRun fn L σ labs σ') :
    ∃ ρ', RRun fn ρ labs ρ' ∧ Sim fn L C ρ' σ' := by
  induction run generalizing ρ with
  | nil => exact ⟨ρ, .nil, sim⟩
  | cons st _ ih =>
    rcases sim with rel | ⟨_, hσ⟩
    · obtain ⟨ρ₁, hst, hsim⟩ := step_sim ok rel st
      obtain ⟨ρ₂, hrun, hsim'⟩ := ih hsim
      exact ⟨ρ₂, .cons hst hrun, hsim'⟩
    · have := st.in_code; omega

/-- **Soundness of the checker.** Take a function whose layout and
certificate pass. Start the layout semantics with any registers, any record
contents and nothing lent. Start the reference semantics with registers
that agree on the parameters, and with any slot contents. Then every
sequence of labels of the layout semantics, whatever the calls destroy, is
a sequence of labels of the reference semantics: the same calls with the
same arguments, the same lent contents and the same results, and the same
return value. -/
theorem sound {fn : Fn} {L : Layout} {C : Cert} (ok : Ok fn L C)
    (ρ : RState) (σ σ' : LState) (labs : List Label)
    (hρ : ρ.pc = 0) (hσ : σ.pc = 0) (hρl : ρ.lent = []) (hσl : σ.lent = [])
    (hparams : ∀ r ∈ fn.params, ρ.regs r = σ.regs r)
    (run : LRun fn L σ labs σ') :
    ∃ ρ', RRun fn ρ labs ρ' := by
  have rel : Rel fn L C ρ σ := by
    refine ⟨by rw [hρ, hσ], ?_, ?_, by rw [hρl, hσl], ?_⟩
    · intro r hr; rw [hσ] at hr; exact hparams r (ok.2.1 r hr)
    · intro s hs; rw [hσ, ok.1] at hs; cases hs
    · intro s hs; rw [hσl] at hs; cases hs
  obtain ⟨ρ', hrun, _⟩ := run_sim ok (Or.inl rel) run
  exact ⟨ρ', hrun⟩

theorem check_sound {fn : Fn} {L : Layout} {C : Cert} (h : check fn L C = true) :
    Ok fn L C := by
  simpa [check] using h

end Proverb.SplitStack
