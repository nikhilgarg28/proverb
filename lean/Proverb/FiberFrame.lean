/-
The frame of a function that may wait (chapter 175, RFC 0175): the checker of
its layout, and the proof that the checker is enough.

Such a function is cut after each call that may wait. What it needs
afterwards lies in its frame, in the block of the fiber or thread that runs it.
Two variables may share bytes there if they are never needed at once.

One function is modelled at a time, before it is cut. A call that may wait is
an adversary: it may overwrite every register, every byte of the block at or
past the call's extent, where the callee's frame begins, and every slot whose
address has been lent. Then it returns some value. A wait inside the call is
the worst case of such a call, so recursion and whole programs need no
separate treatment. A call that can't wait writes only what has been lent.

Two semantics are given for the same instructions.

* The reference semantics (`RStep`). Every slot has storage of its own,
  registers survive a call, and a call changes only the slots that have
  been lent.
* The layout semantics (`LStep`). Slots are ranges of bytes in one frame,
  and may share them. A call destroys what it may destroy.

The checker (`Ok`) is a translation validator. The compiler supplies the
layout and a certificate: the registers and slots live before each
instruction, and the slots that may have been lent by then. The checker
tests local conditions at each instruction and computes no fixed point.
The algorithm that makes the layout is not modelled and may change freely.

`sound` is the claim: for a checked function, every trace of the layout
semantics is a trace of the reference semantics, up to the address that a
return goes to.

A register holds one byte here, and a value of several bytes is several
registers, which `store` writes at once.

## What is assumed

The theorem is about this file's two semantics, and says nothing about
machine code unless these hold.

* **A1, cutting.** The pieces compute what the instructions say, and a piece
  gets the address of its own frame. A piece is a function of its own whose
  only inputs are that address and the call's result, so nothing else can be
  carried over a call that may wait. In the model such a call replaces every
  register by junk.
* **A2, what a call may destroy.** A callee, and any wait inside it, writes
  only bytes at or past the call's extent and slots lent by this function.
  For a callee compiled from Proverb this is the same theorem one frame
  down; for the runtime it is trusted. The caller writes the callee's link at
  the extent, which counts as the callee's.
* **A3, loans end.** After `unlend s` or `scope s`, nothing reads or writes
  `s` through an address taken before it. The first keeps the contents, as
  after a call to which `&mut x` was given. This is the source language's
  rule on how long a loan lasts.
* **A4, addresses are not values.** `lend` records that a slot's address
  has left the function; the address itself is not a register value. A
  program that computes with addresses is outside the model.
* **A5, large arguments and results.** One that is passed by address lies in
  a slot of the caller, which is lent at the call.

## What the model does not show

A call is a single step here, and its callee rewrites all lent slots in both
semantics. So `sound` can't tell apart what the callee does on the way. The
checker also asks that lent slots lie below the call's extent (L3) and share
no byte with each other (L4). `lent_below` and `lent_apart` say what this
gives a callee that reads and writes them in many steps.

The model has one block that is long enough, so it says nothing about blocks
that are added.
-/
namespace Proverb.FiberFrame

abbrev Val := Nat
abbrev Reg := Nat
abbrev Slot := Nat

/-- The instructions of one function. A label is an index into its code. -/
inductive Instr where
  | const (r : Reg) (v : Val)
  | add (r a b : Reg)
  /-- `r := s[i]` -/
  | load (r : Reg) (s : Slot) (i : Nat)
  /-- `s[i..i + as.length] := as`, one register for each byte. -/
  | store (s : Slot) (i : Nat) (as : List Reg)
  /-- `s` starts a new scope: its contents are undefined and it is not lent. -/
  | scope (s : Slot)
  /-- The address of `s` leaves the function. -/
  | lend (s : Slot)
  /-- The loans of `s` have ended. It keeps its contents. -/
  | unlend (s : Slot)
  /-- `r := f(args)`, where `f` may wait. Its frame lies in the block. -/
  | call (r : Reg) (f : Nat) (args : List Reg)
  /-- `r := f(args)`, where `f` can't wait. Its frame is on the thread's
  stack. -/
  | plain (r : Reg) (f : Nat) (args : List Reg)
  | jmp (l : Nat)
  /-- To `l₁` when `a` is not zero, otherwise to `l₂`. -/
  | br (a : Reg) (l₁ l₂ : Nat)
  | ret (a : Reg)
  deriving Repr, DecidableEq

structure Fn where
  code : List Instr
  /-- The number of bytes of each slot. -/
  size : Slot → Nat
  /-- The slot with the address of the caller's next piece. The caller writes
  it before the function starts, and a return reads it. -/
  link : Slot
  params : List Reg

/-- Where each slot lies in the frame, and the extent at each call that may
wait. Bytes are numbered from the start of the frame. The callee's frame
begins at the extent. -/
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

/-- `f` with `vs` written from `i` on. -/
def write (f : Nat → Val) (i : Nat) (vs : List Val) : Nat → Val :=
  fun x => if i ≤ x ∧ x < i + vs.length then vs.getD (x - i) 0 else f x

/-- What can be seen of a step from outside the function. -/
inductive Label where
  | silent
  /-- A call: the callee, its arguments, the lent slots as the callee finds
  them, and its result. -/
  | call (f : Nat) (args : List Val) (seen : Slot → Nat → Val) (result : Val)
  /-- A return: the value, and the address it goes to. -/
  | ret (v : Val) (to : Nat → Val)

/-! ## The reference semantics -/

structure RState where
  pc : Nat
  regs : Reg → Val
  slots : Slot → Nat → Val
  lent : List Slot

/-- The lent slots, as a callee finds them. -/
def RState.seen (fn : Fn) (σ : RState) : Slot → Nat → Val :=
  fun s i => if s ∈ σ.lent ∧ i < fn.size s then σ.slots s i else 0

/-- The bytes of the address to return to. -/
def RState.to (fn : Fn) (σ : RState) : Nat → Val :=
  fun i => if i < fn.size fn.link then σ.slots fn.link i else 0

inductive RStep (fn : Fn) : RState → Label → RState → Prop where
  | const {σ r v} : fn.code[σ.pc]? = some (.const r v) →
      RStep fn σ .silent { σ with pc := σ.pc + 1, regs := set σ.regs r v }
  | add {σ r a b} : fn.code[σ.pc]? = some (.add r a b) →
      RStep fn σ .silent
        { σ with pc := σ.pc + 1, regs := set σ.regs r (σ.regs a + σ.regs b) }
  | load {σ r s i} : fn.code[σ.pc]? = some (.load r s i) →
      RStep fn σ .silent
        { σ with pc := σ.pc + 1, regs := set σ.regs r (σ.slots s i) }
  | store {σ s i as} : fn.code[σ.pc]? = some (.store s i as) →
      RStep fn σ .silent
        { σ with pc := σ.pc + 1,
                 slots := fun t => if t = s then write (σ.slots s) i (as.map σ.regs) else σ.slots t }
  /-- The new scope's contents `w` are arbitrary. -/
  | scope {σ s} (w : Nat → Val) : fn.code[σ.pc]? = some (.scope s) →
      RStep fn σ .silent
        { σ with pc := σ.pc + 1,
                 slots := fun t => if t = s then w else σ.slots t,
                 lent := σ.lent.filter (· ≠ s) }
  | lend {σ s} : fn.code[σ.pc]? = some (.lend s) →
      RStep fn σ .silent { σ with pc := σ.pc + 1, lent := s :: σ.lent }
  | unlend {σ s} : fn.code[σ.pc]? = some (.unlend s) →
      RStep fn σ .silent { σ with pc := σ.pc + 1, lent := σ.lent.filter (· ≠ s) }
  /-- The callee returns any `v` and leaves any `w` in the lent slots. It
  changes nothing else. -/
  | call {σ r f args} (v : Val) (w : Slot → Nat → Val) :
      fn.code[σ.pc]? = some (.call r f args) →
      RStep fn σ (.call f (args.map σ.regs) (σ.seen fn) v)
        { σ with pc := σ.pc + 1, regs := set σ.regs r v,
                 slots := fun s i =>
                   if s ∈ σ.lent ∧ i < fn.size s then w s i else σ.slots s i }
  /-- As `call`: a caller can't tell whether the callee might have waited. -/
  | plain {σ r f args} (v : Val) (w : Slot → Nat → Val) :
      fn.code[σ.pc]? = some (.plain r f args) →
      RStep fn σ (.call f (args.map σ.regs) (σ.seen fn) v)
        { σ with pc := σ.pc + 1, regs := set σ.regs r v,
                 slots := fun s i =>
                   if s ∈ σ.lent ∧ i < fn.size s then w s i else σ.slots s i }
  | jmp {σ l} : fn.code[σ.pc]? = some (.jmp l) →
      RStep fn σ .silent { σ with pc := l }
  | br {σ a l₁ l₂} : fn.code[σ.pc]? = some (.br a l₁ l₂) →
      RStep fn σ .silent { σ with pc := if σ.regs a ≠ 0 then l₁ else l₂ }
  | ret {σ a} : fn.code[σ.pc]? = some (.ret a) →
      RStep fn σ (.ret (σ.regs a) (σ.to fn)) { σ with pc := fn.code.length }

/-! ## The layout semantics -/

structure LState where
  pc : Nat
  regs : Reg → Val
  /-- The bytes of the block, from the start of this function's frame on. -/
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

def LState.to (fn : Fn) (L : Layout) (σ : LState) : Nat → Val :=
  fun i => if i < fn.size fn.link then σ.mem (L.off fn.link + i) else 0

inductive LStep (fn : Fn) (L : Layout) : LState → Label → LState → Prop where
  | const {σ r v} : fn.code[σ.pc]? = some (.const r v) →
      LStep fn L σ .silent { σ with pc := σ.pc + 1, regs := set σ.regs r v }
  | add {σ r a b} : fn.code[σ.pc]? = some (.add r a b) →
      LStep fn L σ .silent
        { σ with pc := σ.pc + 1, regs := set σ.regs r (σ.regs a + σ.regs b) }
  | load {σ r s i} : fn.code[σ.pc]? = some (.load r s i) →
      LStep fn L σ .silent
        { σ with pc := σ.pc + 1, regs := set σ.regs r (σ.mem (L.off s + i)) }
  | store {σ s i as} : fn.code[σ.pc]? = some (.store s i as) →
      LStep fn L σ .silent
        { σ with pc := σ.pc + 1, mem := write σ.mem (L.off s + i) (as.map σ.regs) }
  /-- A new scope writes nothing. -/
  | scope {σ s} : fn.code[σ.pc]? = some (.scope s) →
      LStep fn L σ .silent
        { σ with pc := σ.pc + 1, lent := σ.lent.filter (· ≠ s) }
  | lend {σ s} : fn.code[σ.pc]? = some (.lend s) →
      LStep fn L σ .silent { σ with pc := σ.pc + 1, lent := s :: σ.lent }
  | unlend {σ s} : fn.code[σ.pc]? = some (.unlend s) →
      LStep fn L σ .silent { σ with pc := σ.pc + 1, lent := σ.lent.filter (· ≠ s) }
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
  /-- A callee that can't wait returns through the thread's stack, so the
  registers are as before. It writes nothing but lent slots. -/
  | plain {σ r f args} (v : Val) (g : Nat → Val) :
      fn.code[σ.pc]? = some (.plain r f args) →
      LStep fn L σ (.call f (args.map σ.regs) (σ.seen fn L) v)
        { σ with pc := σ.pc + 1, regs := set σ.regs r v,
                 mem := fun c => if covered fn L σ.lent c then g c else σ.mem c }
  | jmp {σ l} : fn.code[σ.pc]? = some (.jmp l) →
      LStep fn L σ .silent { σ with pc := l }
  | br {σ a l₁ l₂} : fn.code[σ.pc]? = some (.br a l₁ l₂) →
      LStep fn L σ .silent { σ with pc := if σ.regs a ≠ 0 then l₁ else l₂ }
  | ret {σ a} : fn.code[σ.pc]? = some (.ret a) →
      LStep fn L σ (.ret (σ.regs a) (σ.to fn L)) { σ with pc := fn.code.length }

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
  | .store s i as =>
      i + as.length ≤ fn.size s ∧ (∀ a ∈ as, a ∈ C.liveR pc) ∧
      Sub (C.liveR (pc + 1)) (C.liveR pc) ∧
      -- Every other slot live after the store was live before it, and
      -- shares no cell with the slot written.
      (∀ t ∈ C.liveS (pc + 1), t ≠ s → t ∈ C.liveS pc ∧ Disj fn L s t) ∧
      -- The slot was live before, unless the store writes all of it.
      (s ∈ C.liveS (pc + 1) → s ∈ C.liveS pc ∨ (i = 0 ∧ as.length = fn.size s)) ∧
      Sub (C.lent pc) (C.lent (pc + 1))
  | .scope s =>
      Sub (C.liveR (pc + 1)) (C.liveR pc) ∧
      SubExcept (C.liveS (pc + 1)) s (C.liveS pc) ∧
      SubExcept (C.lent pc) s (C.lent (pc + 1))
  | .lend s =>
      Sub (C.liveR (pc + 1)) (C.liveR pc) ∧
      Sub (C.liveS (pc + 1)) (C.liveS pc) ∧
      Sub (C.lent pc) (C.lent (pc + 1)) ∧ s ∈ C.lent (pc + 1)
  | .unlend s =>
      Sub (C.liveR (pc + 1)) (C.liveR pc) ∧
      Sub (C.liveS (pc + 1)) (C.liveS pc) ∧
      SubExcept (C.lent pc) s (C.lent (pc + 1))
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
      (∀ s ∈ C.lent pc, ∀ t ∈ C.liveS (pc + 1), s ≠ t → Disj fn L s t) ∧
      -- L4: nor with another slot that it may read or write.
      (∀ s ∈ C.lent pc, ∀ t ∈ C.lent pc, s ≠ t → Disj fn L s t)
  | .plain r _ args =>
      (∀ a ∈ args, a ∈ C.liveR pc) ∧
      SubExcept (C.liveR (pc + 1)) r (C.liveR pc) ∧
      Sub (C.liveS (pc + 1)) (C.liveS pc) ∧
      -- L1 and L2, as at a call that may wait.
      Sub (C.lent pc) (C.liveS pc) ∧
      Sub (C.lent pc) (C.lent (pc + 1)) ∧
      (∀ s ∈ C.lent pc, ∀ t ∈ C.liveS (pc + 1), s ≠ t → Disj fn L s t) ∧
      -- L4: nor with another slot that it may read or write.
      (∀ s ∈ C.lent pc, ∀ t ∈ C.lent pc, s ≠ t → Disj fn L s t)
  | .jmp l => Flow C pc l
  | .br a l₁ l₂ => a ∈ C.liveR pc ∧ Flow C pc l₁ ∧ Flow C pc l₂
  | .ret a => a ∈ C.liveR pc ∧ fn.link ∈ C.liveS pc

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

On entry only the link is live, so any other slot is written or given a scope
before it is read, and only the parameters are live registers. The link is
where the caller writes it, at the start of the frame. -/
def Ok (fn : Fn) (L : Layout) (C : Cert) : Prop :=
  L.off fn.link = 0 ∧ (∀ s ∈ C.liveS 0, s = fn.link) ∧ Sub (C.liveR 0) fn.params ∧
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
  have := h.2.2.2 pc (List.mem_range.mpr hlt)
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
  | @store s i as hi =>
    obtain ⟨hb, ha, hR, hO, hW, hT⟩ := ok.at hi
    have hvs : as.map ρ.regs = as.map σ.regs :=
      List.map_congr_left (fun a h => hregs a (ha a h))
    refine ⟨_, RStep.store (hpc ▸ hi), Or.inl ⟨by simp [hpc], ?_, ?_, hlent, ?_⟩⟩
    · intro x hx; exact hregs x (hR x hx)
    · intro t ht j hj
      by_cases hts : t = s
      · subst hts
        simp only [ite_true, write, List.length_map, hvs]
        by_cases hji : i ≤ j ∧ j < i + as.length
        · have h' : L.off t + i ≤ L.off t + j ∧ L.off t + j < L.off t + i + as.length := by omega
          have he : L.off t + j - (L.off t + i) = j - i := by omega
          rw [ite_eq_left hji, ite_eq_left h', he]
        · have h' : ¬ (L.off t + i ≤ L.off t + j ∧ L.off t + j < L.off t + i + as.length) := by
            omega
          rw [ite_eq_right hji, ite_eq_right h']
          rcases hW ht with hlive | hone
          · exact hslots t hlive j hj
          · omega
      · obtain ⟨hlive, hd⟩ := hO t ht hts
        have h' : ¬ (L.off s + i ≤ L.off t + j ∧ L.off t + j < L.off s + i + as.length) := by
          unfold Disj at hd; omega
        simp only [hts, ite_false, write, List.length_map, ite_eq_right h']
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
  | @unlend s hi =>
    obtain ⟨hR, hS, hT⟩ := ok.at hi
    refine ⟨_, RStep.unlend (hpc ▸ hi),
      Or.inl ⟨by simp [hpc], ?_, ?_, by simp [hlent], ?_⟩⟩
    · intro x hx; exact hregs x (hR x hx)
    · intro t ht j hj; exact hslots t (hS t ht) j hj
    · intro t ht
      obtain ⟨hm, hne⟩ := List.mem_filter.mp ht
      exact hT t (hlentOk t hm) (by simpa using hne)
  | @call r f args v junk g hi =>
    obtain ⟨hargs, hR, hS, hLS, hT, hE, _, hD, _⟩ := ok.at hi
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
  | @plain r f args v g hi =>
    obtain ⟨hargs, hR, hS, hLS, hT, hD, _⟩ := ok.at hi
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
    have hstep := RStep.plain (fn := fn) (σ := ρ) v (fun s i => g (L.off s + i)) (hpc ▸ hi)
    rw [hargsEq, hseen] at hstep
    refine ⟨_, hstep, Or.inl ⟨by simp [hpc], ?_, ?_, hlent, ?_⟩⟩
    · intro x hx
      by_cases hxr : x = r
      · simp [set, hxr]
      · simp [set, hxr]; exact hregs x (hR x hx hxr)
    · intro t ht j hj
      show (if t ∈ ρ.lent ∧ j < fn.size t then g (L.off t + j) else ρ.slots t j) =
        (if covered fn L σ.lent (L.off t + j)
          then g (L.off t + j) else σ.mem (L.off t + j))
      rw [hlent]
      by_cases hl : t ∈ σ.lent
      · have hcov : covered fn L σ.lent (L.off t + j) := ⟨t, hl, by omega, by omega⟩
        simp [hl, hj, hcov]
      · have hcov : ¬ covered fn L σ.lent (L.off t + j) := by
          rintro ⟨s, hs, h1, h2⟩
          have hne : s ≠ t := fun e => hl (e ▸ hs)
          have hd := hD s (hlentOk s hs) t ht hne
          unfold Disj at hd; omega
        simp only [hl, false_and, ite_false, hcov]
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
    obtain ⟨ha, hl⟩ : a ∈ C.liveR σ.pc ∧ fn.link ∈ C.liveS σ.pc := ok.at hi
    have hto : ρ.to fn = σ.to fn L := by
      funext i
      unfold RState.to LState.to
      by_cases hi' : i < fn.size fn.link
      · simp only [hi', ite_true]; exact hslots fn.link hl i hi'
      · simp only [hi', ite_false]
    have hstep := RStep.ret (fn := fn) (σ := ρ) (hpc ▸ hi)
    rw [hregs a ha, hto] at hstep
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
certificate pass. Start the layout semantics with any registers, any
contents of the block and nothing lent. Start the reference semantics with
registers that agree on the parameters and with the same address to return to,
the other slots holding anything. Then every
sequence of labels of the layout semantics, whatever the calls destroy, is
a sequence of labels of the reference semantics: the same calls with the
same arguments, the same lent contents and the same results, and a return of
the same value to the same address. -/
theorem sound {fn : Fn} {L : Layout} {C : Cert} (ok : Ok fn L C)
    (ρ : RState) (σ σ' : LState) (labs : List Label)
    (hρ : ρ.pc = 0) (hσ : σ.pc = 0) (hρl : ρ.lent = []) (hσl : σ.lent = [])
    (hparams : ∀ r ∈ fn.params, ρ.regs r = σ.regs r)
    (hlink : ∀ i, i < fn.size fn.link → ρ.slots fn.link i = σ.mem i)
    (run : LRun fn L σ labs σ') :
    ∃ ρ', RRun fn ρ labs ρ' := by
  have rel : Rel fn L C ρ σ := by
    refine ⟨by rw [hρ, hσ], ?_, ?_, by rw [hρl, hσl], ?_⟩
    · intro r hr; rw [hσ] at hr; exact hparams r (ok.2.2.1 r hr)
    · intro s hs i hi
      rw [hσ] at hs
      have := ok.2.1 s hs
      subst this
      rw [ok.1, Nat.zero_add]; exact hlink i hi
    · intro s hs; rw [hσl] at hs; cases hs
  obtain ⟨ρ', hrun, _⟩ := run_sim ok (Or.inl rel) run
  exact ⟨ρ', hrun⟩

theorem check_sound {fn : Fn} {L : Layout} {C : Cert} (h : check fn L C = true) :
    Ok fn L C := by
  simpa [check] using h

/-- What the callee may write: the lent slots of this function, and for one
that may wait its own part of the block. L3 and L4 keep these apart while the
callee runs, which `sound` can't show, since a call is a single step in it.
A byte that is written in one lent slot is in no other, and in no frame above. -/
theorem lent_apart {fn : Fn} {L : Layout} {C : Cert} (ok : Ok fn L C)
    {pc r f : Nat} {args : List Reg}
    (hi : fn.code[pc]? = some (.call r f args) ∨ fn.code[pc]? = some (.plain r f args))
    {s t : Slot} (hs : s ∈ C.lent pc) (ht : t ∈ C.lent pc) (hne : s ≠ t)
    {i j : Nat} (h1 : i < fn.size s) (h2 : j < fn.size t) :
    L.off s + i ≠ L.off t + j := by
  have hd : Disj fn L s t := by
    rcases hi with hi | hi
    · obtain ⟨_, _, _, _, _, _, _, _, h⟩ := ok.at hi; exact h s hs t ht hne
    · obtain ⟨_, _, _, _, _, _, h⟩ := ok.at hi; exact h s hs t ht hne
  unfold Disj at hd; omega

theorem lent_below {fn : Fn} {L : Layout} {C : Cert} (ok : Ok fn L C)
    {pc r f : Nat} {args : List Reg} (hi : fn.code[pc]? = some (.call r f args))
    {s : Slot} (hs : s ∈ C.lent pc) {i : Nat} (h : i < fn.size s) :
    L.off s + i < L.extent pc := by
  obtain ⟨_, _, _, _, _, _, hb, _, _⟩ := ok.at hi
  have := hb s hs; omega

end Proverb.FiberFrame
