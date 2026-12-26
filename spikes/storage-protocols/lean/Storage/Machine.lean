/-
The machine model: what the processor does to memory, and the effects by
which the environment changes it. No Stakes, no Corps, no permissions.

Differences from Codex's `spikes/corp/Machine.lean`, each on purpose:
  * memory is bytes (`AByte`), not words; pointers are stored as their
    eight fragments;
  * blocks carry a Corp tag and a PHYSICAL base address; dead blocks keep
    their base, so a new block may reuse an old address (ABA is possible);
  * outcomes are a relation (`Step`), not a function: `read(2)` returns an
    unknown count of unknown bytes, malloc may fail, a fresh block may be
    placed at any free address;
  * there is no `alloc`: blocks are born by effects of the environment.

This file is the sequential / sequentially-consistent view, used for
functional reasoning (what a load returns). Data races and weak memory are
in `Graph.lean`, over execution graphs.
-/
namespace Storage

structure Addr where
  blk : Nat
  off : Nat
  deriving DecidableEq, Repr

/-- What one byte of memory holds. -/
inductive AByte where
  | uninit
  | data (b : UInt8)
  | ptr (to : Addr) (i : Nat)
  deriving DecidableEq, Repr

inductive Kind where
  | normal     -- only this program changes it
  | external   -- someone else may too (MAP_SHARED, MMIO)
  deriving DecidableEq, Repr

inductive Initial where
  | uninit | zero | unknown
  deriving DecidableEq, Repr

structure Block where
  tag   : Nat
  base  : Nat          -- physical address of byte 0
  size  : Nat
  align : Nat
  kind  : Kind
  live  : Bool
  bytes : Nat → AByte

structure Mem where
  blocks : Nat → Option Block    -- every block ever born; dead ones stay, with their base
  next   : Nat                   -- the next fresh block id

/-- Well-formed memory: ids at or past `next` were never born, and live
    blocks occupy disjoint physical ranges. (Dead blocks may overlap live
    ones: that is address reuse.) -/
def Mem.wf (m : Mem) : Prop :=
  (∀ i, m.next ≤ i → m.blocks i = none) ∧
  (∀ i b, m.blocks i = some b → b.base % b.align = 0) ∧
  (∀ i j bi bj, i ≠ j → m.blocks i = some bi → m.blocks j = some bj →
     bi.live = true → bj.live = true →
     bi.base + bi.size ≤ bj.base ∨ bj.base + bj.size ≤ bi.base)

def Mem.live (m : Mem) (i : Nat) : Option Block :=
  match m.blocks i with
  | some b => if b.live then some b else none
  | none => none

/-- The physical address of a logical one (dead blocks included). -/
def Mem.phys (m : Mem) (a : Addr) : Option Nat :=
  (m.blocks a.blk).map (fun b => b.base + a.off)

def Block.read (b : Block) (off n : Nat) : List AByte :=
  (List.range n).map (fun k => b.bytes (off + k))

def Block.write (b : Block) (off : Nat) (bs : List AByte) : Block :=
  { b with bytes := fun k => if off ≤ k ∧ k < off + bs.length then bs.getD (k - off) .uninit else b.bytes k }

def Mem.set (m : Mem) (i : Nat) (b : Block) : Mem :=
  { m with blocks := fun j => if j = i then some b else m.blocks j }

/-- `n` bytes at `a` lie in a live block of the given kind. -/
def Mem.inRange (m : Mem) (a : Addr) (n : Nat) (k : Kind) : Prop :=
  ∃ b, m.live a.blk = some b ∧ b.kind = k ∧ a.off + n ≤ b.size

/-- Physical equality of two byte sequences, as `cmpxchg` compares them:
    data by value, pointer fragments by ADDRESS, not by block identity. -/
def physEq (m : Mem) : List AByte → List AByte → Prop
  | [], [] => True
  | .data x :: xs, .data y :: ys => x = y ∧ physEq m xs ys
  | .ptr a i :: xs, .ptr b j :: ys => i = j ∧ m.phys a = m.phys b ∧ m.phys a ≠ none ∧ physEq m xs ys
  | _, _ => False

inductive Op where
  | nop
  | load (a : Addr) (n align : Nat)
  | store (a : Addr) (align : Nat) (bs : List AByte)
  | copy (src dst : Addr) (n : Nat)            -- overlap within one block faults (memcpy)
  | fill (dst : Addr) (n : Nat) (v : UInt8)
  | forget (a : Addr) (n : Nat)                -- bytes become uninit, no code
  | cas (a : Addr) (expect new : List AByte)   -- one atomic step (SC view)
  | volLoad (a : Addr) (n : Nat)               -- External blocks only
  | volStore (a : Addr) (bs : List AByte)
  -- effects of the environment
  | birth (tag size align : Nat) (init : Initial) (kind : Kind)
  | retire (blk : Nat)
  | writesData (a : Addr) (n : Nat) (exact : Bool)
  | readsData (a : Addr) (n : Nat)
  | retag (blk tag : Nat)

inductive Reply where
  | unit
  | bytes (bs : List AByte)
  | born (a : Addr)
  | count (k : Nat)
  | cas (old : List AByte) (ok : Bool)
  deriving Inhabited

def isData : AByte → Prop
  | .data _ => True
  | _ => False

/-- When a step faults. -/
def Faults (m : Mem) : Op → Prop
  | .nop => False
  | .load a n al =>
      ¬ m.inRange a n .normal ∨ ¬ (∃ p, m.phys a = some p ∧ p % al = 0) ∨
      (∃ b, m.live a.blk = some b ∧ .uninit ∈ b.read a.off n)
  | .store a al bs => ¬ m.inRange a bs.length .normal ∨ ¬ (∃ p, m.phys a = some p ∧ p % al = 0)
  | .copy s d n => ¬ m.inRange s n .normal ∨ ¬ m.inRange d n .normal ∨
      (s.blk = d.blk ∧ ¬ (s.off + n ≤ d.off ∨ d.off + n ≤ s.off))
  | .fill d n _ => ¬ m.inRange d n .normal
  | .forget a n => ¬ m.inRange a n .normal
  | .cas a e _ => ¬ m.inRange a e.length .normal ∨
      (∃ b, m.live a.blk = some b ∧ .uninit ∈ b.read a.off e.length)
  | .volLoad a n => ¬ m.inRange a n .external
  | .volStore a bs => ¬ m.inRange a bs.length .external
  | .birth _ _ al _ _ => al = 0
  | .retire i => m.live i = none
  | .writesData a n _ => ¬ m.inRange a n .normal
  | .readsData a n => ¬ m.inRange a n .normal ∨
      (∃ b, m.live a.blk = some b ∧ ∃ x ∈ b.read a.off n, ¬ isData x)
  | .retag i _ => m.live i = none

def initBytes : Initial → (Nat → AByte) → Prop
  | .uninit, f => ∀ k, f k = .uninit
  | .zero, f => ∀ k, f k = .data 0
  | .unknown, f => ∀ k, isData (f k)

/-- The outcomes of a step that does not fault. -/
inductive Step : Mem → Op → Reply → Mem → Prop
  | nop m : Step m .nop .unit m
  | load m a n al b :
      m.live a.blk = some b → Step m (.load a n al) (.bytes (b.read a.off n)) m
  | store m a al bs b :
      m.live a.blk = some b → Step m (.store a al bs) .unit (m.set a.blk (b.write a.off bs))
  | copy m s d n bs bd :
      m.live s.blk = some bs → m.live d.blk = some bd →
      Step m (.copy s d n) .unit (m.set d.blk (bd.write d.off (bs.read s.off n)))
  | fill m d n v b :
      m.live d.blk = some b →
      Step m (.fill d n v) .unit (m.set d.blk (b.write d.off (List.replicate n (.data v))))
  | forget m a n b :
      m.live a.blk = some b →
      Step m (.forget a n) .unit (m.set a.blk (b.write a.off (List.replicate n .uninit)))
  | casOk m a e nw b :
      m.live a.blk = some b → physEq m (b.read a.off e.length) e →
      Step m (.cas a e nw) (.cas (b.read a.off e.length) true) (m.set a.blk (b.write a.off nw))
  | casFail m a e nw b :
      m.live a.blk = some b → ¬ physEq m (b.read a.off e.length) e →
      Step m (.cas a e nw) (.cas (b.read a.off e.length) false) m
  | volLoad m a n bs :
      bs.length = n → (∀ x ∈ bs, isData x) → Step m (.volLoad a n) (.bytes bs) m
  | volStore m a bs : Step m (.volStore a bs) .unit m
  | birthOk m tag size al init kind base f :
      base % al = 0 →
      (∀ j bj, m.blocks j = some bj → bj.live = true →
         base + size ≤ bj.base ∨ bj.base + bj.size ≤ base) →
      initBytes init f →
      Step m (.birth tag size al init kind) (.born ⟨m.next, 0⟩)
        { blocks := fun j => if j = m.next then
                      some { tag, base, size, align := al, kind, live := true, bytes := f }
                    else m.blocks j,
          next := m.next + 1 }
  | birthFail m tag size al init kind : Step m (.birth tag size al init kind) .unit m
  | retire m i b :
      m.live i = some b → Step m (.retire i) .unit (m.set i { b with live := false })
  | writesData m a n ex k bs b :
      m.live a.blk = some b → k ≤ n → (ex = true → k = n) → bs.length = k → (∀ x ∈ bs, isData x) →
      Step m (.writesData a n ex) (.count k) (m.set a.blk (b.write a.off bs))
  | readsData m a n : Step m (.readsData a n) .unit m
  | retag m i b t :
      m.live i = some b → Step m (.retag i t) .unit (m.set i { b with tag := t })

/-! ### Basic facts -/

theorem Mem.live_some {m : Mem} {i : Nat} {b : Block} (h : m.live i = some b) :
    m.blocks i = some b ∧ b.live = true := by
  unfold Mem.live at h
  split at h
  · rename_i b' e
    by_cases hl : b'.live = true
    · simp [hl] at h; subst h; exact ⟨e, hl⟩
    · simp [hl] at h
  · simp at h

/-- Every step keeps memory well formed. -/
theorem Step.wf {m m' : Mem} {op : Op} {r : Reply} (s : Step m op r m') (h : m.wf) : m'.wf := by
  have keep : ∀ (i : Nat) (b b' : Block), m.live i = some b → b'.base = b.base → b'.size = b.size →
      b'.align = b.align → (m.set i b').wf := by
    intro i b b' hb e1 e2 e3
    obtain ⟨hb1, hb2⟩ := Mem.live_some hb
    refine ⟨fun j hj => ?_, fun j bj hj => ?_, fun j k bj bk hjk hj hk lj lk => ?_⟩
    · simp only [Mem.set]
      have : j ≠ i := by
        intro e; subst e
        rw [h.1 j hj] at hb1; cases hb1
      simp [this, h.1 j hj]
    · simp only [Mem.set] at hj
      by_cases ej : j = i
      · simp [ej] at hj; subst hj; rw [e1, e3]; exact h.2.1 i b hb1
      · simp [ej] at hj; exact h.2.1 j bj hj
    · simp only [Mem.set] at hj hk
      by_cases ej : j = i <;> by_cases ek : k = i
      · exact absurd (ej.trans ek.symm) hjk
      · simp [ej] at hj; subst hj; simp [ek] at hk
        have := h.2.2 i k b bk (by intro x; exact ek x.symm) hb1 hk hb2 lk
        rw [e1, e2]; exact this
      · simp [ek] at hk; subst hk; simp [ej] at hj
        have := h.2.2 j i bj b ej hj hb1 lj hb2
        rw [e1, e2]; exact this
      · simp [ej] at hj; simp [ek] at hk
        exact h.2.2 j k bj bk hjk hj hk lj lk
  cases s with
  | nop => exact h
  | load => exact h
  | store _ _ _ b hb => exact keep _ b _ hb rfl rfl rfl
  | copy _ _ _ _ bd _ hd => exact keep _ bd _ hd rfl rfl rfl
  | fill _ _ _ b hb => exact keep _ b _ hb rfl rfl rfl
  | forget _ _ b hb => exact keep _ b _ hb rfl rfl rfl
  | casOk _ _ _ b hb _ => exact keep _ b _ hb rfl rfl rfl
  | casFail => exact h
  | volLoad => exact h
  | volStore => exact h
  | birthOk tag size al init kind base f hal hfree _ =>
    refine ⟨fun j hj => ?_, fun j bj hj => ?_, fun j k bj bk hjk hj hk lj lk => ?_⟩
    · simp only at hj
      have : j ≠ m.next := by omega
      simp [this]; exact h.1 j (by omega)
    · simp only at hj
      by_cases ej : j = m.next
      · simp [ej] at hj; subst hj; exact hal
      · simp [ej] at hj; exact h.2.1 j bj hj
    · simp only at hj hk
      by_cases ej : j = m.next <;> by_cases ek : k = m.next
      · exact absurd (ej.trans ek.symm) hjk
      · simp [ej] at hj; subst hj; simp [ek] at hk
        exact hfree k bk hk lk
      · simp [ek] at hk; subst hk; simp [ej] at hj
        have := hfree j bj hj lj
        simp only; omega
      · simp [ej] at hj; simp [ek] at hk
        exact h.2.2 j k bj bk hjk hj hk lj lk
  | birthFail => exact h
  | retire i b hb =>
    obtain ⟨hb1, _⟩ := Mem.live_some hb
    refine ⟨fun j hj => ?_, fun j bj hj => ?_, fun j k bj bk hjk hj hk lj lk => ?_⟩
    · simp only [Mem.set]
      have : j ≠ i := by intro e; subst e; rw [h.1 j hj] at hb1; cases hb1
      simp [this, h.1 j hj]
    · simp only [Mem.set] at hj
      by_cases ej : j = i
      · simp [ej] at hj; subst hj; exact h.2.1 i b hb1
      · simp [ej] at hj; exact h.2.1 j bj hj
    · simp only [Mem.set] at hj hk
      by_cases ej : j = i
      · simp [ej] at hj; subst hj; simp at lj
      · by_cases ek : k = i
        · simp [ek] at hk; subst hk; simp at lk
        · simp [ej] at hj; simp [ek] at hk
          exact h.2.2 j k bj bk hjk hj hk lj lk
  | writesData _ _ _ _ _ b hb => exact keep _ b _ hb rfl rfl rfl
  | readsData => exact h
  | retag _ b _ hb => exact keep _ b _ hb rfl rfl rfl

/-! ### ABA is in the model

A dead block's address may be reused. `cas` compares addresses, so a CAS
expecting a pointer into the dead block succeeds against a pointer into the
new one, and returns the NEW pointer (with its own provenance). A proof can
learn only that the two addresses were equal, never that the memory held
the expected logical pointer. -/

def abaNew : Block :=
  { tag := 0, base := 8192, size := 8, align := 8, kind := .normal, live := true,
    bytes := (fun k => .ptr ⟨1, 0⟩ k) }

def abaOld (live : Bool) : Block :=
  { tag := 0, base := 4096, size := 8, align := 8, kind := .normal, live := live,
    bytes := (fun _ => .uninit) }

def abaMem : Mem :=
  { blocks := fun j =>
      if j = 0 then some (abaOld false)
      else if j = 1 then some (abaOld true)
      else if j = 2 then some abaNew
      else none,
    next := 3 }

def ptrBytes (a : Addr) : List AByte := (List.range 8).map (fun k => .ptr a k)

theorem aba_cas_succeeds :
    ∃ m', Step abaMem (.cas ⟨2, 0⟩ (ptrBytes ⟨0, 0⟩) (ptrBytes ⟨2, 0⟩))
      (.cas (ptrBytes ⟨1, 0⟩) true) m' := by
  have e : abaNew.read 0 (ptrBytes ⟨0, 0⟩).length = ptrBytes ⟨1, 0⟩ := by decide
  have h := Step.casOk abaMem ⟨2, 0⟩ (ptrBytes ⟨0, 0⟩) (ptrBytes ⟨2, 0⟩) abaNew
    (by simp [Mem.live, abaMem, abaNew])
    (by rw [e]; simp [physEq, ptrBytes, Mem.phys, abaMem, abaNew, abaOld, List.range, List.range.loop])
  rw [e] at h
  exact ⟨_, h⟩

/-- The expected and the found pointer are different logical addresses. -/
theorem aba_logically_different : (⟨0, 0⟩ : Addr) ≠ ⟨1, 0⟩ := by decide

end Storage
