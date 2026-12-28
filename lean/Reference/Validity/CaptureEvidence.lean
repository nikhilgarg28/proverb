import Reference.Validity.CaptureHistory
import Reference.Validity.StoredProof

/-! Use the ordinary hole judgment specialized to the definition site.
A typed named proof has a recorded proposition with versioned reads.
A missing/stale named proof never requests a substitute from the hole
solver. Mutability of a local binding is distinct from a borrow mode. -/
namespace Reference.Validity.CaptureEvidence
open CaptureResolution (Binding)
open VersionPath VersionRead
open StoredProof (Term)

-- spec: fn.capture.fact logic.hole.store
structure Site where
  now : Versions
  known : Nat → Option Statement
  hole : Stage Statement Term Unit

-- spec: fn.capture.fact logic.hole.store
inductive Witness where
  | synthesized (term : Term)
  | named (home : Nat)

-- spec: fn.capture.fact
inductive ByName : Binding → Nat → Prop where
  | take : ByName (.value .take h) h
  | binding : ByName (.mutable h) h

-- spec: fn.capture.fact
inductive Proves (s : Site) (q : Statement) : Binding → Witness → Prop where
  | hole : s.hole.valid q t → Proves s q (.byType .take i) (.synthesized t)
  | given : ByName b h → s.known h = some q → Proves s q b (.named h)

-- spec: fn.capture.fact logic.version
def reuse (s : Site) (q : Statement) (h : Nat) : Except Unit Witness :=
  if s.known h = some q then .ok (.named h) else .error ()

-- spec: fn.capture.fact
def prove (s : Site) (q : Statement) : Binding → Except Unit Witness
  | .byType .take _ => (s.hole.check q).map .synthesized
  | .value .take h | .mutable h => reuse s q h
  | _ => .error ()

-- spec: fn.capture.fact logic.version
theorem reused (s : Site) (q : Statement) (h : Nat) (w : Witness) :
    reuse s q h = .ok w ↔ s.known h = some q ∧ w = .named h := by
  unfold reuse; split
  · next m => rw [Except.ok.injEq]; exact ⟨fun e => ⟨m,e.symm⟩,fun e => e.2.symm⟩
  · next m => exact iff_of_false (by intro e; cases e) (fun e => m e.1)

-- spec: fn.capture.fact
theorem proved (s : Site) (q : Statement) (b : Binding) (w : Witness) :
    prove s q b = .ok w ↔ Proves s q b w := by
  constructor
  · rcases b with ⟨_|_|_,h⟩|h|⟨_|_|_,i⟩ <;> try (intro e; cases e)
    · rintro e; obtain ⟨m,rfl⟩ := (reused ..).mp e; exact .given .take m
    · rintro e; obtain ⟨m,rfl⟩ := (reused ..).mp e; exact .given .binding m
    · rw [prove]; cases g : s.hole.check q <;> intro e <;> cases e
      exact .hole ((s.hole.accepts ..).mp g)
  · intro e; cases e with
    | hole ok => rw [prove,(s.hole.accepts ..).mpr ok]; rfl
    | given a m => cases a <;> exact (reused ..).mpr ⟨m,rfl⟩

-- spec: fn.capture.fact
def stage (s : Site) (q : Statement) := Stage.ofDecision (prove s q) (Proves s q) (proved s q)

-- spec: fn.capture.fact
theorem borrowed (s : Site) (q : Statement) (i : Nat) :
    prove s q (.byType .read i) = .error () ∧ prove s q (.byType .write i) = .error () ∧
    prove s q (.value .read i) = .error () ∧ prove s q (.value .write i) = .error () :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: fn.capture.fact logic.version
theorem fresh {s : Site} (recorded : s.known h = some (read old x)) :
    prove s (read s.now x) (.value .take h) = .ok (.named h) ↔
      ∀ p ∈ refs x, old p = s.now p := by
  rw [prove,reused,recorded,Option.some.injEq,current]
  exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

-- spec: fn.capture.fact logic.version
theorem after_writes {s : Site} (recorded : s.known h = some (read old x))
    (history : s.now = run old ws) :
    prove s (read s.now x) (.value .take h) = .ok (.named h) ↔
      ∀ p ∈ refs x, ∀ w ∈ ws, ¬Overlap w p := by
  rw [fresh recorded,← current,history,eq_comm,survives]

-- spec: fn.capture.fact logic.hole.store
theorem ordinary (ok : Proves s q b (.synthesized t)) :
    s.hole.valid q t ∧ StoredProof.clean (StoredProof.expand t) := by
  cases ok with
  | hole p => exact ⟨p,(StoredProof.storable ..).mp ⟨_,StoredProof.roundtrip _⟩⟩

-- spec: fn.capture.fact
def Supports (s : Site) (q : Statement) : Witness → Prop
  | .synthesized t => s.hole.valid q t
  | .named h => s.known h = some q

-- spec: fn.capture.fact
theorem supports (h : Proves s q b w) : Supports s q w := by
  cases h <;> assumption

end Reference.Validity.CaptureEvidence
