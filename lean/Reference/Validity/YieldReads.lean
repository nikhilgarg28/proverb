import Reference.Validity.YieldPublic

/-! The generic read cases start at an established shared
dereference. Hold the original typed object as payload and read
its projections. The conditional put examples start after testing
the original tag. -/
namespace Reference.Validity.YieldReads
open YieldPass YieldReceipts YieldPublic YieldPublish

-- spec: fn.accessor.yield
def refer {A : Type} (value : A) : Source A :=
  ⟨.call .shared [(.shared,.direct (.storage 0 .needs .read))],value,0⟩

-- spec: fn.accessor.yield
def inspect {A B : Type} (value : A) (read : A → B) :=
  ((YieldPass.stage A .shared).check (refer value)).map (fun s => read s.entry.hold)

-- spec: fn.accessor.yield
theorem original {A B : Type} (value : A) (read : A → B) :
    inspect value read = .ok (read value) := by rfl

-- spec: fn.accessor.yield
theorem grid :
    inspect [7,42] (fun xs => xs[1]?.getD 0) = .ok 42 := by rfl

-- spec: fn.accessor.yield
def table (rows : List (Option Nat)) (i : Nat) :=
  inspect rows (fun xs => xs[i]?.join.getD 7)

-- spec: fn.accessor.yield
theorem entries :
    let xs := [some 5,some 42]
    table xs 0 = .ok 5 ∧ table xs 2 = .ok 7 ∧ table xs 1 = .ok 42 ∧
    table [none,some 42] 0 = .ok 7 := by exact ⟨rfl,rfl,rfl,rfl⟩

-- spec: fn.accessor.yield
structure Packet where
  slot : Option Nat

-- spec: fn.accessor.yield
structure Envelope where
  packet : Packet

-- spec: fn.accessor.yield
theorem outer :
    inspect (Envelope.mk ⟨some 42⟩) (fun e => e.packet.slot.getD 7) = .ok 42 := by rfl

-- spec: fn.accessor.yield
theorem inner :
    inspect (Packet.mk (some 42)) (fun p => p.slot.getD 7) = .ok 42 := by rfl

-- spec: fn.accessor.yield
theorem selected :
    inspect [7,42] (fun xs => xs[1]?) = .ok (some 42) ∧
    inspect [7,42] (fun xs => xs[0]?) = .ok (some 7) :=
  ⟨rfl,rfl⟩

-- spec: fn.accessor.yield
theorem conditional (old : Option Nat) (n : Nat) :
    let x := old.getD n
    emit (before x) (observation x) .receipt [offered,packet true] =
      [(.gives,0,equation (.ref (some x)) (.ref (some x)))] ∧
    (YieldEnd.pipeline update .exclusive [42]).check (returned x []) =
      .ok ⟨x,42,[42]⟩ :=
  ⟨rfl,last _ _ [] _⟩

-- spec: fn.accessor.yield
theorem replaced :
    emit (before 0) (observation 7) .receipt [packet true] = [] ∧
    (YieldEnd.pipeline update .exclusive [42]).check (returned 7 []) = .ok ⟨7,42,[42]⟩ :=
  ⟨rfl,inserted⟩

-- The bound depends on the original length, not on the deferred fact.
-- spec: fn.accessor.yield
theorem front (xs : List Nat) (n : Nat) (bounded : n ≤ xs.length) :
    let length : YieldFacts.Fact := ⟨.gives,0,
      equation (.app (.rigid 3) (.ref ⟨.outer 0,true⟩))
               (.app (.rigid 3) (.ref ⟨.outer 0,false⟩))⟩
    let view : YieldFacts.Fact := ⟨.gives,1,equation (.ref ⟨.slot 0,false⟩)
      (.app (.app (.rigid 4) (.ref ⟨.outer 0,false⟩)) (.rigid n))⟩
    YieldFacts.stage.check [length,view] = .ok ⟨[view],[length]⟩ ∧
    (xs.take n).length = n :=
  ⟨rfl,by simp [bounded]⟩

end Reference.Validity.YieldReads
