import Reference.Validity.IeeeOrder
import Reference.Validity.OrderCases

/-! The comparison reads an IEEE snapshot and uses exactly the same
partial order as a comparison written in a logical expression. -/
namespace Reference.Validity.IeeeMethod
open Reference.Validity.EquivalenceLibrary Structural OrderRelation IeeeOrder

-- spec: gen.std.float types.float.model
def compare : Value → Value → Option Ordering
  | none, _ | _, none => none
  | some x, some y =>
    if rank (some x) < rank (some y) then some .lt
    else if rank (some y) < rank (some x) then some .gt
    else some .eq

-- spec: gen.std.float types.float.model
theorem agrees (a b : Value) : DescribesResult le a b (compare a b) := by
  cases a <;> cases b
  · exact ⟨fun h => h.1 rfl,fun h => h.1 rfl⟩
  · exact ⟨fun h => h.1 rfl,fun h => h.2.1 rfl⟩
  · exact ⟨fun h => h.2.1 rfl,fun h => h.1 rfl⟩
  simp only [compare]
  split
  · simp [DescribesResult,ModelOrder.Describes,le]; omega
  · split <;> simp [DescribesResult,ModelOrder.Describes,le] <;> omega

variable (p : Precision)

-- spec: gen.std.float gen.std types.float.model
def view : View (Bits p) (Bits p) Value :=
  ⟨id,decode p,eq,fun x y => decide (compare (decode p x) (decode p y) = some .eq)⟩

-- spec: gen.std.float gen.std types.float.model
theorem equality : Equality.Needs (view p) .partialEq := by
  refine ⟨IeeeOrder.weak.toPartialLaws,?_⟩
  intro x y
  exact decide_eq_true_iff.trans (directions IeeeOrder.weak (agrees (decode p x) (decode p y))).2.1

-- spec: gen.std.float gen.std
def method : Method (view p) .partialOrd :=
  ⟨le,fun a b => compare (decode p a) (decode p b),equality p,IeeeOrder.weak,fun _ _ => agrees ..⟩

-- spec: gen.std.float logic.eq.equiv gen.std
theorem runtime (x y : Bits p) :
    let a := decode p x
    let b := decode p y
    ((method p).cmp x y = some .lt ↔ truth .lt a b) ∧
    ((view p).eq x y = true ↔ truth .equiv a b) ∧
    ((view p).eq x y = true ↔ (ieee p).rel x y) := by
  intro a b
  have law := directions IeeeOrder.weak (agrees a b)
  have tie : (view p).eq x y = true ↔ eq a b := (equality p).2 x y
  exact ⟨law.1.trans (by simp [truth,LogicalComparison.resolve,LogicalComparison.Evidence.ordering,
    LogicalComparison.holds]),tie.trans (operators a b).1.symm,tie.trans (bits p x y)⟩

-- spec: gen.std.float gen.std
theorem unavailable :
    ¬ Equality.Needs (view p) .eq ∧ ¬ Nonempty (Method (view p) .ord) :=
  ⟨fun h => partial_only.1 h.relation,fun ⟨m⟩ => partial_only.1 m.parent.relation⟩

-- spec: gen.std.float gen.std.ordering
theorem later (a b : Bits .binary64) :
    OrderScan.scan [fun _ => OrderCases.word.cmp 0 1,fun _ => (method .binary64).cmp a b] =
      ⟨some .lt,1⟩ :=
  OrderCases.unreached _

end Reference.Validity.IeeeMethod
