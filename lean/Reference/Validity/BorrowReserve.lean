import Reference.Validity.BorrowWritten
import Reference.Validity.BorrowSafety

/-! Explicit components reserve all their ordinary places before
lookup. Within one component the premise is a checked borrow, including
the internal exception for Merged. Across components no such exception
is available. Place IDs in the scope resolve to ordinary Core paths. -/
namespace Reference.Validity.BorrowReserve
open BorrowWritten BorrowSearch BorrowSource BorrowSequence BorrowCall MergedPlace
open UnitOperand (Borrow)

-- spec: perm.tuple.parts
def Free (k : Borrow) (p : Path) (b : Operand) :=
  ∀ q ∈ b.places, (k = .shared ∧ b.header.1 = .shared) ∨ DisjointPaths p q

-- spec: perm.tuple.parts
def free (k : Borrow) (p : Path) (b : Operand) : Bool :=
  b.places.all fun q => (k == .shared && b.header.1 == .shared) || separate p q

-- spec: perm.tuple.parts
theorem free_iff (k : Borrow) (p : Path) (b : Operand) :
    free k p b = true ↔ Free k p b := by
  simp only [Free,free,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,separated]

-- spec: perm.tuple.parts
def Apart (a b : Operand) := ∀ p ∈ a.places, Free a.header.1 p b

-- spec: perm.tuple.parts
def check : List Operand → Bool
  | [] => true
  | a :: bs =>
    a.places.all (fun p => bs.all (free a.header.1 p)) && check bs

-- spec: perm.tuple.parts
theorem checked (xs : List Operand) : check xs = true ↔ xs.Pairwise Apart := by
  induction xs with
  | nil => exact iff_of_true rfl .nil
  | cons a bs ih =>
    rw [check,Bool.and_eq_true,ih,List.pairwise_cons]
    simp only [List.all_eq_true,free_iff,Apart]
    exact and_congr ⟨fun h b m p n => h p n b m,fun h p n b m => h b m p n⟩ Iff.rfl

-- spec: perm.tuple.parts
structure Reservations where
  locations : Nat → Path
  operands : List Operand

-- spec: perm.tuple.parts
def Clear (rs : Reservations) (k : Borrow) (x : Nat) :=
  ∀ b ∈ rs.operands, Free k (rs.locations x) b

-- spec: perm.tuple.parts fn.contract.find.choice
def reserve (rs : Reservations) (s : Shelf) : Shelf :=
  ⟨s.recent, fun k x => s.available k x && rs.operands.all (free k (rs.locations x.place))⟩

-- spec: perm.tuple.parts fn.contract.find.choice
def protect (rs : Reservations) (c : Context) : Context :=
  ⟨reserve rs c.ordinary,c.recent,fun m => (c.sides m).map (reserve rs)⟩

-- spec: perm.tuple.parts fn.contract.find.choice
theorem prior (h : Scans (reserve rs s) before ns scannedSlots) (m : b ∈ used scannedSlots) :
    Clear rs b.need.kind b.place := by
  induction h with
  | empty => cases m
  | later _ _ ih => exact ih m
  | found ok _ ih =>
    rcases List.mem_cons.mp m with rfl | tail
    · obtain ⟨⟨x,_,rfl,_,yes⟩,_⟩ := taken_part ok
      simp only [reserve,Bool.and_eq_true,List.all_eq_true,free_iff] at yes
      exact yes.2
    · exact ih tail

-- spec: perm.tuple.parts
def place : Site → Nat
  | .ordinary p | .projection _ _ p => p

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
theorem protected_call (ok : (call (protect rs c)).check ns = .ok xs) (mem : x ∈ xs) :
    Clear rs x.1.kind (place x.2) := by
  obtain ⟨_,⟨_,scan,r⟩,steps⟩ := (BorrowCall.checked ..).mp ok
  have origin := BorrowSafety.originates r steps mem
  rcases x with ⟨n,p|⟨m,i,p⟩⟩
  · exact prior scan origin
  · obtain ⟨_,bs,⟨_,_,first⟩,usedHere⟩ := origin
    obtain ⟨⟨s,atSide,all⟩,_⟩ := BorrowDispatch.received first
    have here := List.mem_of_getElem? atSide
    obtain ⟨source,_,eq⟩ := List.mem_map.mp here
    subst s
    have usedNow : Binding.mk n p ∈ used (bs.map filled) := by rw [retained]; exact usedHere
    exact prior all usedNow

end Reference.Validity.BorrowReserve
