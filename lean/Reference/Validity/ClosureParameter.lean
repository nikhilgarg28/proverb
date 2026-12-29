import Reference.Validity.ModeInvocation

/-! Conversion to a closure parameter or a function pointer after
ordinary callable and capture checks. A loan carries the source
argument and its position in the closure's list, including empty
entries. A function pointer has no channel to carry any such loan. -/
namespace Reference.Validity.ClosureParameter
open BorrowPaths BorrowSource
open UnitOperand (Need)

-- spec: fn.closure.needs.lent
inductive Target where
  | closure (declared : List Need)
  | pointer

-- spec: fn.closure.needs.lent gen.trait.perm.modes
structure Loan where
  argument : Nat
  index : Nat
  header : Header

-- spec: fn.closure.needs.lent
inductive Extracts (a : Nat) : Nat → List Need → List Loan → Prop where
  | nil : Extracts a i [] []
  | read : Extracts a (i+1) xs ls →
      Extracts a i (⟨t,.read⟩ :: xs) (⟨a,i,.shared,t⟩ :: ls)
  | write : Extracts a (i+1) xs ls →
      Extracts a i (⟨t,.write⟩ :: xs) (⟨a,i,.exclusive,t⟩ :: ls)

-- spec: fn.closure.needs.lent
def extract (a : Nat) : Nat → List Need → Except Unit (List Loan)
  | _,[] => .ok []
  | _,⟨_,.take⟩ :: _ => .error ()
  | i,⟨t,.read⟩ :: xs => (extract a (i+1) xs).map (⟨a,i,.shared,t⟩ :: ·)
  | i,⟨t,.write⟩ :: xs => (extract a (i+1) xs).map (⟨a,i,.exclusive,t⟩ :: ·)

-- spec: fn.closure.needs.lent
theorem extracted (a i : Nat) (xs : List Need) (ls : List Loan) :
    extract a i xs = .ok ls ↔ Extracts a i xs ls := by
  constructor
  · induction xs generalizing i ls with
    | nil => intro h; cases h; exact .nil
    | cons n xs ih =>
      rcases n with ⟨t,_|_|_⟩ <;> rw [extract] <;> try (intro h; cases h; done)
      all_goals
        cases h : extract a (i+1) xs <;> intro eq <;> cases eq
        constructor; exact ih _ _ h
  · intro h; induction h with
    | nil => rfl
    | read _ ih | write _ ih => rw [extract,ih]; rfl

-- spec: fn.closure.needs.lent gen.trait.perm.modes
theorem origin (ok : Extracts a i xs ls) (m : l ∈ ls) :
    l.argument = a ∧ ∃ j : Nat, l.index = i+j ∧
      xs[j]? = some ⟨l.header.2,UnitOperand.mode l.header.1⟩ := by
  induction ok with
  | nil => cases m
  | read _ ih | write _ ih =>
    rcases List.mem_cons.mp m with rfl | tail
    · exact ⟨rfl,0,rfl,rfl⟩
    · obtain ⟨h,j,k,atJ⟩ := ih tail
      exact ⟨h,j+1,by omega,atJ⟩

-- spec: fn.closure.needs.lent
theorem refuses (h : n ∈ xs) (byVal : n.mode = .take) (a i : Nat) :
    extract a i xs = .error () := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · rcases n with ⟨t,_|_|_⟩ <;> first | rfl | cases byVal
    · rcases x with ⟨_,_|_|_⟩ <;> simp [extract,ih mem,Except.map]

-- spec: fn.closure.needs.lent
structure Input where
  argument : Nat
  target : Target
  actual : List Need

-- spec: fn.closure.needs.lent
inductive Accepts : Input → List Loan → Prop where
  | closure : Extracts a 0 xs ls → Accepts ⟨a,.closure [],xs⟩ ls
  | pointer : Accepts ⟨a,.pointer,[]⟩ []

-- spec: fn.closure.needs.lent
def check : Input → Except Unit (List Loan)
  | ⟨a,.closure [],xs⟩ => extract a 0 xs
  | ⟨_,.pointer,[]⟩ => .ok []
  | _ => .error ()

-- spec: fn.closure.needs.lent
theorem checked (x : Input) (ls : List Loan) : check x = .ok ls ↔ Accepts x ls := by
  constructor
  · rcases x with ⟨a,ys|_,xs⟩
    · cases ys with
      | nil => exact fun h => .closure ((extracted ..).mp h)
      | cons => intro e; cases e
    · cases xs <;> intro e <;> cases e; exact .pointer
  · intro h; cases h with
    | closure e => exact (extracted ..).mpr e
    | pointer => rfl

-- spec: fn.closure.needs.lent
def stage := Stage.ofDecision check Accepts checked

-- spec: fn.closure.needs.lent
theorem pointer (a : Nat) (x : Need) (xs : List Need) :
    check ⟨a,.pointer,x::xs⟩ = .error () := rfl

-- spec: fn.closure.needs.lent
theorem no_contract (a : Nat) (x : Need) (ys xs : List Need) :
    check ⟨a,.closure (x::ys),xs⟩ = .error () := rfl

-- spec: fn.closure.needs.lent
def collect (xs : List Input) := (xs.mapM check).map List.flatten

-- spec: fn.closure.needs.lent
def Collected (xs : List Input) (ls : List Loan) :=
  ∃ groups, Align Accepts xs groups ∧ groups.flatten = ls

-- spec: fn.closure.needs.lent
theorem collected (xs : List Input) (ls : List Loan) :
    collect xs = .ok ls ↔ Collected xs ls := by
  simp only [collect,Collected,← aligned checked]
  cases xs.mapM check <;> simp [Except.map]

-- spec: fn.closure.needs.lent
def arguments := Stage.ofDecision collect Collected collected

-- spec: fn.closure.needs.lent gen.trait.perm.modes
theorem locate (ok : Collected xs ls) (m : l ∈ ls) :
    ∃ x ∈ xs, x.argument = l.argument ∧ x.target = .closure [] ∧
      x.actual[l.index]? = some ⟨l.header.2,UnitOperand.mode l.header.1⟩ := by
  obtain ⟨gs,h,rfl⟩ := ok
  obtain ⟨g,inside,mem⟩ := List.mem_flatten.mp m
  obtain ⟨x,mx,acc⟩ := BorrowSafety.prior h inside
  refine ⟨x,mx,?_⟩
  cases acc with
  | pointer => cases mem
  | closure formed =>
    obtain ⟨a,j,i,r⟩ := origin formed mem
    exact ⟨a.symm,rfl,by simpa [i] using r⟩

end Reference.Validity.ClosureParameter
