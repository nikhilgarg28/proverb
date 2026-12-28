import Reference.Validity.ScopeTupleMode
import Reference.Validity.ScopeTupleLoans
import Reference.Validity.EntryCases

/-! Concrete paths for the resolved programs. Encoding a path reserves zero for the root and records each child index as the exponent of two in a positive number, so arbitrary depth has no collision. -/
namespace Reference.Validity.ScopeTupleCases
open ScopeTupleTree ScopeTupleCall EntryCases

-- spec: gen.scope.tuple core.check.enter.tuple
def mark : Nat → Nat → Nat
  | 0,k => k+k+1
  | n+1,k => mark n k + mark n k

-- spec: gen.scope.tuple core.check.enter.tuple
theorem positive (i k : Nat) : 0 < mark i k := by
  induction i with
  | zero => rw [mark]; omega
  | succ _ ih => rw [mark]; omega

-- spec: gen.scope.tuple core.check.enter.tuple
theorem clear (h : mark i k = mark j l) : i = j ∧ k = l := by
  have cancel {a b : Nat} (eq : a+a = b+b) : a = b :=
    Nat.mul_left_cancel (n := 2) (by decide) (by rw [Nat.two_mul,Nat.two_mul,eq])
  have diff (a b : Nat) : a+a+1 ≠ b+b := by
    intro same
    have rem := congrArg (fun n => n % 2) same
    change (a+a+1) % 2 = (b+b) % 2 at rem
    rw [← Nat.two_mul,← Nat.two_mul, Nat.add_mod,Nat.mul_mod_right,Nat.mul_mod_right] at rem
    cases rem
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,cancel (Nat.succ.inj h)⟩
    | succ j => exact (diff k (mark j l) h).elim
  | succ i ih =>
    cases j with
    | zero => exact (diff l (mark i k) h.symm).elim
    | succ j =>
      simp only [mark] at h
      obtain ⟨rfl,rfl⟩ := ih (j := j) (cancel h)
      exact ⟨rfl,rfl⟩

-- spec: gen.scope.tuple core.check.enter.tuple
def name : List Nat → Nat
  | [] => 0
  | i :: ns => mark i (name ns)

-- spec: gen.scope.tuple core.check.enter.tuple
theorem distinct (xs ys : List Nat) (h : name xs = name ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y tail => exact False.elim (Nat.ne_of_lt (positive y (name tail)) h)
  | cons x rest ih =>
    cases ys with
    | nil => exact False.elim (Nat.ne_of_lt (positive x (name rest)) h.symm)
    | cons y tail =>
      obtain ⟨rfl,e⟩ := clear (show mark x (name rest) = mark y (name tail) from h)
      rw [ih tail e]

-- spec: gen.scope.tuple core.check.enter.tuple
def table : ScopeTupleDerive.Table
  | 4 => some ⟨0,counter⟩
  | 6 => some ⟨1,read⟩
  | _ => none

-- spec: gen.scope.tuple core.check.enter.tuple
def context : Context := ⟨{env with held := fun _ _ => 42},table,⟨9,[.field 4]⟩,name,distinct,fun _ => ctx⟩

-- spec: gen.scope.tuple core.check.enter.tuple
def cell (n v : Nat) : Cell :=
  let r := {own.self with name := n}
  ⟨4,{start with pin := {own with self := r}, result := v,names := [v+1,v+2,v+3]},
    {stop with self := r, payment := ⟨some ⟨42,n⟩,.move⟩}⟩

-- spec: gen.scope.tuple core.check.enter.tuple
def pair : List (Tree Cell) := [.leaf (cell 1 20),.leaf (cell 2 30)]
-- spec: gen.scope.tuple core.check.enter.tuple
def triple : List (Tree Cell) :=
  [.leaf (cell 1 20),.tuple [.leaf (cell 6 30),.leaf (cell 10 40)]]

-- spec: gen.scope.tuple core.check.enter.tuple
def summary (ts : List (Tree Cell)) : Except Unit (List SepPath.Path × List Nat × List Nat × List Nat) := do
  let o : ScopeTupleProgram.Output ← ScopeTupleProgram.compile context ts
  return (o.calls.before.map (fun x => x.1.path), o.calls.after.map (fun x => x.2.self.name),
    leaves o.bindings.values, leaves o.bindings.held)

-- spec: gen.scope.tuple core.check.enter.tuple
theorem two :
    summary pair = .ok ([[.field 4,.field 0],[.field 4,.field 1]],[2,1],[20,30],[42,42]) := by
  simp only [summary,pair,ScopeTupleProgram.compile,permits,ScopeTupleLocate.walk,
    List.map_cons,List.map_nil,ScopeTupleResults.bind,project]
  change Except.ok (ε := Unit) (_,_,leaves (.tuple [.leaf 20,.leaf 30]),
    leaves (.tuple [.leaf 42,.leaf 42])) = _
  simp only [leaves,List.map_cons,List.map_nil]
  rfl

-- spec: gen.scope.tuple core.check.enter.tuple
theorem nested :
    summary triple = .ok ([[.field 4,.field 0],[.field 4,.field 1,.field 0],
      [.field 4,.field 1,.field 1]],[10,6,1],[20,30,40],[42,42,42]) := by
  simp only [summary,triple,ScopeTupleProgram.compile,permits,ScopeTupleLocate.walk,
    List.map_cons,List.map_nil,ScopeTupleResults.bind,project]
  change Except.ok (ε := Unit) (_,_,leaves (.tuple [.leaf 20,.tuple [.leaf 30,.leaf 40]]),
    leaves (.tuple [.leaf 42,.tuple [.leaf 42,.leaf 42]])) = _
  simp only [leaves,List.map_cons,List.map_nil]
  rfl

-- spec: gen.scope.tuple core.check.enter.tuple
theorem arity :
    summary [] = .error () ∧ summary [.leaf (cell 1 20)] = .error () ∧
    summary [.leaf (cell 1 20),.tuple [.leaf (cell 6 30)]] = .error () := by
  simp only [summary,ScopeTupleProgram.compile,permits,ScopeTupleLocate.walk,
    List.map_cons,List.map_nil,ScopeTupleResults.bind,project]
  exact ⟨rfl,rfl,rfl⟩

-- spec: gen.scope.tuple core.check.enter.tuple
theorem reversed :
    summary [.leaf (cell 2 20),.leaf (cell 1 30)] = .error () := by
  simp only [summary,ScopeTupleProgram.compile,permits,ScopeTupleLocate.walk,
    List.map_cons,List.map_nil,ScopeTupleResults.bind,project]
  rfl

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem lost :
    let b := cell 2 30
    summary [.leaf (cell 1 20),.leaf {b with stop := {b.stop with payment := ⟨none,.move⟩}}] =
      .error () := by
  simp only [summary,ScopeTupleProgram.compile,permits,ScopeTupleLocate.walk,
    List.map_cons,List.map_nil,ScopeTupleResults.bind,project]
  rfl

end Reference.Validity.ScopeTupleCases
