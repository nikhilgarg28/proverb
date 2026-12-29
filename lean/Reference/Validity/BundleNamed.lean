import Reference.Validity.BundleAlias
import Reference.Validity.BundleWhole
import Reference.Validity.RestAccess

/-! A named path or accessor gets one reservation, a fixed mode and a lexical owner. The body cannot change which place the binding denotes. A normal end and a transfer have different effects on the reservation. -/
namespace Reference.Validity.BundleNamed
open BundleAlias BundleIndex BundleExtent BundleExit YieldBase

-- spec: core.check.alias values.alias.extent
structure Name where
  key : Nat
  block : Nat
  mode : Loan
  target : Target

-- spec: core.check.alias values.alias.extent
def holds (n : Name) (scopePath : List Event) :=
  schedule n.key (.block n.block) scopePath

-- spec: core.check.alias values.alias.extent
def create (e : Env) (key block : Nat) (m : Loan) (s : Source) : Name :=
  ⟨key,block,m,resolve e s⟩

-- spec: core.check.alias values.alias.extent
def Bound (e : Env) (key block : Nat) (m : Loan) (s : Source) (n : Name) :=
  n.key = key ∧ n.block = block ∧ n.mode = m ∧ Resolves e s n.target

-- spec: core.check.alias values.alias.extent
theorem created (e : Env) (key block : Nat) (m : Loan) (s : Source) (n : Name) :
    create e key block m s = n ↔ Bound e key block m s n := by
  cases n
  simp [create,Bound,← resolved,eq_comm]

-- spec: core.check.alias values.alias.extent
def stage (e : Env) (key block : Nat) (m : Loan) : Stage Source Name Unit where
  valid := Bound e key block m
  check s := .ok (create e key block m s)
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,created]
  errors _ _ := by simp

-- spec: core.check.alias values.alias.extent
theorem scope (a : Bound e k b m s n) (es : List Event) (q : Plan) :
    holds n es = q ↔ Correct k (.block b) es q := by
  rw [holds,a.1,a.2.1,planned]

-- spec: core.check.alias values.alias.extent
theorem call (e : Env) (k b : Nat) (m : Loan) :
    (stage e k b m).check (.call k) = .ok ⟨k,b,m,⟨.call k,[]⟩⟩ := rfl

-- spec: core.check.alias values.alias.extent
theorem through_last (a : Bound e k b m s n) (pre : List Event) (stay : Stays (.block b) pre)
    (tail : List Event) :
    holds n (pre ++ .endOf (.block b) :: tail) =
      ⟨⟨pre,some (.endOf (.block b)),tail⟩,.release⟩ :=
  (scope a ..).mpr ⟨⟨stay,rfl,rfl⟩,by simp [Ends,Needed]⟩

-- spec: core.check.alias values.alias.extent
theorem exit (a : Bound e k b m s n) (pre : List Event) (stay : Stays (.block b) pre)
    (why : Jump) (crossed : Scope.block b ∈ scopes) (tail : List Event) :
    holds n (pre ++ .jump why scopes :: tail) =
      ⟨⟨pre,some (.jump why scopes),tail⟩,.release⟩ :=
  (scope a ..).mpr ((Stage.accepts ..).mp (early k _ pre tail stay why crossed))

-- spec: core.check.alias values.alias.extent
theorem handoff (a : Bound e k b m s n) (pre : List Event) (stay : Stays (.block b) pre)
    (deps : List Nat) :
    holds n (pre ++ [.returning deps]) =
      ⟨⟨pre,some (.returning deps),[]⟩,if deps.contains k then .transfer else .release⟩ :=
  (scope a ..).mpr ((Stage.accepts ..).mp (returned k _ pre stay deps))

-- spec: core.check.alias values.alias.extent
theorem index (n : Name) (a : Bound e k b m (.elem p i) n) :
    n.target.held = .path p.root (freeze e p.path ++ [.elem ⟨i,e i⟩]) := by
  rw [← (resolved ..).mpr a.2.2.2]
  exact (indexed e p i (fun _ => 0)).1

end Reference.Validity.BundleNamed
