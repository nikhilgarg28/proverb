import Reference.Validity.SealField
import Reference.Validity.LinearHome
import Reference.Validity.DropTransfer

/-! At a fixed nominal constructor and ordinary type instantiation
the logical arguments determine identity. The ordered logical fields
supply the state. The field values are the already typed operands of
an ordinary struct. Only the linear obligation of the whole value
is derived here. Fields retain their own obligations separately. -/
namespace Reference.Validity.SealValue
open SealLayout LinearHome

-- spec: perm.struct
structure Value where
  indices : List Nat
  fields : List Nat

-- spec: perm.struct
structure Model where
  identity : List Nat
  state : List Nat
  linear : Bool

-- spec: perm.struct
def state : List Field → List Nat → List Nat
  | f :: fs, x :: xs =>
    if f.part = .state then x :: state fs xs else state fs xs
  | _,_ => []

-- spec: perm.struct
inductive Reads : List Field → List Nat → List Nat → Prop where
  | done : Reads [] [] []
  | logical {f : Field} : f.part = Part.state → Reads fs xs ys → Reads (f :: fs) (x :: xs) (x :: ys)
  | other {f : Field} : f.part ≠ Part.state → Reads fs xs ys → Reads (f :: fs) (x :: xs) ys

-- spec: perm.struct
theorem reads (fs : List Field) (xs ys : List Nat) :
    Reads fs xs ys ↔ fs.length = xs.length ∧ state fs xs = ys := by
  constructor
  · intro h
    induction h with
    | done => exact ⟨rfl,rfl⟩
    | logical h _ ih | other h _ ih => simp [state,h,ih.1,ih.2]
  · rintro ⟨size,rfl⟩
    induction fs generalizing xs with
    | nil => cases xs <;> first | exact .done | cases size
    | cons f fs ih =>
      cases xs with
      | nil => cases size
      | cons x xs =>
        have h := ih xs (Nat.succ.inj size)
        rw [state]
        split
        · exact .logical (by assumption) h
        · exact .other (by assumption) h

variable (s : Schema)

-- spec: perm.struct
def Valid (v : Value) (m : Model) :=
  v.indices = m.identity ∧ Reads s.fields v.fields m.state ∧ m.linear = !s.discard

-- spec: perm.struct
def view (v : Value) : Except Unit Model :=
  if s.fields.length = v.fields.length then
    .ok ⟨v.indices,state s.fields v.fields,!s.discard⟩
  else .error ()

-- spec: perm.struct
theorem viewed (v : Value) (m : Model) : view s v = .ok m ↔ Valid s v m := by
  cases m
  simp only [view,guard_success,Except.ok.injEq,Model.mk.injEq,Valid,reads]
  exact ⟨fun ⟨n,x,y,z⟩ => ⟨x,⟨n,y⟩,z.symm⟩,fun ⟨x,⟨n,y⟩,z⟩ => ⟨n,x,y,z.symm⟩⟩

-- spec: perm.struct
def stage := Stage.ofDecision (view s) (Valid s) (viewed s)

-- spec: perm.struct
theorem identity (x y : Value) (a b : Model) (l : Valid s x a) (r : Valid s y b) :
    a.identity = b.identity ↔ x.indices = y.indices := by rw [l.1,r.1]

-- spec: perm.struct
def obligation (m : Model) (n : Nat) : Parent :=
  if m.linear then some (.linear,n) else none

-- spec: perm.struct
theorem duty (h : Valid s x m) (n : Nat) :
    obligation m n = some (.linear,n) ↔ s.discard = false := by simp [obligation,h.2.2]

-- spec: perm.struct
theorem transfer (h : Valid s x m) (linear : s.discard = false) (n : Nat)
    (fs : List (Nat × List Token)) :
    let p : Place Nat := .whole ⟨obligation m n,fs⟩
    Token.duty .linear n ∈ held p ∧
    DropTransfer.deliver p .endLocal = .error () ∧
    DropTransfer.deliver p .implicitDrop = .error () ∧
    ∀ out, move p = .ok out →
      held p = held (.whole out.2) ∧ held out.1 = [] ∧ move out.1 = .error () := by
  dsimp only
  rw [(duty s h n).mpr linear]
  exact ⟨.head _,rfl,rfl,fun _ ok => once _ _ ok⟩

end Reference.Validity.SealValue
