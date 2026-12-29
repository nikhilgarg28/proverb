import Reference.Validity.BundleShape
import Reference.Validity.RestAccess

/-! Resolve all the address-bearing leaves and check every new reservation against its siblings and the earlier context. The same resolved places supply the reservation list and the restoration frame. -/
namespace Reference.Validity.BundleBorrow
open BundleShape LoanErase YieldBase YieldColumns YieldApart
open RestFrame TupleValues

-- spec: values.place.tuple
structure Binding where
  path : SepPath.Place
  home : Address
  authority : Option Loan
  whole : Bool

-- spec: values.place.tuple
structure Env where
  reads : LoanRead.Context
  binding : Nat → Binding
  earlier : List SepPair.Use
  proofs : SepHoles.Solver

variable (e : Env) (m : Loan)

-- spec: values.place.tuple
def Usable (i : Nat) :=
  (e.binding i).whole = true ∧ ∃ a, (e.binding i).authority = some a ∧ Provides a m

-- spec: values.place.tuple
def usable (i : Nat) : Bool :=
  (e.binding i).whole && (e.binding i).authority.any (fun a => can a m)

-- spec: values.place.tuple
theorem rights (i : Nat) : usable e m i = true ↔ Usable e m i := by
  cases h : (e.binding i).authority <;> simp [Usable,usable,h,permission]

-- spec: values.place.tuple
def ports (t : Tree) : View :=
  ⟨(leaves t).map fun i => (m,(e.binding i).path),[]⟩

-- spec: values.place.tuple
def frame (t : Tree) : List (Part Value) :=
  (leaves t).map fun i => ⟨(e.binding i).home,some m,e.reads.atCall i⟩

-- spec: values.place.tuple
def permits (t : Tree) : Except Unit Tree :=
  if (leaves t).all (usable e m) then .ok t else .error ()

-- spec: values.place.tuple
theorem permitted (t u : Tree) :
    permits e m t = .ok u ↔ (∀ i ∈ leaves t, Usable e m i) ∧ t = u := by
  simp only [permits,guard_success,List.all_eq_true,rights,Except.ok.injEq]

-- spec: values.place.tuple
def ready := Stage.ofDecision (permits e m)
  (fun t u => (∀ i ∈ leaves t, Usable e m i) ∧ t = u) (permitted e m)

-- spec: values.place.tuple
def reserve (t : Tree) :=
  (fun _ => t) <$> YieldApart.test e.proofs e.earlier (ports e m t)

-- spec: values.place.tuple
theorem reserved (t u : Tree) : reserve e m t = .ok u ↔
    Separate e.proofs e.earlier (ports e m t) ∧ t = u := by
  simp only [reserve,map_ok,tested]
  exact ⟨fun ⟨_,⟨h,_⟩,b⟩ => ⟨h,b⟩,fun ⟨h,b⟩ => ⟨_,⟨h,rfl⟩,b⟩⟩

-- spec: values.place.tuple
def reservations := Stage.ofDecision (reserve e m)
  (fun t u => Separate e.proofs e.earlier (ports e m t) ∧ t = u) (reserved e m)

-- spec: values.place.tuple
def runtime : Stage LoanCheck.Answer Tree Unit where
  check r := .ok (erase r.core.parts)
  valid r := Projects r.core.parts
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,erased]
  errors _ _ := by simp

-- spec: values.place.tuple
def stage (xs : LoanShape.Rows) :=
  (((typing e.reads (mode m) xs).thenDo runtime).thenDo (ready e m)).thenDo (reservations e m)

-- spec: values.place.tuple
def Lends (xs : LoanShape.Rows) (s : LoanShape.Source) (t : Tree) :=
  (∃ g r, LoanSource.Valid (mode m) xs s g ∧ LoanCheck.Checked e.reads [] xs g r) ∧
  (∀ i ∈ leaves t, Usable e m i) ∧ Separate e.proofs e.earlier (ports e m t) ∧ t = original s

-- spec: values.place.tuple
theorem accepted (xs : LoanShape.Rows) (s : LoanShape.Source) (t : Tree) :
    (stage e m xs).check s = .ok t ↔ Lends e m xs s t := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨_,⟨_,⟨_,⟨_,a,b⟩,p⟩,h,rfl⟩,c,rfl⟩
    exact ⟨⟨_,_,a,b⟩,h,c,((erased ..).mpr p).symm.trans
      ((retained b).trans (supplied a.2.2))⟩
  · rintro ⟨⟨_,_,a,b⟩,h,c,rfl⟩
    exact ⟨_,⟨_,⟨_,⟨_,a,b⟩,(erased ..).mp
      ((retained b).trans (supplied a.2.2))⟩,h,rfl⟩,c,rfl⟩

end Reference.Validity.BundleBorrow
