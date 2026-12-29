import Reference.Validity.PartInstall
import Reference.Validity.PartAccess
import Reference.Validity.BundleArray

/-! The length in the type can come from either an array or the
current slice snapshot. No copy, drop or equality operation on A is
assumed. Old and new can carry arbitrary ownership information. -/
namespace Reference.Validity.PartExchange
open PartInstall BundleArray

variable {A : Type} {n : Nat}

-- spec: core.check.element values.element.move mach.assign core.check.replace
def element (i : Fin n) : Location (Snapshot A n) A where
  read s := s.val[i.val]?
  install s v := ⟨s.val.set i.val v,by simp [s.property]⟩
  after s v := by simp [s.property,i.isLt]

-- spec: core.check.element values.element.move core.check.replace
theorem full (s : Snapshot A n) (i : Fin n) :
    (element i).read s = some (s.val[i.val]'(by rw [s.property]; exact i.isLt)) :=
  List.getElem?_eq_getElem _

-- spec: core.check.element values.element.move core.check.replace
theorem changed (s : Snapshot A n) (i : Fin n) (v : A) :
    let t := (element i).install s v
    let x := s.val[i.val]'(by rw [s.property]; exact i.isLt)
    exchange (element i) s v = .ok (t,x) ∧
    (element i).read t = some v ∧ t.val.length = n ∧
    ∀ j : Fin n, i ≠ j → (element j).read t = (element j).read s := by
  intro t x
  refine ⟨(exchanged ..).mpr ⟨full ..,rfl⟩,(element i).after ..,t.property,?_⟩
  intro j ne
  exact List.getElem?_set_ne (fun e => ne (Fin.ext e))

-- spec: core.check.element values.element.move mach.assign core.check.replace elab.element
theorem assignment (s : Snapshot A n) (i : Fin n) (v x : A)
    (hit : (element i).read s = some x) (d : A → Bool) (ok : d x = true)
    (drop : Snapshot A n → A → Except Unit (Snapshot A n)) :
    let t := (element i).install s v
    exchange (element i) s v = .ok (t,x) ∧
    (element i).read t = some v ∧
    ∃ events, assign d ⟨(element i).read s,v⟩ = .ok events ∧
      execute (element i) drop s events = drop t x := by
  obtain ⟨e,h,_,run⟩ := before_drop d (element i) s x v hit ok drop
    (fun a => a.val.length = n) (fun a b _ => ((element i).install a b).property) s.property
  exact ⟨e,h,run⟩

-- spec: values.element.move mach.assign
theorem refused (s : Snapshot A n) (i : Fin n) (v : A) (d : A → Bool)
    (linear : ∀ x, d x = false) :
    assign d ⟨(element i).read s,v⟩ = .error () ∧
    ∃ result, exchange (element i) s v = .ok result := by
  rw [full]
  exact ⟨(PartInstall.linear d _ v (linear _)).1,_,(changed s i v).1⟩

-- spec: core.check.element values.element.move core.check.replace
theorem replaced :
    let s : Snapshot Nat 3 := ⟨[1,2,3],rfl⟩
    let t : Snapshot Nat 3 := ⟨[1,5,3],rfl⟩
    exchange (element ⟨1,by decide⟩) s 5 = .ok (t,2) ∧
    t.val[0]? = some 1 ∧ t.val[1]? = some 5 ∧
    t.val[0]'(by decide) + t.val[1]'(by decide) = 6 :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: values.element.move elab.element
theorem names (x y blank : A) :
    let s : Snapshot A 2 := ⟨[x,y],rfl⟩
    exchange (element ⟨0,by decide⟩) s blank = .ok (⟨[blank,y],rfl⟩,x) ∧
    assign (fun _ => true) ⟨(element ⟨1,by decide⟩).read s,blank⟩ =
      .ok [.install blank,.drop y] ∧
    assign (fun _ => false) ⟨(element ⟨0,by decide⟩).read s,blank⟩ = .error () ∧
    PartAccess.use (.elem false false) .exclusive .move = .error () :=
  ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.PartExchange
