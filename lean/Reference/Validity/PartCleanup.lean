import Reference.Validity.PartInstall
import Reference.Validity.CleanupRun

/-! Compose the storage transition with ordered cleanup. The place
and right operand have already been evaluated. The store includes
the proof context at the destructor site. An unsuccessful validation
is not a runtime store transition. -/
namespace Reference.Validity.PartCleanup
open ScopeEnd FieldCleanup CleanupRun

-- spec: mach.assign values.open.assign
structure Place (S V : Type) where
  old : S → Tree V
  write : S → V → S
  duty : Duty
  installed : ∀ s v, old (write s v) = .whole duty v

variable {S V : Type} (p : Place S V) (c : Calls V S)

-- spec: mach.assign values.open.assign core.check.replace
def location : PartInstall.Location S V where
  read s := match p.old s with
    | .whole _ v => some v
    | _ => none
  install := p.write
  after s v := by rw [p.installed]

-- spec: mach.assign values.open.assign values.drop.call
def update (s : S) (v : V) : Except Unit (List (Site V) × S) :=
  ((pipeline c (p.write s v)).check (p.old s)).mapError (fun _ => ())

-- spec: mach.assign values.open.assign values.drop.call
def Valid (s : S) (v : V) (out : List (Site V) × S) :=
  Plan (p.old s) out.1 ∧ Run c out.1 (p.write s v) out.2

-- spec: mach.assign values.open.assign values.drop.call
theorem updated (s : S) (v : V) (out : List (Site V) × S) :
    update p c s v = .ok out ↔ Valid p c s v out := by
  unfold update Valid
  rw [← elaborated]
  cases (pipeline c (p.write s v)).check (p.old s) <;> simp [Except.mapError]

-- spec: mach.assign values.open.assign values.drop.call
def stage (s : S) : Stage V (List (Site V) × S) Unit :=
  Stage.ofDecision (update p c s) (Valid p c s) (updated p c s)

-- spec: mach.assign values.open.assign core.check.replace values.drop.call
theorem replace (s : S) (x v : V) (d : Duty) (h : p.old s = .whole d x)
    (out : List (Site V) × S) :
    update p c s v = .ok out ↔
    ∃ t, PartInstall.exchange (location p) s v = .ok (t,x) ∧
      p.old t = .whole p.duty v ∧ Plan (.whole d x) out.1 ∧ Run c out.1 t out.2 := by
  have hit : (location p).read s = some x := by simp [location,h]
  rw [updated,Valid,h]
  constructor
  · exact fun e => ⟨_,(PartInstall.exchanged ..).mpr ⟨hit,rfl⟩,p.installed ..,e⟩
  · rintro ⟨t,ex,_,plan,run⟩
    obtain ⟨_,rfl⟩ := (PartInstall.exchanged ..).mp ex
    exact ⟨plan,run⟩

-- spec: mach.assign values.open.assign values.drop.call
theorem fill (s : S) (v : V) (h : p.old s = .moved) :
    update p c s v = .ok ([],p.write s v) := by
  rw [updated,Valid,h]
  exact ⟨.moved,.nil⟩

-- spec: mach.assign values.open.assign values.drop.call
theorem denied (s : S) (v : V) (no : plan (p.old s) = none) :
    update p c s v = .error () := by
  cases e : update p c s v with
  | error u => cases u; rfl
  | ok out =>
    have plan := (planned ..).mpr ((updated ..).mp e).1
    rw [no] at plan
    cases plan

-- spec: mach.assign values.open.assign
theorem linear (s : S) (v x : V) (h : p.old s = .whole .linear x) :
    update p c s v = .error () := denied p c s v (by rw [h,plan])

-- spec: mach.assign values.open.assign values.drop.call
theorem destructor (s : S) (v x : V) (h : p.old s = .whole .own x) (t : S) :
    update p c s v = .ok ([.own x],t) ↔ (c.written x).valid (p.write s v) t := by
  rw [updated,Valid,h]
  constructor
  · rintro ⟨_,r⟩
    cases r with
    | own ok rest => cases rest; exact ok
  · exact fun ok => ⟨.written,.own ok .nil⟩

-- spec: mach.assign values.open.assign values.drop.call
theorem missing (s : S) (v x : V) (h : p.old s = .whole .own x)
    (no : (c.written x).rejects (p.write s v) ()) :
    update p c s v = .error () := by
  cases e : update p c s v with
  | error u => cases u; rfl
  | ok out =>
    obtain ⟨w,r⟩ := (updated ..).mp e
    rw [h] at w
    rcases out with ⟨xs,t⟩
    have eq := (planned ..).mpr w
    simp only [plan,Option.some.injEq] at eq
    subst xs
    have ok := (destructor p c s v x h t).mp e
    have yes := ((c.written x).accepts ..).mpr ok
    rw [((c.written x).errors ..).mpr no] at yes
    cases yes

-- spec: mach.assign values.open.assign values.drop.call
theorem open_doc (p : Place S Nat) (c : Calls Nat S) (s t : S) (v token pages : Nat)
    (h : p.old s = .opened .supplied none List.sum
      [.moved,.whole .own token,.whole .plain pages]) :
    update p c s v = .ok ([.own token,.plain pages],t) ↔
      (c.written token).valid (p.write s v) t := by
  rw [updated,Valid,h]
  constructor
  · rintro ⟨_,r⟩
    cases r with
    | own ok rest =>
      cases rest with
      | plain tail => cases tail; exact ok
  · intro ok
    exact ⟨(planned ..).mp (by simp [plan,free,FieldVisits.gather]),.own ok (.plain .nil)⟩

-- spec: mach.assign values.open.assign values.drop.call
theorem open_file (p : Place S Nat) (c : Calls Nat S) (s : S) (v fd : Nat)
    (h : p.old s = .opened .own none List.sum [.moved,.whole .plain fd]) :
    update p c s v = .error () := denied p c s v (by simp [h,plan,free,ImplicitPack.pack,FieldVisits.gather])

-- spec: mach.assign values.open.assign values.drop.call
theorem supplied (s : S) (v x : V) (h : p.old s = .whole .supplied x) (t : S) :
    update p c s v = .ok ([.supplied x],t) ↔ (c.supplied x).valid (p.write s v) t := by
  rw [updated,Valid,h]
  constructor
  · rintro ⟨_,r⟩
    cases r with
    | supplied ok rest => cases rest; exact ok
  · exact fun ok => ⟨.supplied,.supplied ok .nil⟩

-- spec: mach.assign values.open.assign values.drop.call
theorem plain (s : S) (v x : V) (h : p.old s = .whole .plain x) :
    update p c s v = .ok ([.plain x],p.write s v) := by
  rw [updated,Valid,h]
  exact ⟨.trivial,.plain .nil⟩

/-- Instantiate the prior write authorization at any framed stake.
The before and after predicates can mean different books entries.
Their common argument is the untouched rest. -/
-- spec: mach.assign core.check.replace values.drop.call
theorem framed {R : Type} (s : S) (v x : V) (h : p.old s = .whole .own x)
    (before after : R → S → Prop)
    (write : ∀ r s, before r s → after r (p.write s v)) (r : R) (ok : before r s) :
    ∃ t, PartInstall.exchange (location p) s v = .ok (t,x) ∧
      p.old t = .whole p.duty v ∧ after r t ∧
      ∀ u, update p c s v = .ok ([.own x],u) ↔ (c.written x).valid t u := by
  have hit : (location p).read s = some x := by simp [location,h]
  exact ⟨p.write s v,(PartInstall.exchanged ..).mpr ⟨hit,rfl⟩,p.installed ..,
    write r s ok,destructor p c s v x h⟩

end Reference.Validity.PartCleanup
