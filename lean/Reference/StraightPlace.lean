import Reference.StraightSafety

/-! Ownership accounting for one place. The siblings of a selected field
need not be initialized. Their identities stay outside the selected value. -/
namespace Reference.Straight
open Proverb.CoreSpec Owned

/-- The same accounting works for named fields and numbered blocks. -/
def storedIds {ι : Type} : List (ι × Stored) → List Identity
  | [] => []
  | (_,v)::vs => v.ids ++ storedIds vs

theorem fieldIds_eq (fs : List (String × Stored)) : storedIds fs = fieldIds fs := by
  induction fs with
  | nil => rfl
  | cons h _ ih => cases h; simp [storedIds,fieldIds,ih]

section
variable {ι : Type} [BEq ι] [LawfulBEq ι]

def updateEntry {α} (fs : List (ι × α)) (f : ι) (v : α) : List (ι × α) :=
  fs.map fun (k,x) => (k, if k == f then v else x)

theorem unchanged {α} (fs : List (ι × α)) (f : ι) (v : α)
    (absent : f ∉ fs.map Prod.fst) : updateEntry fs f v = fs := by
  induction fs with
  | nil => rfl
  | cons h fs ih =>
    obtain ⟨k,x⟩ := h
    simp at absent
    simp [updateEntry, Ne.symm absent.1] at ih ⊢
    exact ih absent.2

theorem splitEntry {fs : List (ι × Stored)} {f : ι} {v : Stored}
    (unique : (fs.map Prod.fst).Nodup) (found : fs.lookup f = some v) :
    updateEntry fs f v = fs ∧ ∃ outside, ∀ x,
      (storedIds (updateEntry fs f x)).Perm (outside ++ x.ids) := by
  induction fs with
  | nil => contradiction
  | cons h fs ih =>
    obtain ⟨k,y⟩ := h
    simp only [List.map_cons, List.nodup_cons] at unique
    classical
    by_cases same : f = k
    · subst k
      simp at found
      subst y
      have update (x : Stored) : updateEntry ((f,v)::fs) f x = (f,x)::fs := by
        have h := unchanged fs f x unique.1
        simp [updateEntry] at h ⊢
        exact h
      refine ⟨update _,storedIds fs,fun x => ?_⟩
      rw [update, storedIds]
      exact List.perm_append_comm
    · have ne : (f == k) = false := by simp [same]
      simp [List.lookup, ne] at found
      obtain ⟨back,others,split⟩ := ih unique.2 found
      have update (x : Stored) :
          updateEntry ((k,y)::fs) f x = (k,y)::updateEntry fs f x := by
        simp [updateEntry, Ne.symm same]
      refine ⟨by rw [update,back],y.ids ++ others, fun x => ?_⟩
      rw [update,storedIds,List.append_assoc]
      exact (split x).append_left _

end

/-- Replacing the selected value affects only its identities. The
operation law covers both read and write, including tombstone creation. -/
structure Focus (root : Stored) (path : List String) (v : Stored) where
  put : Stored → Stored
  back : put v = root
  outside : List Identity
  ids : ∀ x, (put x).ids.Perm (outside ++ x.ids)
  alter_ok : ∀ {α : Type} (s : Slot) (dropping : Bool) (op : Stored → Except Failure (α × Stored))
    {a x}, op v = .ok (a,x) → alter s dropping op path root = .ok (a,put x)

def Focus.here (v : Stored) : Focus v [] v where
  put := id
  back := rfl
  outside := []
  ids _ := .refl _
  alter_ok := by intros; assumption

inductive Parent where
  | record (name : String) (owner : Option Identity)
  | building (t : Kernel.Ty)

def Parent.wrap (p : Parent) (fs : List (String × Stored)) : Stored :=
  match p with
  | .record n i => .node n i none fs
  | .building t => .building t fs

def Parent.ids : Parent → List Identity
  | .record _ i => i.toList
  | .building _ => []

theorem Parent.wrap_ids (p : Parent) (fs) :
    (p.wrap fs).ids = p.ids ++ fieldIds fs := by
  cases p <;> rfl

variable {root v : Stored} {path : List String}

theorem Focus.extend (p : Parent) {fs : List (String × Stored)} {f : String}
    (unique : (fs.map Prod.fst).Nodup) (found : fs.lookup f = some root)
    (focus : Focus root path v) : ∃ outer : Focus (p.wrap fs) (f::path) v,
      ∀ w, outer.put w = p.wrap (updateEntry fs f (focus.put w)) := by
  obtain ⟨back,others,split⟩ := splitEntry unique found
  simp only [fieldIds_eq] at split
  refine ⟨⟨fun x => p.wrap (updateEntry fs f (focus.put x)), ?_,
    p.ids ++ others ++ focus.outside, ?_, ?_⟩,fun _ => rfl⟩
  · rw [focus.back, back]
  · intro x
    rw [Parent.wrap_ids, List.append_assoc, List.append_assoc]
    exact ((split _).trans ((focus.ids x).append_left _)).append_left _
  · intro α s dropping op a x ok
    have child := focus.alter_ok s dropping op ok
    cases p <;> simp [Parent.wrap,alter,Stored.available,found,child,updateEntry] <;> rfl

theorem Focus.field (p : Parent) {fs : List (String × Stored)} {f : String}
    (unique : (fs.map Prod.fst).Nodup) (found : fs.lookup f = some root)
    (focus : Focus root path v) : Nonempty (Focus (p.wrap fs) (f::path) v) := by
  exact ⟨(focus.extend p unique found).choose⟩

theorem Focus.move (focus : Focus root path v) (s : Slot) (how : Gone)
    (atPath : s.path = path) (whole : v.whole s (how == .dropped) = .ok ()) :
    readAt s (some how) root = .ok (v,focus.put (.gone v.ids how)) := by
  unfold readAt
  rw [atPath]
  apply focus.alter_ok
  simp [whole]; rfl

theorem Focus.write (focus : Focus root path v) (s : Slot) (x : Stored)
    (atPath : s.path = path) (empty : v.ids = []) :
    writeAt s x root = .ok (focus.put x) := by
  unfold writeAt
  rw [atPath]
  have put := focus.alter_ok s false
    (fun old => do old.endAt s; return ((),x)) (a := ()) (x := x) (by simp [Stored.endAt,empty]; rfl)
  rw [put]; rfl

theorem Focus.copy (focus : Focus root path v) (s : Slot)
    (atPath : s.path = path) (whole : v.whole s false = .ok ()) (plain : v.ids = []) :
    readAt s none root = .ok (v,root) := by
  unfold readAt
  rw [atPath]
  conv => rhs; rw [← focus.back]
  apply focus.alter_ok
  simp [whole,plain]
  rfl

theorem Focus.split (focus : Focus root path v) :
    root.ids.Perm (focus.outside ++ v.ids) := by
  simpa only [focus.back] using focus.ids v

theorem Focus.moved (focus : Focus root path v) (how : Gone) :
    root.ids.Perm ((focus.put (.gone v.ids how)).ids ++ v.ids) := by
  have rest := focus.ids (.gone v.ids how)
  simp only [Stored.ids,List.append_nil] at rest
  exact focus.split.trans (rest.symm.append_right _)

theorem Focus.filled (focus : Focus root path v) (x : Stored) (empty : v.ids = []) :
    (focus.put x).ids.Perm (root.ids ++ x.ids) := by
  have rest := focus.split
  rw [empty,List.append_nil] at rest
  exact (focus.ids x).trans (rest.symm.append_right _)

end Reference.Straight
