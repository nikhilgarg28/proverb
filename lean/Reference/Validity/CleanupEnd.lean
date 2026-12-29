import Reference.Validity.CleanupRun

/-! Residual Core state after emitting the drop calls. Whole nonplain
values move into the call. Plain fields can stay in place. Opening a
parent with no destructor never inserts a second call to the parent. -/
namespace Reference.Validity.CleanupEnd
open ScopeEnd FieldCleanup CleanupRun FieldVisits

variable {V S : Type}

-- spec: values.open.owned core.check.end values.drop.fields-out
def residue : Tree V → Tree V
  | .moved => .moved
  | .whole .plain v => .whole .plain v
  | .whole _ _ => .moved
  | .opened d p b fs =>
    if d = .own then .moved else .opened d p b (fs.map residue)

-- spec: values.open.owned core.check.end values.drop.fields-out
theorem cleared {t : Tree V} (ok : Plan t xs) : Clean (residue t) := by
  induction ok with
  | moved | supplied | written | close => simp [residue]; exact .moved
  | trivial => rw [residue]; exact .plain
  | fields hd hp _ ih =>
    rw [residue,ite_eq_right hd]
    apply Clean.openFields hd hp
    intro f mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp m
    exact ih p pm

-- spec: core.check.end values.open.owned
def silent (xs : List (Site V)) := ∀ x ∈ xs, ∃ v, x = .plain v

-- spec: core.check.end values.open.owned
theorem no_calls {t : Tree V} (ok : Plan t xs) :
    Clean t ↔ silent xs := by
  induction ok with
  | moved => exact ⟨fun _ _ m => (by cases m),fun _ => .moved⟩
  | trivial =>
    exact ⟨by intro _ x mem; rw [List.mem_singleton.mp mem]; exact ⟨_,rfl⟩,fun _ => .plain⟩
  | supplied | written =>
    exact iff_of_false (by intro h; cases h)
      (by intro h; obtain ⟨_,bad⟩ := h _ (List.mem_cons_self ..); cases bad)
  | close =>
    exact iff_of_false (nested_drop .here)
      (by intro h; obtain ⟨_,bad⟩ := h _ (List.mem_cons_self ..); cases bad)
  | fields hd hp _ ih =>
    constructor
    · intro h x mem
      obtain ⟨p,m,e⟩ := List.mem_flatMap.mp mem
      cases h with
      | openFields _ _ all => exact (ih p m).mp (all _ (List.mem_map_of_mem m)) x e
    · intro h
      apply Clean.openFields hd hp
      intro x mem
      obtain ⟨p,m,rfl⟩ := List.mem_map.mp mem
      exact (ih p m).mpr fun y e => h y (List.mem_flatMap.mpr ⟨p,m,e⟩)

-- spec: core.check.end values.open.owned
theorem enough {t : Tree V} (clean : Clean t) : ∃ xs, Plan t xs ∧ silent xs := by
  suffices ∃ xs, plan t = some xs by
    obtain ⟨xs,h⟩ := this
    have ok := (planned ..).mp h
    exact ⟨_,ok,(no_calls ok).mp clean⟩
  induction clean with
  | moved | plain => rw [plan]; exact ⟨_,rfl⟩
  | openFields hd hp _ ih =>
    rw [plan,ite_eq_left ((no_ticket _).mpr hp),ite_eq_right hd]
    obtain ⟨_,h⟩ := (total plan _).mpr ih
    rw [h]; exact ⟨_,rfl⟩

-- spec: core.check.end values.open.owned values.drop.call
theorem unchanged (c : Calls V S) (s : S) {t : Tree V} (clean : Clean t) :
    ∃ xs, (pipeline c s).check t = .ok (xs,s) := by
  obtain ⟨xs,hp,quiet⟩ := enough clean
  refine ⟨xs,(elaborated ..).mpr ⟨hp,?_⟩⟩
  change Run c xs s s
  clear hp
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨v,rfl⟩ := quiet x (List.mem_cons_self ..)
    exact .plain (ih fun y m => quiet y (List.mem_cons_of_mem _ m))

-- spec: core.check.end values.open.owned values.drop.call
theorem after_calls (c : Calls V S) (s : S) {t : Tree V}
    (ok : (pipeline c s).check t = .ok out) (g : Frame V)
    (atExit : g.locals x = some (residue t)) (noHolds : ∀ h ∈ g.holds, h.root ≠ x) :
    finish x g = .ok (remove g x) := by
  exact (finished ..).mpr ⟨⟨_,atExit,cleared ((elaborated ..).mp ok).1⟩,noHolds,rfl⟩

end Reference.Validity.CleanupEnd
