import Reference.Validity.ScopeEnd

/-! Local premises at an ordinary Core return. Include by-value formals
in owned, exclude the distinguished receiver of a written destructor.
Return places supply only the context remaining after transfers. -/
namespace Reference.Validity.ScopeReturn
open ScopeEnd

variable {V : Type}

-- spec: core.check.return values.open.borrowed
def Whole (t : Tree V) := ∃ d v, t = .whole d v

-- spec: core.check.return values.open.borrowed
def whole : Tree V → Bool
  | .whole .. => true
  | _ => false

-- spec: core.check.return values.open.borrowed
theorem intact (t : Tree V) : whole t = true ↔ Whole t := by
  cases t <;> simp [whole,Whole]

-- spec: core.check.return
structure Exit (V : Type) where
  owned : List (Tree V)
  mutable : List (Tree V)
  unusedLinear : List Nat
  holds : List Hold

-- spec: core.check.return core.check.end
def Ready (e : Exit V) :=
  (∀ t ∈ e.owned, Clean t) ∧ (∀ t ∈ e.mutable, Whole t) ∧
    e.unusedLinear = [] ∧ e.holds = []

-- spec: core.check.return core.check.end
def check (e : Exit V) : Except Unit (Exit V) :=
  if e.owned.all clean && e.mutable.all whole && e.unusedLinear.isEmpty && e.holds.isEmpty
  then .ok e else .error ()

-- spec: core.check.return core.check.end
theorem checked (e o : Exit V) : check e = .ok o ↔ Ready e ∧ e = o := by
  have test : (e.owned.all clean && e.mutable.all whole &&
      e.unusedLinear.isEmpty && e.holds.isEmpty) = true ↔ Ready e := by
    simp only [Ready,Bool.and_eq_true,List.all_eq_true,recognized,intact,
      List.isEmpty_iff,and_assoc]
  unfold check
  split
  · rename_i h
    exact ⟨fun he => ⟨test.mp h,Except.ok.inj he⟩,fun ok => congrArg Except.ok ok.2⟩
  · rename_i h
    exact iff_of_false (by intro he; cases he) (fun he => h (test.mpr he.1))

-- spec: core.check.return core.check.end
def stage (V : Type) : Stage (Exit V) (Exit V) Unit :=
  Stage.ofDecision check (fun e o => Ready e ∧ e = o) checked

-- spec: core.check.return core.check.end
def frame (e : Exit V) : Frame V := ⟨fun x => e.owned[x]?,e.holds⟩

-- spec: core.check.return core.check.end
theorem every_end (e : Exit V) : Ready e ↔
    (∀ x, x < e.owned.length → ∃ g, finish x (frame e) = .ok g) ∧
    (∀ t ∈ e.mutable, Whole t) ∧ e.unusedLinear = [] ∧ e.holds = [] := by
  constructor
  · rintro ⟨ht,hm,hl,hh⟩
    refine ⟨fun x lt => ⟨_,(finished ..).mpr
      ⟨⟨_,List.getElem?_eq_getElem lt,ht _ (List.getElem_mem lt)⟩,?_,rfl⟩⟩,hm,hl,hh⟩
    simp [frame,hh]
  · rintro ⟨h,rest⟩
    refine ⟨?_,rest⟩
    intro t m
    obtain ⟨x,lt,rfl⟩ := List.mem_iff_getElem.mp m
    obtain ⟨_,hx⟩ := h x lt
    obtain ⟨v,hv,clean⟩ := ((finished ..).mp hx).1
    have eq := Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hv)
    exact eq.symm ▸ clean

-- spec: core.check.return core.check.end
theorem reorder (e : Exit V) (perm : e.owned.Perm ys) :
    Ready {e with owned := ys} ↔ Ready e := by
  unfold Ready
  simp only [← perm.mem_iff]

end Reference.Validity.ScopeReturn
