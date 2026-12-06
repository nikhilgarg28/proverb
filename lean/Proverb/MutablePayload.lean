import Proverb.Dyn

/-! The value and storage update for an exclusive enum payload binding.
The ownership checker must authorize the parent before exposing this edit. -/
namespace Proverb.MutablePayload

def editAt (st : MState) (parent : StorageAddress) (tag : String) (index : Nat)
    (change : Val → Run Val) : Run MState :=
  modifyAddress st (.mutablePayload parent tag index) change

theorem edit_selected (present : fields[i]? = some old)
    (updated : change old = .ok fresh) :
    edit tag i change (.enum tag fields) = .ok (.enum tag (fields.set i fresh)) := by
  simp [edit, present, updated, Bind.bind, Except.bind, pure, Except.pure]

theorem selected_after_edit (present : fields[i]? = some old)
    (updated : change old = .ok fresh) :
    ∃ latest, edit tag i change (.enum tag fields) = .ok (.enum tag latest) ∧
      latest[i]? = some fresh ∧ ∀ j, j ≠ i → latest[j]? = fields[j]? := by
  refine ⟨_, edit_selected present updated, ?_, ?_⟩
  · obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp present
    exact List.getElem?_set_self inside
  · intro j different
    exact List.getElem?_set_ne different.symm

/-- A returned view observes the payload at yield, even when the caller's
    parent address is itself a projection. -/
theorem read_selected (active : readAddress st parent = .ok (.enum tag fields))
    (present : fields[i]? = some v) :
    readAddress st (.mutablePayload parent tag i) = .ok v := by
  simp [readAddress, active, present, Bind.bind, Except.bind, pure, Except.pure]

private theorem lookup_replaced (frame : Frame) (name : String) (newSlot : Slot)
    (present : frame.lookup name = some oldSlot) :
    (frame.map (fun (y, old) => if y == name then (y, newSlot) else (y, old))).lookup name =
      some newSlot := by
  induction frame with
  | nil => simp at present
  | cons head tail ih =>
    obtain ⟨y,slot⟩ := head
    by_cases h : y = name
    · subst y; simp
    · have diff : (name == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp [List.lookup, diff, h] at present ⊢
      simpa using ih present

private theorem slot_after_set {st : MState} (present : st.slot fi name = .ok oldSlot) (newSlot : Slot) :
    (st.setSlot fi name newSlot).slot fi name = .ok newSlot := by
  unfold MState.slot at present ⊢
  cases h : st.stack[fi]? with
  | none => simp [h, stuck] at present
  | some frame =>
    cases found : frame.lookup name with
    | none => simp [h, found, stuck] at present
    | some old =>
      simp only [MState.setSlot, Array.getElem?_modify, h, Option.map_some, ite_true, lookup_replaced frame name newSlot found]
      rfl

/-- The interpreter's actual write to a yielded payload changes the owning
    frame. The caller may choose any replacement, including one different
    from the value observed at yield. -/
theorem restore_root (present : st.slot fi name = .ok (.own (.enum tag fields)))
    (selected : fields[i]? = some old) (updated : change old = .ok fresh) :
    ∃ next, editAt st (.root fi (.loc name)) tag i change = .ok next ∧
      readAddress next (.root fi (.loc name)) = .ok (.enum tag (fields.set i fresh)) ∧
      readAddress next (.mutablePayload (.root fi (.loc name)) tag i) = .ok fresh := by
  let next := st.setSlot fi name (.own (.enum tag (fields.set i fresh)))
  have write : editAt st (.root fi (.loc name)) tag i change = .ok next := by
    simp [editAt, modifyAddress, present, edit_selected selected updated, next,
      Bind.bind, Except.bind, pure, Except.pure]
  have parent : readAddress next (.root fi (.loc name)) = .ok (.enum tag (fields.set i fresh)) := by
    simp [readAddress, next, slot_after_set present, Bind.bind, Except.bind, pure, Except.pure]
  have inside := (List.getElem?_eq_some_iff.mp selected).1
  exact ⟨next, write, parent, read_selected parent (List.getElem?_set_self inside)⟩

end Proverb.MutablePayload
