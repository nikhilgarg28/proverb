import Proverb.Dyn

/-! The value and storage update for an exclusive enum payload binding.
The ownership checker must authorize the parent before exposing this edit. -/
namespace Proverb.MutablePayload

/-- Use the current parent on every write. Two disjoint bindings of one
variant can therefore be updated in either order without restoring an old sibling. -/
def edit (tag : String) (index : Nat) (change : Val → Run Val) (parent : Val) : Run Val := do
  let .enum active fields := parent | stuck "payload of a non-enum"
  unless active == tag do stuck "payload of an inactive variant"
  let some old := fields[index]? | stuck "payload field outside its variant"
  return .enum active (fields.set index (← change old))

def editAt (st : MState) (parent : StorageAddress) (tag : String) (index : Nat)
    (change : Val → Run Val) : Run MState :=
  modifyAddress st parent (edit tag index change)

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

end Proverb.MutablePayload
