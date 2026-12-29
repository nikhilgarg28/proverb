import Reference.Validity.DropAgreement

/-! Follow an outstanding linear obligation in the current receiver.
A written sub-destructor receives its own whole value. Its internals
are checked in that body. Under an ordinary open value an exposed
linear field remains the responsibility of the present body. -/
namespace Reference.Validity.DropDischarge
open ScopeEnd DropFields

variable {V S : Type}

-- spec: values.drop.discharges values.drop.fields
inductive Outstanding : Tree V → Prop where
  | linear : Outstanding (.whole .linear v)
  | enclosing : Outstanding (.opened d (some (.linear,k)) b fs)
  | exposed : d ≠ .own → f ∈ fs → Outstanding f → Outstanding (.opened d p b fs)

-- spec: values.drop.discharges values.drop.fields
theorem cannot_plan {t : Tree V} (live : Outstanding t) :
    ∀ xs, ¬ FieldCleanup.Plan t xs := by
  induction live with
  | linear => intro xs h; cases h
  | enclosing =>
    intro xs h
    cases h with
    | close no _ | fields _ no _ => exact no _ rfl
  | exposed ordinary m _ ih =>
    intro xs h
    cases h with
    | close => exact ordinary rfl
    | fields _ _ all =>
      obtain ⟨p,mem,rfl⟩ := List.mem_map.mp m
      exact ih _ (all p mem)

-- spec: values.drop.discharges values.drop.fields values.drop.fields-out
theorem paid (c : CleanupRun.Calls V S) (s : S) (r : Receiver V)
    (ok : DropFields.finish c s r = .ok out) :
    ∀ f ∈ fields r, ¬ Outstanding f := by
  obtain ⟨⟨ps,eq,_,all⟩,_⟩ := (DropFields.finished ..).mp ok
  rw [← eq]
  intro f m live
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp m
  exact cannot_plan live _ (all p mem)

-- spec: values.drop.discharges values.drop.fields
theorem whole_or_open (c : CleanupRun.Calls V S) (s : S) (v : V) (fs : List (Duty × V))
    (b : List V → V) (out : List (FieldCleanup.Site V) × S) :
    DropFields.finish c s (.intact v fs) = .ok out ↔
    DropFields.finish c s (.opened b (fs.map (fun x => .whole x.1 x.2))) = .ok out := by
  rw [DropFields.finished,DropFields.finished]
  rfl

end Reference.Validity.DropDischarge
