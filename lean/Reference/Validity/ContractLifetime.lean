import Reference.Validity.ContractCall

/-! A local slot is scoped to one activation. Any step of the callee
may change its own state, including the contents of a writable place,
while the argument-to-place bindings stay fixed through return. -/
namespace Reference.Validity.ContractLifetime
open ContractRequest ContractFrame ContractCall UnitOperand PermissionParts
variable {P V S O : Type}

-- spec: fn.contract.unit
inductive State (P V S O : Type) where
  | live (bindings : Frame P V) (body : S)
  | returned (out : O)

-- spec: fn.contract.unit
def owns (a : State P V S O) (i : Nat) :=
  match a with
  | .live f _ => ∃ o, f.entries[i]? = some (ContractRequest.Task.ready o) ∧ localIndex o = some i
  | .returned _ => False

-- spec: fn.contract.unit
structure Body (P V S O : Type) where
  next : Frame P V → S → S → Prop
  finish : Frame P V → S → O → Prop

-- spec: fn.contract.unit
inductive Step (body : Body P V S O) : State P V S O → State P V S O → Prop where
  | internal : body.next f s t → Step body (.live f s) (.live f t)
  | leave : body.finish f s o → Step body (.live f s) (.returned o)

-- spec: fn.contract.unit
theorem persists {body : Body P V S O}
    (h : Steps (Step body) (.live f s) dst) :
    (∃ t, dst = .live f t) ∨ ∃ o, dst = .returned o := by
  have stable : ∀ a b, Steps (Step body) a b →
      ((∃ t, a = .live f t) ∨ ∃ o, a = .returned o) →
      ((∃ t, b = .live f t) ∨ ∃ o, b = .returned o) := by
    intro a b path
    induction path with
    | refl => exact id
    | next step _ ih =>
      rintro (⟨t,rfl⟩ | ⟨o,rfl⟩)
      · cases step with
        | internal => exact ih (.inl ⟨_,rfl⟩)
        | leave => exact ih (.inr ⟨_,rfl⟩)
      · cases step
  exact stable _ _ h (.inl ⟨_,rfl⟩)

-- spec: fn.contract.unit
theorem required (h : Requests i xs ys) (n : Nat)
    (pos : xs[n]? = some (.permission ⟨t,mode k⟩,none)) :
    Empty t → ys[n]? = some (.ready (.borrow t k (.localSlot (i+n) ()))) := by
  intro emp
  induction h generalizing n with
  | done => simp at pos
  | @next j r v rs vs head _ ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
      subst r
      have ok := (sent ..).mpr head
      rw [send,route,ite_eq_left (by simp [(empty _).mpr emp])] at ok
      cases k <;> cases ok <;> rfl
    | succ n =>
      rw [show j+n.succ = j+1+n by omega]
      exact ih n pos

-- spec: fn.contract.unit
theorem through_return {body : Body P V S O} {f : Frame P V}
    (req : Requests 0 xs f.entries) (n : Nat)
    (pos : xs[n]? = some (.permission ⟨t,mode k⟩,none))
    (emp : Empty t) (h : Steps (Step body) (.live f s) dst) :
    owns dst n ↔ ∃ u, dst = .live f u := by
  rcases persists h with ⟨u,rfl⟩ | ⟨o,rfl⟩
  · have slot := required req n pos emp
    rw [Nat.zero_add] at slot
    exact iff_of_true ⟨_,slot,rfl⟩ ⟨_,rfl⟩
  · simp [owns]

-- spec: fn.contract.unit
theorem ends {body : Body P V S O} (n : Nat) (o : O) :
    ¬ owns (State.returned (P := P) (V := V) (S := S) o) n ∧
    ∀ dst, ¬ Step body (.returned o) dst :=
  ⟨id,fun _ h => by cases h⟩

end Reference.Validity.ContractLifetime
