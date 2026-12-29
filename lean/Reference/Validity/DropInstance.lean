import Reference.Validity.DropHeader

/-! A well-formed application of the owner type already satisfies its
ordinary requirements. The header check preserves those requirements.
Only the Discard / Drop projection remains to decide applicability.
Arguments are the facts visible where the code is checked. -/
namespace Reference.Validity.DropInstance
open DropBound DropHeader DropStatus

-- spec: values.drop.param
abbrev Arguments := List (Option Contract)

-- spec: values.drop.param
def Fits (ps : List Parameter) (as : Arguments) :=
  Aligned (fun p a => Admits p.base a) ps as

-- spec: values.drop.param
def applies (ps : List Parameter) (as : Arguments) :=
  matchesAll (fun p a => allows p.base a) ps as

-- spec: values.drop.param
theorem applicable (ps : List Parameter) (as : Arguments) : applies ps as = true ↔ Fits ps as :=
  aligned (fun (p : Parameter) a => allowed p.base a) ps as

-- spec: values.drop.param core.check.drop-def
theorem original {ps qs : List Parameter} {as : Arguments}
    (legal : Aligned Retains ps qs) (ok : Fits qs as) : Fits ps as := by
  induction legal generalizing as with
  | nil => exact ok
  | cons h _ ih =>
    cases ok with
    | cons hd tl => exact .cons (inherited h.1 hd) (ih tl)

-- spec: values.drop.param core.check.drop-def
theorem unchanged {ps qs : List Parameter} {as : Arguments}
    (legal : Aligned Retains ps qs) (ok : Fits ps as)
    (free : ∀ a ∈ as, classify a = .discard) : Fits qs as := by
  induction legal generalizing as with
  | nil => exact ok
  | @cons p q _ _ _ _ ih =>
    cases ok with
    | @cons a b _ _ _ tl =>
      have h := free b (List.mem_cons_self ..)
      exact .cons ⟨fun _ => h,total_bound _ _ h⟩
        (ih tl (fun x hx => free x (List.mem_cons_of_mem _ hx)))

-- spec: values.drop.param values.drop.discard
def select (ps : List Parameter) (c : Contract) (as : Arguments) : Option Contract :=
  if applies ps as then some c else none

-- spec: values.drop.param values.drop.discard
inductive Selected (ps : List Parameter) (c : Contract) (as : Arguments) : Option Contract → Prop where
  | present : Fits ps as → Selected ps c as (some c)
  | absent : ¬ Fits ps as → Selected ps c as none

-- spec: values.drop.param values.drop.discard
theorem selected (ps : List Parameter) (c : Contract) (as : Arguments) (out : Option Contract) :
    select ps c as = out ↔ Selected ps c as out := by
  unfold select
  constructor
  · split <;> rename_i h <;> rintro rfl
    · exact .present ((applicable ..).mp h)
    · exact .absent (fun e => h ((applicable ..).mpr e))
  · intro h
    cases h with
    | present ok => exact ite_eq_left ((applicable ..).mpr ok)
    | absent no => exact ite_eq_right (fun e => no ((applicable ..).mp e))

-- spec: values.drop.param values.drop.discard
def stage (ps : List Parameter) (c : Contract) : Stage Arguments (Option Contract) Unit :=
  Stage.ofDecision (fun as => Except.ok (ε := Unit) (select ps c as)) (Selected ps c)
    (fun as out => by rw [Except.ok.injEq,selected])

-- spec: values.drop.param core.check.drop-def values.drop.discard
theorem from_header (i : Input) (o : Body) (ok : check i = .ok o)
    (c : Contract) (as : Arguments) :
    (select o.binders c as = some c → Fits i.declared as) ∧
    (Fits i.declared as → (∀ a ∈ as, classify a = .discard) →
      select o.binders c as = some c) := by
  obtain ⟨_,legal,_,rfl⟩ := (checked ..).mp ok
  rw [selected]
  exact ⟨by intro h; cases h; exact original legal (by assumption),
    fun h free => .present (unchanged legal h free)⟩

-- spec: values.drop.param values.drop.discard values.open.owned
theorem inapplicable (ps : List Parameter) (c : Contract) (as : Arguments)
    (no : ¬ Fits ps as) (k : Nat) (v : V) :
    let m := select ps c as
    classify m = .linear ∧ parent .written m k = some (.linear,k) ∧
    FieldCleanup.plan (.whole (duty .written m) v) = none := by
  have off : select ps c as = none := (selected ..).mpr (.absent no)
  rw [off]
  exact ⟨rfl,rfl,(no_implicit .written v).2⟩

-- spec: values.drop.param values.drop.discard values.drop.call
theorem written (ps : List Parameter) (c : Contract) (as : Arguments)
    (yes : Fits ps as) (v : V) :
    let m := select ps c as
    classify m ≠ .linear ∧ CoreDrop.select (.concrete .written m) = some (.written c) ∧
    FieldCleanup.plan (.whole (duty .written m) v) = some [.own v] := by
  have on : select ps c as = some c := (selected ..).mpr (.present yes)
  rw [on]
  exact ⟨still_drop _,rfl,(call .written c v).2⟩

end Reference.Validity.DropInstance
