import Reference.Validity.DropInstance
import Reference.Validity.DropPayload

/-! Ends of an occurrence whose declaration has a written method.
Transferring the occurrence to a new owner does not end it. A split
here is an otherwise legal consuming pattern outside the destructor.
The caller supplies the actual fields (or selected variant payload).
The applicability decision is made in the definition environment. -/
namespace Reference.Validity.WrittenEnd
open DropStatus DropInstance CoreDrop

variable {V S : Type}

-- spec: values.drop.param values.drop.contract
inductive Action where
  | letGo | takeApart

-- spec: values.drop.param values.drop.contract
inductive Outcome (V S : Type) where
  | called (r : Result V S)
  | apart (locals : List V) (state : S)

variable (invoke : Invoke V S) (s : S) (v : V) (fields : List V)

-- spec: values.drop.param values.drop.contract
def finish (m : Option Contract) : Action → Except Unit (Outcome V S)
  | .letGo => (execute invoke s (.concrete .written m) (.whole (duty .written m) v)).map .called
  | .takeApart => if m.isNone then .ok (.apart fields s) else .error ()

-- spec: values.drop.param values.drop.contract
inductive Ends : Option Contract → Action → Outcome V S → Prop where
  | written : (invoke (.written c) v).valid s t →
      Ends (some c) .letGo (.called ⟨.written c,v,.moved,t⟩)
  | moved : Ends none .takeApart (.apart fields s)

-- spec: values.drop.param values.drop.contract values.drop.call
theorem finished (m : Option Contract) (x : Action) (o : Outcome V S) :
    finish invoke s v fields m x = .ok o ↔ Ends invoke s v fields m x o := by
  constructor
  · cases x with
    | letGo =>
      rw [finish]
      cases h : execute invoke s (.concrete .written m) (.whole (duty .written m) v) with
      | error => intro e; cases e
      | ok u =>
        obtain ⟨chosen,eq,moved,ok⟩ := (executed ..).mp h
        rcases u with ⟨r,w,t,z⟩
        dsimp only at chosen eq moved ok
        cases chosen
        cases eq
        subst t
        intro e
        cases e
        exact .written ok
    | takeApart =>
      cases m <;> intro e <;> cases e
      exact .moved
  · intro h
    cases h with
    | moved => rfl
    | @written c t ok =>
      have done : execute invoke s (.concrete .written (some c))
          (.whole (duty .written (some c)) v) = .ok ⟨.written c,v,.moved,t⟩ :=
        (executed ..).mpr ⟨.written,rfl,rfl,ok⟩
      rw [finish,done]; rfl

-- spec: values.drop.param values.drop.contract
def stage (m : Option Contract) : Stage Action (Outcome V S) Unit :=
  Stage.ofDecision (finish invoke s v fields m) (Ends invoke s v fields m)
    (finished invoke s v fields m)

-- spec: values.drop.param values.drop.contract values.drop.call
theorem implicit_call (ps : List DropHeader.Parameter) (c : Contract) (as : Arguments) :
    (∃ o, finish invoke s v fields (DropInstance.select ps c as) .letGo = .ok o) ↔
      Fits ps as ∧ ∃ t, (invoke (.written c) v).valid s t := by
  simp only [finished]
  cases h : DropInstance.select ps c as with
  | none =>
    have no : ¬ Fits ps as := by cases (DropInstance.selected ..).mp h; assumption
    exact iff_of_false (by rintro ⟨_,e⟩; cases e) (fun e => no e.1)
  | some k =>
    cases (DropInstance.selected ..).mp h with
    | present ok =>
      exact ⟨by rintro ⟨_,e⟩; cases e; exact ⟨ok,_,by assumption⟩,
        fun ⟨_,_,call⟩ => ⟨_,.written call⟩⟩

-- spec: values.drop.param values.drop.contract values.open.owned
theorem split_iff (ps : List DropHeader.Parameter) (c : Contract) (as : Arguments) :
    finish invoke s v fields (DropInstance.select ps c as) .takeApart = .ok (.apart fields s) ↔
      ¬ Fits ps as := by
  rw [finished,← show DropInstance.select ps c as = none ↔ ¬ Fits ps as from by
    rw [DropInstance.selected]
    exact ⟨by intro h; cases h; assumption,.absent⟩]
  cases DropInstance.select ps c as with
  | none => exact ⟨fun _ => rfl,fun _ => .moved⟩
  | some => constructor <;> intro e <;> cases e

-- spec: values.drop.param values.drop.contract values.open.owned
theorem exclusive (m : Option Contract) (x : Action) (o : Outcome V S)
    (ok : finish invoke s v fields m x = .ok o) :
    (∃ c t, m = some c ∧ x = .letGo ∧ o = .called ⟨.written c,v,.moved,t⟩ ∧
      (invoke (.written c) v).valid s t) ∨
    (m = none ∧ x = .takeApart ∧ o = .apart fields s) := by
  cases (finished ..).mp ok with
  | moved => exact .inr ⟨rfl,rfl,rfl⟩
  | written h => exact .inl ⟨_,_,rfl,rfl,rfl,h⟩

-- spec: values.drop.param values.drop.contract
theorem specializes (ps : List DropHeader.Parameter) (c : Contract) (as : Arguments)
    (later : Arguments) (no : ¬ Fits ps as) (yes : Fits ps later) :
    let code := stage invoke s v fields (DropInstance.select ps c as)
    code.valid .takeApart (.apart fields s) ∧
      DropInstance.select ps c later = some c ∧
      ¬ Ends invoke s v fields (some c) .takeApart (.apart fields s) :=
  ⟨(finished ..).mp ((split_iff ..).mpr no),
    (DropInstance.selected ..).mpr (.present yes),by intro e; cases e⟩

end Reference.Validity.WrittenEnd
