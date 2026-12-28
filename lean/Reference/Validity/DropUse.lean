import Reference.Validity.DropBound
import Reference.Validity.DropDischarge

/-! The obligation of an occupied generic slot. Operands of a legal
transfer already satisfy destination typing and access. For overwriting,
this judgment ends the old occupant before the new one can be installed.
An ignored result may have exposed fields. Each exposed obligation must
admit a plan, including the ones nested in other products. -/
namespace Reference.Validity.DropUse
open DropBound CoreDrop DropTransfer DropStatus ScopeEnd

-- spec: values.drop.param types.param.discard gen.assoc.discard
inductive Site where
  | exit | overwrite | ignore

-- spec: values.drop.param types.param.discard gen.assoc.discard
inductive Action where
  | transfer (d : Destination)
  | lose (atSite : Site)

-- spec: values.drop.param types.param.discard gen.assoc.discard
inductive Outcome (V S : Type) where
  | sent (d : Destination) (v : V) (state : S)
  | ended (atSite : Site) (r : Result V S)

-- spec: values.drop.param types.param.discard gen.assoc.discard
def source (k : Nat) (a : Option Contract) : Bound → Source
  | ⟨false,_⟩ => .unmarked k
  | ⟨true,.unrestricted⟩ => .marked k none
  | ⟨true,_⟩ => .marked k a

-- spec: values.drop.param types.param.discard gen.assoc.discard
inductive Dictionary (k : Nat) (a : Option Contract) : Bound → Route → Prop where
  | defaultBound : Dictionary k a ⟨false,r⟩ (.dictionary k empty)
  | marked : r ≠ .unrestricted → a = some c →
      Dictionary k a ⟨true,r⟩ (.dictionary k c)

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem dictionary (k : Nat) (a : Option Contract) (b : Bound) (r : Route) :
    Selects (source k a b) r ↔ Dictionary k a b r := by
  constructor
  · rcases b with ⟨_|_,req⟩
    · intro h; cases h; exact .defaultBound
    · cases req with
      | unrestricted => intro h; cases h
      | method | unitResult => intro h; cases h; exact .marked (by decide) rfl
  · intro h
    cases h with
    | defaultBound => exact .defaultBound
    | @marked req c ne eq =>
      subst a
      cases req with
      | unrestricted => exact False.elim (ne rfl)
      | method | unitResult => exact .explicitBound

variable {V S : Type}
variable (invoke : Invoke V S) (s : S) (v : V) (k : Nat) (b : Bound) (a : Option Contract)

-- spec: values.drop.param types.param.discard gen.assoc.discard
def useAt : Action → Except Unit (Outcome V S)
  | .transfer d => .ok (.sent d v s)
  | .lose site =>
    (execute invoke s (source k a b) (.whole .supplied v)).map (.ended site)

-- spec: values.drop.param types.param.discard gen.assoc.discard
inductive Use : Action → Outcome V S → Prop where
  | send : Use (.transfer d) (.sent d v s)
  | drop : Dictionary k a b r → (invoke r v).valid s t →
      Use (.lose site) (.ended site ⟨r,v,.moved,t⟩)

-- spec: values.drop.param types.param.discard gen.assoc.discard values.drop.call
theorem used (x : Action) (o : Outcome V S) :
    useAt invoke s v k b a x = .ok o ↔ Use invoke s v k b a x o := by
  constructor
  · cases x with
    | transfer => intro h; cases h; exact .send
    | lose =>
      rw [useAt]
      cases h : execute invoke s (source k a b) (.whole .supplied v) with
      | error => intro e; cases e
      | ok u =>
        obtain ⟨sel,eq,moved,ok⟩ := (executed ..).mp h
        rcases u with ⟨r,w,t,z⟩
        dsimp only at sel eq moved ok
        have same := (Tree.whole.inj eq).2
        subst t w
        intro e; cases e
        exact .drop ((dictionary ..).mp sel) ok
  · intro h
    cases h with
    | send => rfl
    | @drop r t site sel ok =>
      have kind : CoreDrop.kind r = .supplied := by cases sel <;> rfl
      have done : execute invoke s (source k a b) (.whole .supplied v) =
          .ok ⟨r,v,.moved,t⟩ := (executed ..).mpr
        ⟨(dictionary ..).mpr sel,by dsimp only; rw [kind],rfl,ok⟩
      rw [useAt,done]; rfl

-- spec: values.drop.param types.param.discard gen.assoc.discard
def stage : Stage Action (Outcome V S) Unit :=
  Stage.ofDecision (useAt invoke s v k b a) (Use invoke s v k b a) (used invoke s v k b a)

-- spec: values.drop.param types.param.discard gen.assoc.discard
def pipeline (x : Action) : Stage (Option Contract) (Outcome V S) (Sum Unit Unit) :=
  (DropBound.stage b).thenDo
    (Stage.ofDecision (fun a => useAt invoke s v k b a x)
      (fun a => Use invoke s v k b a x) (fun a => used invoke s v k b a x))

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem composed (x : Action) (o : Outcome V S) :
    (pipeline invoke s v k b x).check a = .ok o ↔
      Admits b a ∧ Use invoke s v k b a x o := by
  rw [Stage.accepts]
  change (∃ w, (Admits b a ∧ a = w) ∧ Use invoke s v k b w x o) ↔ _
  exact ⟨by rintro ⟨_,⟨ok,rfl⟩,h⟩; exact ⟨ok,h⟩,fun h => ⟨a,⟨h.1,rfl⟩,h.2⟩⟩

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem must_transfer (x : Action) (o : Outcome V S) :
    (pipeline invoke s v k ⟨true,.unrestricted⟩ x).check a = .ok o ↔
    ∃ d, x = .transfer d ∧ o = .sent d v s := by
  rw [composed]
  constructor
  · rintro ⟨_,h⟩
    cases h with
    | send => exact ⟨_,rfl,rfl⟩
    | drop bad => cases bad with | marked ne => exact False.elim (ne rfl)
  · rintro ⟨_,rfl,rfl⟩; exact ⟨unrestricted _,.send⟩

-- spec: values.drop.param types.param.discard gen.assoc.discard values.drop.call
theorem release (req : Requirement) (bound : req ≠ .unrestricted)
    (c : Contract) (site : Site) :
    (∃ o, (pipeline invoke s v k ⟨true,req⟩ (.lose site)).check (some c) = .ok o) ↔
    Meets req (some c) ∧ ∃ t, (invoke (.dictionary k c) v).valid s t := by
  simp only [composed,DropBound.marked]
  constructor
  · rintro ⟨_,ok,h⟩
    cases h with
    | drop sel call =>
      cases sel with
      | marked _ eq => cases eq; exact ⟨ok,_,call⟩
  · rintro ⟨ok,_,call⟩
    exact ⟨_,ok,.drop (.marked bound rfl) call⟩

-- spec: values.drop.param types.param.discard gen.assoc.discard values.drop.discard
theorem default_call (req : Requirement) (site : Site) :
    (∃ o, (pipeline invoke s v k ⟨false,req⟩ (.lose site)).check a = .ok o) ↔
    classify a = .discard ∧ ∃ t, (invoke (.dictionary k empty) v).valid s t := by
  simp only [composed,unmarked]
  constructor
  · rintro ⟨_,ok,h⟩
    cases h with
    | drop sel call => cases sel; exact ⟨ok,_,call⟩
  · rintro ⟨ok,_,call⟩
    exact ⟨_,ok,.drop .defaultBound call⟩

-- spec: types.param.discard gen.assoc.discard
theorem nested {f : Tree V} {fs : List (Tree V)}
    (exposed : DropDischarge.Outstanding f) (m : f ∈ fs)
    (ordinary : d ≠ Duty.own) (p : LinearHome.Parent) (pack : List V → V) :
    DropTransfer.Linear (source k a ⟨true,.unrestricted⟩) ∧
    FieldCleanup.plan (.opened d p pack fs) = none := by
  refine ⟨.unbounded,?_⟩
  cases h : FieldCleanup.plan (.opened d p pack fs) with
  | none => rfl
  | some xs => exact False.elim (DropDischarge.cannot_plan (.exposed ordinary m exposed)
      xs ((FieldCleanup.planned ..).mp h))

end Reference.Validity.DropUse
