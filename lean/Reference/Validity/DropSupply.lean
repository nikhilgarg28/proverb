import Reference.Validity.DropAgreement
import Reference.Validity.DropPayload
import Reference.Validity.WrittenEnd

/-! An applicable compiler-supplied method discharges a bound but
introduces no own-method restriction. Its body is the exact sequence
of calls on its constituent values. When the owner is already open,
its remaining fields are checked in the caller's context instead. -/
namespace Reference.Validity.DropSupply
open ScopeEnd DropStatus CoreDrop DropAgreement FieldCleanup

-- spec: values.drop.contract
inductive Test where
  | own | bound | letGo

-- spec: values.drop.contract
def found (o : Origin) (m : Option Contract) : Test → Bool
  | .own => decide (o = .written) && m.isSome
  | .bound | .letGo => m.isSome

-- spec: values.drop.contract values.drop.param
theorem own (o : Origin) (m : Option Contract) :
    found o m .own = true ↔ duty o m = .own := by
  cases o <;> cases m <;> simp [found,duty]

-- spec: values.drop.contract values.drop.param
theorem dictionary (o : Origin) (m : Option Contract) :
    found o m .bound = true ↔ DropBound.Admits ⟨true,.method⟩ m := by
  rw [DropBound.bounded]
  cases m <;> simp [found]

-- spec: values.drop.contract values.drop.call
theorem eligible (o : Origin) (m : Option Contract) :
    found o m .letGo = true ↔ ∃ r, Selects (.concrete o m) r := by
  cases o <;> cases m <;> simp [found,← selected,select]

-- spec: values.drop.contract values.open.owned
def access (o : Origin) (m : Option Contract) (a : LinearHome.Access) :=
  {a with mayTakeApart := a.mayTakeApart && !(found o m .own)}

-- spec: values.drop.contract values.open.owned
theorem ordinary (m : Option Contract) (a : LinearHome.Access) :
    access .derived m a = a := by simp [access,found]

-- spec: values.drop.contract values.open.owned
theorem destruct (o : Origin) (m : Option Contract) (a : LinearHome.Access)
    (p q : LinearHome.Place F) :
    LinearHome.destruct (access o m a) p = .ok q ↔
      duty o m ≠ .own ∧ LinearHome.Opens a p q := by
  rw [LinearHome.destroyed,Ne,← own]
  simp [LinearHome.Opens,LinearHome.CanOpen,access,and_assoc,and_comm,and_left_comm]

-- spec: values.drop.contract values.open.owned
theorem arm (c : Contract) (root : Nat) (path : List Nat) (payload : List (Duty × V)) :
    DropPayload.transfer ⟨duty .derived (some c),none,root,path,payload⟩ =
      .ok ⟨.matched,payload.map (fun x => .whole x.1 x.2)⟩ ∧
    DropPayload.transfer ⟨duty .written (some c),none,root,path,payload⟩ = .error () :=
  ⟨rfl,rfl⟩

variable {V S : Type} (invoke : Invoke V S) (ownType : V → Contract) (inst : V → Provider)

-- spec: values.drop.contract values.drop.derive values.drop.call
def run (r : DropFields.Receiver V) (s : S) :=
  (DropFields.finish (calls invoke ownType inst) s r).map Prod.snd

-- spec: values.drop.contract values.drop.derive values.drop.call
def Body (r : DropFields.Receiver V) (s t : S) :=
  ∃ xs, DropFields.Ordered r xs ∧ Sequence invoke ownType inst xs s t

-- spec: values.drop.contract values.drop.derive values.drop.call
theorem ran (r : DropFields.Receiver V) (s t : S) :
    run invoke ownType inst r s = .ok t ↔ Body invoke ownType inst r s t := by
  unfold run Body
  constructor
  · cases h : DropFields.finish (calls invoke ownType inst) s r with
    | error => intro e; cases e
    | ok out =>
      intro e; cases e
      exact ⟨_,(DropAgreement.checked ..).mp h⟩
  · rintro ⟨xs,plan,exec⟩
    rw [(DropAgreement.checked _ _ _ s r (xs,t)).mpr ⟨plan,exec⟩]; rfl

-- spec: values.drop.contract values.drop.derive
def stage (r : DropFields.Receiver V) : Stage S S Unit :=
  Stage.ofDecision (run invoke ownType inst r) (Body invoke ownType inst r)
    (ran invoke ownType inst r)

-- spec: values.drop.contract values.drop.call values.drop.derive
theorem whole (c : Contract) (v : V) (fields : List (Duty × V)) (s t : S) :
    let method := stage invoke ownType inst (.intact v fields)
    let enter : Invoke V S := fun _ _ => method
    execute enter s (.concrete .derived (some c)) (.whole .supplied v) =
        .ok ⟨.supplied c,v,.moved,t⟩ ↔
      Body invoke ownType inst (.intact v fields) s t := by
  dsimp only
  rw [executed]
  exact ⟨fun h => h.2.2.2, fun h => ⟨.supplied,rfl,rfl,h⟩⟩

-- spec: values.drop.contract values.drop.call values.open.owned
theorem open_fields (b : List V → V) (fs : List (Tree V)) (s t : S) :
    (∃ xs, (CleanupRun.pipeline (calls invoke ownType inst) s).check
      (.opened .supplied none b fs) = .ok (xs,t)) ↔
    Body invoke ownType inst (.opened b fs) s t := by
  unfold Body
  apply exists_congr
  intro xs
  exact DropAgreement.checked _ _ _ s (.opened b fs) (xs,t)

-- spec: values.drop.contract values.drop.derive values.drop.call
theorem one_result {r : DropFields.Receiver V} {s t u : S}
    (a : Body invoke ownType inst r s t) (b : Body invoke ownType inst r s u) :
    t = u := (stage invoke ownType inst r).unique (i := s) a b

end Reference.Validity.DropSupply
