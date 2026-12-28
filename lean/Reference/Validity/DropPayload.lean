import Reference.Validity.DropDeclaration
import Reference.Validity.ScopeReturn

/-! Authorization for an arm which actually takes the payload by value.
The enclosing analysis determines the binding mode. Merely inspecting
the tag, including a nullary arm, does not request this transformation.
A place is its resolved root and a (possibly empty) path within it. -/
namespace Reference.Validity.DropPayload
open ScopeEnd DropFields

variable {V S : Type}

-- spec: values.drop.fields core.check.case
structure Arm (V : Type) where
  duty : Duty
  receiver : Option Nat
  root : Nat
  path : List Nat
  payload : List (Duty × V)

-- spec: values.drop.fields core.check.case
structure Taken (V : Type) where
  source : Receiver V
  locals : List (Tree V)

-- spec: values.drop.fields core.check.case
def Allowed (a : Arm V) :=
  a.duty = .own → a.receiver = some a.root ∧ a.path = []

-- spec: values.drop.fields core.check.case
def transfer (a : Arm V) : Except Unit (Taken V) :=
  if a.duty != .own || (decide (a.receiver = some a.root) && a.path.isEmpty) then
    .ok ⟨.matched,a.payload.map (fun x => .whole x.1 x.2)⟩
  else .error ()

-- spec: values.drop.fields core.check.case
def Transfers (a : Arm V) (o : Taken V) :=
  Allowed a ∧ o.source = .matched ∧
    o.locals = a.payload.map (fun x => .whole x.1 x.2)

-- spec: values.drop.fields core.check.case
theorem transferred (a : Arm V) (o : Taken V) :
    transfer a = .ok o ↔ Transfers a o := by
  have guard : (a.duty != .own || (decide (a.receiver = some a.root) && a.path.isEmpty)) =
      true ↔ Allowed a := by
    unfold Allowed
    cases a.duty <;> simp
  unfold transfer Transfers
  split
  · rename_i h
    constructor
    · intro ok
      cases ok
      exact ⟨guard.mp h,rfl,rfl⟩
    · rcases o with ⟨r,fs⟩
      rintro ⟨_,hr,hf⟩
      dsimp only at hr hf
      subst r fs; rfl
  · rename_i bad
    exact iff_of_false (by intro h; cases h) (fun h => bad (guard.mpr h.1))

-- spec: values.drop.fields core.check.case
def stage (V : Type) : Stage (Arm V) (Taken V) Unit :=
  Stage.ofDecision transfer Transfers transferred

-- spec: values.drop.fields values.drop.fields-out core.check.case
theorem empty_after (a : Arm V) (ok : transfer a = .ok o)
    (c : CleanupRun.Calls V S) (s : S) :
    DropFields.finish c s o.source = .ok ([],s) ∧ o.locals.length = a.payload.length := by
  obtain ⟨_,hr,hf⟩ := (transferred ..).mp ok
  rw [hr,hf,List.length_map]
  exact ⟨matched c s,rfl⟩

-- spec: values.drop.fields values.drop.discharges core.check.case core.check.return
theorem still_owed (a : Arm V) (ok : transfer a = .ok o) (m : (Duty.linear,v) ∈ a.payload) :
    Tree.whole .linear v ∈ o.locals ∧
      ¬ ScopeReturn.Ready ⟨o.locals,mutables,linear,holds⟩ := by
  have mem : Tree.whole .linear v ∈ o.locals := by
    rw [((transferred ..).mp ok).2.2]
    exact List.mem_map.mpr ⟨_,m,rfl⟩
  exact ⟨mem,fun h => by cases h.1 _ mem⟩

-- spec: values.drop.fields core.check.case
theorem self_only (owner : Option Nat) (x : Nat) (path : List Nat) (fs : List (Duty × V)) :
    (∃ o, transfer ⟨.own,owner,x,path,fs⟩ = .ok o) ↔ owner = some x ∧ path = [] := by
  simp only [transferred]
  exact ⟨fun ⟨_,h,_,_⟩ => h rfl,fun h => ⟨⟨_,_⟩,fun _ => h,rfl,rfl⟩⟩

end Reference.Validity.DropPayload
