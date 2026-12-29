import Reference.Validity.JoinSend

/-! Source availability is settled before invoking any Core judgment.
A use history contains whole-local operations on one path after a
merge. Field access to an opened record has its separate component
judgment. Assignment legality and scope are checked at each site. -/
namespace Reference.Validity.JoinSource
open JoinSignature JoinOrigin JoinRows ArrivalAccess JoinSend

-- spec: elab.join
abbrev Uses := Nat → List (List Use)

-- spec: elab.join
def safe (uses : Uses) (r : Row) :=
  match r.2 with
  | some .moved => (uses r.1).all fun path => (run false path).isOk
  | _ => true

-- spec: elab.join values.open.join
def Allowed (uses : Uses) (rs : List Row) :=
  ∀ k, (k,some ArrivalShape.Shape.moved) ∈ rs →
    ∀ path ∈ uses k, ∃ b, History false path b

-- spec: elab.join values.open.join
theorem checked (uses : Uses) (rs : List Row) : rs.all (safe uses) = true ↔ Allowed uses rs := by
  have rule (path : List Use) : (run false path).isOk = true ↔ ∃ b, History false path b := by
    simp only [← ran]
    cases run false path <;> simp [Except.isOk,Except.toBool]
  rw [List.all_eq_true]
  constructor
  · intro h k m path mem
    exact (rule path).mp (List.all_eq_true.mp
      (show ((uses k).all fun p => (run false p).isOk) = true from h _ m) path mem)
  · rintro h ⟨k,_|(_|_|_)⟩ m <;> try rfl
    exact List.all_eq_true.mpr (fun path mem => (rule _).mpr (h k m path mem))

-- spec: elab.join
structure Output where
  rows : List Row
  plan : Option Plan

variable {S : Type} (d : Setup) (uses : Uses) (xs : List (Arm (Site S)))

-- spec: elab.join
def prepare : Except Unit Output := do
  let rs ← infer .ordinary d.locals ⟨[],[]⟩ (jumps [] xs)
  if rs.all (safe uses) then .ok ⟨rs,signature d.source rs xs⟩ else .error ()

-- spec: elab.join
def Valid (o : Output) :=
  Each (Class .ordinary (jumps [] xs)) d.locals o.rows ∧
    Allowed uses o.rows ∧ JoinSignature.Valid d.source o.rows xs o.plan

-- spec: elab.join
theorem prepared (o : Output) : prepare d uses xs = .ok o ↔ Valid d uses xs o := by
  simp only [prepare,bind_ok,inferred,Inferred,List.not_mem_nil,false_implies,implies_true,
    and_true,guard_success,checked,Except.ok.injEq,Valid]
  constructor
  · rintro ⟨rs,ok,s,rfl⟩; exact ⟨ok,s,(decided ..).mp rfl⟩
  · rcases o with ⟨rs,sig⟩
    rintro ⟨ok,s,plan⟩
    exact ⟨_,ok,s,by rw [(decided ..).mpr plan]⟩

-- spec: elab.join
def stage : Stage (List (Arm (Site S))) Output Unit :=
  Stage.ofDecision (prepare d uses) (Valid d uses) (prepared d uses)

-- spec: elab.join values.open.join
theorem blocked {rs : List Row} {k : Nat} (gone : (k,some ArrivalShape.Shape.moved) ∈ rs)
    (start rest : List Use) (no : Use.initialize ∉ start)
    (u : Use) (bad : u = .read ∨ u = .borrow ∨ u = .byValue)
    (m : (start ++ u::rest) ∈ uses k) : ¬ Allowed uses rs := by
  intro ok
  obtain ⟨b,h⟩ := ok k gone _ m
  have r := (ran ..).mpr h
  rw [until_init _ _ no _ bad] at r
  cases r

-- spec: elab.join values.open.join
theorem before_core (h : Each (Class .ordinary (jumps [] xs)) d.locals rs)
    (bad : ¬ Allowed uses rs) : prepare d uses xs = .error () := by
  have eq := (inferred .ordinary d.locals ⟨[],[]⟩ (jumps [] xs) rs).mpr
    ⟨h,by simp⟩
  have no := Bool.eq_false_iff.mpr (fun g => bad ((checked uses rs).mp g))
  rw [prepare,eq]; simp [bind,Except.bind,no]

end Reference.Validity.JoinSource
