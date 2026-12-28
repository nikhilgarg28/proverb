import Reference.Validity.OpenedHome
import Reference.Validity.LoanRestore

/-! Judgment inputs from values-open, values-fresh-field, values-drop
and the four direct Core examples in RFC 0114. Numbers label values.
List append makes the order and multiplicity of calls observable. -/
namespace Reference.Validity.ExitExamples
open ScopeEnd FieldCleanup ImplicitPack

-- spec: values.open.owned values.drop.fields-out
def record (n : Nat) : Stage (List Nat) (List Nat) Unit :=
  Stage.ofDecision (fun s => Except.ok (ε := Unit) (s ++ [n]))
    (fun s t => s ++ [n] = t) (by intros; simp)

-- spec: values.open.owned values.drop.fields-out
def trace : CleanupRun.Calls Nat (List Nat) := ⟨record,record⟩

-- spec: values.open.owned values.open.close
theorem copied (v : Nat) :
    let t := Tree.whole .own v
    close ⟨.drop,t⟩ = .ok (.drop,t) ∧ plan t = some [.own v] := by
  simp [close,pack,install,plan]

-- spec: values.open.owned values.open.close core.check.end core.check.return
theorem put_back :
    let t := Tree.opened .own none List.sum [.whole .plain 6,.whole .plain 5]
    close ⟨.drop,t⟩ = .ok (.drop,.whole .own 11) ∧
    plan t = some [.own 11] ∧ ¬ Clean t ∧
    ScopeReturn.Ready ⟨[CleanupEnd.residue t],[],[],[]⟩ := by
  refine ⟨?_,?_,nested_drop .here,?_,fun _ m => (by cases m),rfl,rfl⟩
  · simp [close,pack,FieldVisits.gather,install]
  · simp [plan,free,pack,FieldVisits.gather]
  · intro f m
    rw [List.mem_singleton.mp m,CleanupEnd.residue,ite_eq_left rfl]
    exact .moved

-- spec: values.open.close values.open.borrowed
theorem push (v : Nat) :
    let t := Tree.opened .supplied none (fun vs => vs.sum) [.whole .supplied v]
    LoanRestore.release (.ordinary t) = .ok (.whole .supplied v) := by
  simp [LoanRestore.release,close,pack,FieldVisits.gather,install,Except.map]

-- spec: values.open.owned values.drop.call
theorem old_value (n : Nat) :
    let doc := Tree.opened .supplied none List.sum [.moved,.whole .own n,.whole .plain 3]
    (CleanupRun.pipeline trace []).check doc = .ok ([.own n,.plain 3],[n]) := by
  rw [CleanupRun.elaborated]
  refine ⟨(planned ..).mp ?_,.own rfl (.plain .nil)⟩
  simp [plan,free,FieldVisits.gather]

-- spec: values.open.owned core.check.end core.check.return
def guard (d : Duty) : Tree Nat := .opened d none List.sum [.moved,.whole .plain 1]

-- spec: values.open.owned core.check.end core.check.return
theorem lost_field :
    plan (guard .own) = none ∧ ¬ Clean (guard .own) ∧
    ¬ ScopeReturn.Ready ⟨[guard .own],[],[],[]⟩ ∧
    ¬ ∃ g, finish 0 (ScopeReturn.frame (V := Nat) ⟨[guard .own],[],[],[]⟩) = .ok g := by
  have bad : ¬ Clean (guard .own) := nested_drop .here
  refine ⟨?_,bad,fun h => bad (h.1 _ (List.mem_cons_self ..)),?_⟩
  · simp [guard,plan,pack,FieldVisits.gather,free]
  · rintro ⟨_,h⟩
    obtain ⟨t,m,ht⟩ := ((finished ..).mp h).1
    exact bad ((Option.some.inj m : guard .own = t).symm ▸ ht)

-- spec: core.check.end core.check.return
theorem inside_box :
    let box := Tree.opened .supplied none List.sum [guard .own]
    ¬ ScopeReturn.Ready ⟨[box],[],[],[]⟩ ∧ ScopeReturn.Ready ⟨[guard .plain],[],[],[]⟩ := by
  refine ⟨fun h => nested_drop (.child (List.mem_cons_self ..) .here)
    (h.1 _ (List.mem_cons_self ..)),?_,fun _ m => (by cases m),rfl,rfl⟩
  intro t m
  rw [List.mem_singleton.mp m]
  refine .openFields (by decide) (fun _ bad => by cases bad) ?_
  intro f m
  rcases List.mem_cons.mp m with rfl | mem
  · exact .moved
  · rw [List.mem_singleton.mp mem]; exact .plain

-- spec: values.drop.fields-out values.drop.fields core.check.drop-def
theorem nested :
    let left := DropFields.Receiver.intact 0 [(.supplied,1),(.supplied,2)]
    let page := Tree.opened .supplied none List.sum [.moved,.whole .own 2,.whole .plain 7]
    let other := Tree.opened .supplied none List.sum [.whole .own 4,.moved,.whole .plain 7]
    let pair := Tree.opened .supplied none List.sum [.whole .own 3,other]
    let taken := DropFields.Receiver.opened List.sum [page,pair]
    DropFields.finish trace [] left = .ok ([.supplied 1,.supplied 2],[1,2]) ∧
    DropFields.finish trace [] taken = .ok
      ([.own 2,.plain 7,.own 3,.own 4,.plain 7],[2,3,4]) := by
  constructor
  · rw [DropFields.finish,CleanupRun.elaborated]
    refine ⟨(planned ..).mp ?_,.supplied rfl (.supplied rfl .nil)⟩
    simp [DropFields.body,DropFields.fields,plan,free,FieldVisits.gather]
  · rw [DropFields.finish,CleanupRun.elaborated]
    refine ⟨(planned ..).mp ?_,.own rfl (.plain (.own rfl (.own rfl (.plain .nil))))⟩
    simp [DropFields.body,plan,free,FieldVisits.gather]

-- spec: values.drop.fields-out values.drop.call
theorem repeated (v : Nat) :
    DropFields.finish trace [] (.intact v [(.own,v),(.own,v)]) = .ok ([.own v,.own v],[v,v]) := by
  rw [DropFields.finish,CleanupRun.elaborated]
  refine ⟨(planned ..).mp ?_,.own rfl (.own rfl .nil)⟩
  simp [DropFields.body,DropFields.fields,plan,free,FieldVisits.gather]

-- spec: values.drop.fields-out core.check.drop-def
theorem whole_ticket :
    ¬ ∃ out, DropFields.finish trace [] (.intact 0 [(.linear,7)]) = .ok out :=
  DropFields.live_linear trace [] _ (v := 7) (List.mem_cons_self ..)

/- Site zero gives a permission. A later site borrows it. -/
-- spec: values.drop.fields-out values.drop.call
def permission : Nat → Stage Bool Bool Unit
  | 0 => Stage.ofDecision (fun _ => Except.ok (ε := Unit) true)
      (fun _ t => true = t) (by intros; simp)
  | _ + 1 => Stage.ofDecision (fun b => if b then .ok true else .error ())
      (fun s t => s = true ∧ t = true) (by intro s t; cases s <;> simp [eq_comm])

-- spec: values.drop.fields-out values.drop.call
theorem handoff :
    let calls : CleanupRun.Calls Nat Bool := ⟨permission,permission⟩
    DropFields.finish calls false (.intact 9 [(.own,0),(.supplied,1)]) =
      .ok ([.own 0,.supplied 1],true) ∧
    ¬ ∃ out, DropFields.finish calls false (.intact 9 [(.supplied,1),(.own,0)]) =
      .ok out := by
  dsimp only
  constructor
  · rw [DropFields.finish,CleanupRun.elaborated]
    refine ⟨(planned ..).mp ?_,.own rfl (.supplied ⟨rfl,rfl⟩ .nil)⟩
    simp [DropFields.body,DropFields.fields,plan,free,FieldVisits.gather]
  · rintro ⟨out,ok⟩
    rw [DropFields.finish,CleanupRun.elaborated,← planned] at ok
    obtain ⟨eq,run⟩ := ok
    simp [DropFields.body,DropFields.fields,plan,free,FieldVisits.gather] at eq
    rw [← eq] at run
    cases run with
    | supplied first => exact Bool.false_ne_true first.1

end Reference.Validity.ExitExamples
