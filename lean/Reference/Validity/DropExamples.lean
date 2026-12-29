import Reference.Validity.DropTransfer
import Reference.Validity.DropPayload

/-! Selected declaration and call-site projections from chapter 49.
Permission identities 0, 1 and 2 denote Globals, Abort and the arena.
The sample calls only borrow and return no permissions. -/
namespace Reference.Validity.DropExamples
open DropDeclaration DropStatus DropAgreement ScopeEnd

-- spec: values.drop.fields values.drop.discharges
def written : Policy := ⟨false,true,false⟩

-- spec: values.drop.fields values.drop.discharges
def automatic : Policy := ⟨false,false,false⟩

-- spec: values.drop.fields values.drop.call
def file : Contract := ⟨[0,1],[],true⟩

-- spec: values.drop.fields values.drop.call
def arena : Contract := ⟨[],[2],true⟩

-- spec: values.drop.fields values.drop.call
def covers (c : Contract) (s : List Nat) : Prop :=
  ∀ n ∈ c.sharedParts ++ c.mutableParts, n ∈ s

-- spec: values.drop.fields values.drop.call
def borrow (c : Contract) (s : List Nat) : Except Unit (List Nat) :=
  if (c.sharedParts ++ c.mutableParts).all (fun n => s.any (fun x => decide (x = n))) then .ok s
  else .error ()

-- spec: values.drop.fields values.drop.call
theorem borrowed (c : Contract) (s t : List Nat) :
    borrow c s = .ok t ↔ covers c s ∧ s = t := by
  unfold borrow covers
  split <;> rename_i h <;> simp only [List.all_eq_true,List.any_eq_true,decide_eq_true_eq,exists_eq_right] at h
  · exact ⟨fun e => ⟨h,Except.ok.inj e⟩,fun e => congrArg Except.ok e.2⟩
  · exact iff_of_false (by intro e; cases e) (fun e => h e.1)

-- spec: values.drop.fields values.drop.call
def call (c : Contract) : Stage (List Nat) (List Nat) Unit :=
  Stage.ofDecision (borrow c) (fun s t => covers c s ∧ s = t) (borrowed c)

-- spec: values.drop.fields values.drop.call
def invoke : CoreDrop.Route → Nat → Stage (List Nat) (List Nat) Unit
  | .written c,_ | .supplied c,_ | .dictionary _ c,_ => call c

-- spec: values.drop.fields values.drop.call
def environment (c : Contract) :=
  calls invoke (fun _ => c) (fun _ => .concrete c)

-- spec: values.drop.fields values.drop.discard
theorem undeclared :
    classify (some file) = .conditional ∧
    check ⟨[.resolved false,.resolved true],automatic⟩ = .error () ∧
    check ⟨[.resolved false,.resolved true],written⟩ = .ok written ∧
    check ⟨[.markedParameter 0,.resolved true],automatic⟩ = .ok automatic :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: values.drop.fields
def session : DropFields.Receiver Nat := .intact 3 [(.own,3),(.plain,4)]

-- spec: values.drop.fields values.drop.call
theorem covered :
    DropFields.finish (environment file) [0,1] session = .ok ([.own 3,.plain 4],[0,1]) := by
  rw [DropFields.finish,CleanupRun.elaborated]
  refine ⟨(FieldCleanup.planned ..).mp ?_,.own ⟨?_,rfl⟩ (.plain .nil)⟩
  · simp [session,DropFields.body,DropFields.fields,FieldCleanup.plan,ScopeEnd.free,FieldVisits.gather]
  · exact fun _ h => h

-- spec: values.drop.fields values.drop.call
theorem uncovered : ¬ ∃ o, DropFields.finish (environment file) [1] session = .ok o := by
  rintro ⟨o,ok⟩
  rw [DropFields.finish,CleanupRun.elaborated,← FieldCleanup.planned] at ok
  obtain ⟨e,h⟩ := ok
  simp [session,DropFields.body,DropFields.fields,FieldCleanup.plan,ScopeEnd.free,
    FieldVisits.gather] at e
  rw [← e] at h
  cases h with
  | own first =>
    have bad : 0 ∈ [1] := first.1 0 (List.mem_cons_self ..)
    have h := List.mem_singleton.mp bad
    cases h

-- spec: values.drop.fields values.drop.call
theorem recursive :
    check ⟨[.resolved false],written⟩ = .ok written ∧
    DropFields.finish (environment arena) [2] (.intact 1 [(.own,3)]) =
      .ok ([.own 3],[2]) := by
  refine ⟨rfl,?_⟩
  rw [DropFields.finish,CleanupRun.elaborated]
  refine ⟨(FieldCleanup.planned ..).mp ?_,.own ⟨?_,rfl⟩ .nil⟩
  · simp [DropFields.body,DropFields.fields,FieldCleanup.plan,ScopeEnd.free,FieldVisits.gather]
  · exact fun _ h => h

-- spec: values.drop.fields values.drop.discharges core.check.case
theorem seat (id : Nat) :
    let fs := [(Duty.linear,id)]
    let a : DropPayload.Arm Nat := ⟨.own,some 1,1,[],fs⟩
    check ⟨[.resolved false],written⟩ = .ok written ∧
    DropPayload.transfer a = .ok ⟨.matched,[.whole .linear id]⟩ ∧
    DropPayload.transfer {a with receiver := none} = .error () ∧
    DropPayload.transfer {a with path := [0]} = .error () ∧
    DropFields.finish (environment CoreDrop.empty) [] .matched = .ok ([],[]) ∧
    LinearHome.destruct EmptyTicket.visible (.whole (EmptyTicket.ticket id)) =
      .ok (.opened ⟨none,[]⟩) :=
  ⟨rfl,rfl,rfl,rfl,DropFields.matched ..,rfl⟩

-- spec: values.drop.discharges
theorem guard (v : Nat) :
    classify (some CoreDrop.empty) = .discard ∧
    FieldCleanup.plan (.whole (duty .written (some CoreDrop.empty)) v) = some [.own v] :=
  ⟨rfl,(DropStatus.call .written _ v).2⟩

-- spec: values.drop.discharges values.drop.fields
theorem ticket (k : Nat) :
    let value := EmptyTicket.ticket k
    let self := DropFields.Receiver.opened (fun _ => k) [.moved]
    LinearHome.move (.whole value) = .ok (.moved,value) ∧
    LinearHome.destruct EmptyTicket.visible (.whole value) = .ok (.opened ⟨none,[]⟩) ∧
    DropFields.finish (environment CoreDrop.empty) [] self = .ok ([],[]) ∧
    ¬ ∃ o, DropFields.finish (environment CoreDrop.empty) [] (.intact k [(.linear,k)]) = .ok o := by
  refine ⟨rfl,rfl,?_,DropFields.live_linear _ _ _ (v := k) (List.mem_cons_self ..)⟩
  rw [DropFields.finish,CleanupRun.elaborated]
  refine ⟨(FieldCleanup.planned ..).mp ?_,.nil⟩
  simp [DropFields.body,FieldCleanup.plan,ScopeEnd.free,FieldVisits.gather]

-- spec: values.drop.discharges
theorem conflict : check ⟨[.resolved true],⟨true,true,false⟩⟩ = .error () :=
  forbidden _ _ rfl (.inl rfl)

end Reference.Validity.DropExamples
