import Reference.Validity.MatchChoice
import Reference.Validity.ArrivalExamples

/-! Project ownership at arm entry to the join when each body
falls through without restoring the scrutinee. A nonplain place
with a moving arm is gone on every constructor arm. -/
namespace Reference.Validity.MatchArrival
open MatchMove MatchPlan ArrivalShape ArrivalMerge ArrivalPlan

-- spec: values.match.move
theorem gone (r : Reading) (arms : List Pattern) (a : Pattern)
    (testing : tests a = true) (trigger : ∃ b ∈ arms, Binds b)
    (accepted : Action r .nonplain arms a u) :
    u.source = .moved := by
  have takes : Moves r .nonplain arms a := .inr (.inr ⟨rfl,trigger,.inr testing⟩)
  exact (accepted.2.resolve_right fun k => k.1 takes).2.1

-- spec: values.match.move values.open.join
theorem common (r : Reading) (arms : List Pattern)
    (trigger : ∃ b ∈ arms, Binds b) (xs : List Pattern)
    (proper : ∀ a ∈ xs, tests a = true)
    (ok : Each (Action r .nonplain arms) xs ys) :
    ys.map Out.source = xs.map (fun _ => Shape.moved) := by
  induction ok with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons,List.map_cons,gone r arms _ (proper _ List.mem_cons_self) trigger h,
        ih (fun a m => proper a (.tail _ m))]

-- spec: values.match.move values.open.join
theorem merge_all (r : Reading) (arms : List Pattern) (p : Policy)
    (trigger : ∃ b ∈ arms, Binds b) (proper : ∀ a ∈ arms, tests a = true)
    (ok : all r .nonplain arms = .ok ys) :
    merge p (ys.map Out.source) = .ok (some .moved) := by
  rw [common r arms trigger arms proper ((every ..).mp ok),merged]
  obtain ⟨a,m,_⟩ := trigger
  refine .inr (.inl ⟨.moved,⟨?_,?_⟩,rfl⟩)
  · simpa using List.ne_nil_of_mem m
  · simp

-- spec: values.match.move values.open.join
def project (r : Reading) (o : Origin) (p : Policy) (arms : List Pattern) :
    Except Unit Plan := do
  let outputs ← all r o arms
  (check p (outputs.map (fun u => some u.source))).mapError (fun _ => ())

-- spec: values.match.move values.open.join
theorem projected (r : Reading) (o : Origin) (p : Policy) (arms : List Pattern) (q : Plan) :
    project r o p arms = .ok q ↔
      ∃ os, Each (Action r o arms) arms os ∧ Valid p (os.map (fun u => some u.source)) q := by
  rw [project,bind_ok]
  refine exists_congr fun os => ?_
  rw [every,← checked]
  cases check p (os.map (fun u => some u.source)) <;> simp [Except.mapError]

-- spec: values.match.move values.open.join
def stage (r : Reading) (o : Origin) (p : Policy) : Stage (List Pattern) Plan Unit :=
  Stage.ofDecision (project r o p)
    (fun arms q => ∃ os, Each (Action r o arms) arms os ∧
      Valid p (os.map (fun u => some u.source)) q)
    (projected r o p)

-- spec: values.match.move values.open.join
def maybe : List Pattern := [.inspect [⟨1,.supplied,true⟩],.inspect []]

-- spec: values.match.move values.open.join
theorem constructor_arms :
    project .everyArm .nonplain ⟨.freeLocal,.supplied⟩ maybe = .ok ArrivalExamples.noValue ∧
    project .keepWildcard .nonplain ⟨.freeLocal,.supplied⟩ maybe = .ok ArrivalExamples.noValue ∧
    ArrivalAccess.run false [.byValue] = .error () := by
  have cleared (r : Reading) : all r .nonplain maybe =
      .ok [⟨.moved,[1],[]⟩,⟨.moved,[],[]⟩] := by
    cases r <;> simp [all,maybe,commit,moves,binds,fields,tests,triggers,names,
      release,FieldCleanup.prepare,leftovers,ignored,FieldCleanup.plan,ScopeEnd.free,
      FieldVisits.gather] <;> rfl
  rw [project,project,cleared,cleared]
  exact ⟨rfl,rfl,rfl⟩

end Reference.Validity.MatchArrival
