import Reference.Validity.MatchArrival

/-! Decided programs and the two conflicting readings of the
fallback. Each index identifies the root of one disjoint matched
part. Guards are shared observations, never an earlier transfer. -/
namespace Reference.Validity.MatchCases
open MatchMove MatchPlan MatchChoice ArrivalAccess

-- spec: values.match.move
def nested : Pattern := .inspect [⟨2,.linear,true⟩]
-- spec: values.match.move
def rest : Pattern := .inspect [⟨1,.linear,true⟩]
-- spec: values.match.move
def omitPart : Pattern := .inspect [⟨2,.linear,false⟩]
-- spec: values.match.move
def catchAll : Pattern := .wildcard 0 .linear
-- spec: values.match.move
def noneTag : Pattern := .inspect []

-- spec: values.match.move
theorem fresh :
    commit .everyArm .temporary [] (.inspect [⟨0,.own,false⟩,⟨1,.plain,true⟩]) =
      .ok ⟨.moved,[1],[.own 0]⟩ := by
  simp [commit,moves,fields,names,
    release,FieldCleanup.prepare,leftovers,ignored,FieldCleanup.plan,ScopeEnd.free,
    FieldVisits.gather] <;> rfl

-- spec: values.match.move
def plainPayload : Pattern := .inspect [⟨3,.plain,true⟩]

-- spec: values.match.move
theorem stack :
    commit .everyArm .plain [plainPayload,noneTag] noneTag = .ok ⟨.whole,[],[]⟩ ∧
    moves .everyArm .nonplain [nested,noneTag] noneTag = true ∧
    moves .everyArm .copy [plainPayload,noneTag] plainPayload = false := ⟨rfl,rfl,rfl⟩

-- spec: values.match.move
theorem guarded :
    choose .everyArm .temporary [⟨nested,true,false⟩,⟨rest,true,true⟩] =
      .ok ⟨.moved,[1],[]⟩ := by
  simp [rest,choose,pick,commit,moves,fields,names,
    release,FieldCleanup.prepare,leftovers,ignored,FieldCleanup.plan,ScopeEnd.free,
    FieldVisits.gather] <;> rfl

-- spec: values.match.move
theorem transfers :
    choose .everyArm .nonplain [⟨nested,true,true⟩,⟨rest,true,true⟩] =
      .ok ⟨.moved,[2],[]⟩ := by
  simp [nested,rest,choose,pick,commit,moves,binds,fields,tests,triggers,names,
    release,FieldCleanup.prepare,leftovers,ignored,FieldCleanup.plan,ScopeEnd.free,
    FieldVisits.gather] <;> rfl

-- spec: values.match.move
theorem unnamed :
    commit .everyArm .temporary [omitPart] omitPart = .error () :=
  MatchLinear.cannot_omit _ _ _ _ ⟨2,.linear,false⟩ List.mem_cons_self rfl rfl (.inl rfl)

-- spec: values.match.move
theorem ignored_part (r : Reading) (xs : List Pattern) (m : nested ∈ xs) :
    commit r .nonplain xs omitPart = .error () :=
  MatchLinear.cannot_omit _ _ _ _ ⟨2,.linear,false⟩ List.mem_cons_self rfl rfl
    (.inr (.inr ⟨rfl,⟨_,m,⟨2,.linear,true⟩,List.mem_cons_self,rfl⟩,.inr rfl⟩))

-- spec: values.match.move
theorem keep_and_return :
    commit .keepWildcard .nonplain [omitPart,nested,catchAll] omitPart = .error () ∧
    run false [.byValue] = .error () :=
  ⟨ignored_part _ _ (List.Mem.tail _ List.mem_cons_self),rfl⟩

-- spec: values.match.move
theorem ignored_keep :
    commit .everyArm .nonplain [omitPart,nested,catchAll] omitPart = .error () :=
  ignored_part _ _ (List.Mem.tail _ List.mem_cons_self)

-- spec: values.match.move
theorem abandoned :
    commit .everyArm .nonplain [omitPart,nested,noneTag] omitPart = .error () :=
  ignored_part _ _ (List.Mem.tail _ List.mem_cons_self)

-- spec: values.match.move
theorem reused :
    moves .everyArm .nonplain [nested,rest] nested = true ∧
    run false [.byValue] = .error () := ⟨rfl,rfl⟩

-- spec: values.match.move
theorem discarded :
    commit .keepWildcard .nonplain [nested,omitPart,catchAll] omitPart = .error () :=
  ignored_part _ _ List.mem_cons_self

-- spec: values.match.move
theorem duplicate : run true [.byValue,.byValue] = .error () := rfl

-- spec: values.match.move
theorem fallback :
    commit .everyArm .nonplain [nested,catchAll] catchAll = .error () ∧
    commit .keepWildcard .nonplain [nested,catchAll] catchAll = .ok ⟨.whole,[],[]⟩ := by
  refine ⟨?_,rfl⟩
  exact MatchLinear.cannot_omit _ _ _ _ ⟨0,.linear,false⟩ List.mem_cons_self rfl rfl
    ((moved ..).mp rfl)

end Reference.Validity.MatchCases
