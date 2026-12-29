import Reference.Validity.TailDisputes

namespace Reference.Validity.TailControls
open TailEntry TailCompare TailJoin TailCases TailPipeline TailBind TailDisputes
open TailBody TailBlock JoinFactExamples

-- spec: fn.contract.tail
def held := {block 1 [ticket,tokenFact,plainFact] with before.holes :=
  [(1,.rigid 77),(2,.rigid 42),(3,.rigid 42)]}

-- spec: fn.contract.tail
theorem taken_first :
    (across held).1 = [(ticket,.fill 2),(tokenFact,.stay),(plainFact,.pass)] ∧
    (across held).2.holes = [(1,.rigid 77),(3,.rigid 42)] ∧
    hand (fun _ => some 4) (.named [(4,7)]) {held with entries := [ticket]} = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: fn.contract.tail
theorem transitive :
    gives {block 1 [ticket,tokenFact,{plainFact with form.ty := .ref (.earlier tokenFact.key)}]
      with before.holes := [(2,.rigid 42)]} = [] := rfl

-- spec: fn.contract.tail
theorem same_index :
    gives {block 1 [ticket,{ticket with key := (.other,1)}]
      with before.holes := [(2,.rigid 42)]} = [{ticket with key := (.other,1)}] := rfl

-- spec: fn.contract.tail
theorem expired :
    gives {block 1 [{ticket with form.ty := .ref (.key 3)},
       TailCases.same 1 (.ref (.finalOf 7)),plainFact]
      with frame.keys := [3],frame.ends := [7]} = [plainFact] ∧
    gives {block 1 [{ticket with form.ty := .ref (.key 4)},TailCases.same 1 (.ref (.finalOf 8))]
      with frame.keys := [3],frame.ends := [7]} =
      [{ticket with form.ty := .ref (.key 4)},TailCases.same 11 (.ref (.finalOf 8))] :=
  ⟨rfl,rfl⟩

-- spec: fn.contract.tail.branches
def writes (field : Nat) (i : Nat) :=
  branch ⟨.branch,[.write ⟨4,[field]⟩]⟩
    (block i [TailCases.same i (.ref (.read ⟨4,[0]⟩)),ticket])

-- spec: fn.contract.tail.branches
theorem writes_matter :
    one [writes 0 1,writes 1 2] = boundAs ticket ∧
    one [writes 1 2,writes 0 1] = boundAs ticket ∧
    one [writes 1 2,writes 2 1] = .error () ∧
    finish 9 labels (.positional [5,7]) [writes 1 2,writes 2 1] =
      .ok (some [.localEntry (TailCases.same 9 (.ref (.read ⟨4,[0]⟩))) (some 5),
        .localEntry ticket (some 7)]) := ⟨rfl,rfl,rfl,rfl⟩

-- spec: fn.contract.tail.branches
theorem modes_order :
    one [arm 1 [ticket],arm 2 [{ticket with form.mode := .exclusive}]] = .error () ∧
    one [arm 1 [ticket,second],arm 2 [second,ticket]] = .error () ∧
    one [arm 1 [ticket,{ticket with key := (.other,1)}],arm 2 [ticket]] = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: fn.contract.tail.branches
theorem first_live :
    finish 9 labels (.positional [1,2]) [branch ⟨.aborted,[]⟩ (block 3 []),
        arm 1 [ticket,plainFact],arm 2 [plainFact,ticket]] =
      .ok (some [.localEntry ticket (some 1),.localEntry plainFact (some 2)]) ∧
    finish 9 labels (.positional [1,2]) [arm 2 [plainFact,ticket],arm 1 [ticket,plainFact]] =
      .ok (some [.localEntry plainFact (some 1),.localEntry ticket (some 2)]) ∧
    one [branch ⟨.returned,[]⟩ (block 3 [ticket])] = .ok none :=
  ⟨rfl,rfl,rfl⟩

-- spec: fn.contract.tail.branches
def annotate (path : List Context) := decideSite ⟨path,false,7,some [1]⟩

-- spec: fn.contract.tail.branches
theorem boundaries :
    annotate [.blockLast,.usingLast,.matchArm,.ifArm,.group] = .ok (.checkReturn 7 (some [1])) ∧
    annotate [.blockLast,.operand] = .error () ∧
    annotate [.loop,.blockLast] = .error () ∧
    annotate [.labeled] = .error () ∧ annotate [.trying] = .error () ∧
    annotate [.closure] = .error () ∧ annotate [.statement] = .error () ∧
    annotate [.ifNoElse] = .error () := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.TailControls
