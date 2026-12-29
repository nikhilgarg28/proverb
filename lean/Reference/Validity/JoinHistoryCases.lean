import Reference.Validity.JoinBridge

/-! Run both phases. In this fixture a snapshot argument is a
numeral. A proof token pairs the exact proposition with a path ID.
The test judgment checks the first component and never consults
the other arm's evidence. -/
namespace Reference.Validity.JoinHistoryCases
open JoinOrigin JoinFrame JoinParameter JoinSend
open JoinCases (root)
open JoinFactFresh JoinFactMerge

-- spec: elab.join
def prop {A : Type} (v : VersionRead.Tree A) : VersionRead.Tree A := .app (.rigid 9) v

-- spec: elab.join
def q : Fact := prop (.ref root)

-- spec: elab.join
def exactArg (ty x : Term) :=
  match ty,x with
  | .rigid 1000,.rigid _ => true
  | t,.app a (.rigid _) => decide (a = t)
  | _,_ => false

-- spec: elab.join
def checker (ty x : Term) : Stage Unit Unit Unit :=
  Stage.ofDecision (fun _ => if exactArg ty x then Except.ok (ε := Unit) () else .error ())
    (fun _ _ => exactArg ty x = true) (by rintro _ ⟨⟩; rw [guard_success]; simp)

-- spec: elab.join
def setup : JoinSend.Setup :=
  ⟨⟨[root],⟨[0],fun _ => q,fun _ => []⟩,⟨[],[],[]⟩,fun _ => true⟩,
   [⟨0,⟨.freeLocal,.plain⟩⟩],⟨fun _ => some 1000,[]⟩,
   ⟨fun _ => some (.rigid 0),fun _ => 1000,fun _ => 0⟩,
   fun ps => ⟨fun _ => if ps.isEmpty then .rigid 0 else .ref (.content 0),fun _ => .rigid 1000⟩⟩

-- spec: elab.join
def arm (id n saved : Nat) (events : List Event) (exit : End := .branch) :
    Arm (JoinSend.Site Unit) :=
  ⟨exit,events,⟨{setup.before with contents := fun _ => some (.rigid n)},fun _ => none,(),
    ⟨fun _ _ => .rigid saved,fun _ => .app (prop (.rigid saved)) (.rigid id),
      fun _ => .app (prop (.rigid n)) (.rigid id)⟩⟩⟩

-- spec: elab.join
def writes : Event := .write ⟨0,true,[]⟩

-- spec: elab.join
def readout (r : Option (JoinBridge.Output Unit)) :=
  r.map fun o => (o.program.header.sig.listed,o.program.header.sig.parameters,
    o.program.edges.map fun e => e.jump.args)

-- spec: elab.join
def trial (xs : List (Arm (JoinSend.Site Unit))) (later : List ArrivalAccess.Use := []) :=
  ((JoinBridge.pipeline setup checker (fun _ => [later])).check xs).map readout

-- spec: elab.join logic.kept core.check.join
theorem earlier :
    trial [arm 1 5 1 [writes,.assign 0,writes],arm 2 0 0 []] =
      .ok (some ([root],[.rigid 1000,prop (.ref (.arg 0))],
        [[.rigid 1,.app (prop (.rigid 1)) (.rigid 1)],
         [.rigid 0,.app (prop (.rigid 0)) (.rigid 2)]])) := rfl

-- spec: elab.join logic.kept core.check.join
theorem updated :
    trial [arm 1 10 10 [.assign 0,writes] .broken,arm 2 4 4 [.assign 0,writes]] =
      .ok (some ([root],[prop (.ref (.content 0))],
        [[.app (prop (.rigid 10)) (.rigid 1)],[.app (prop (.rigid 4)) (.rigid 2)]])) ∧
    trial [arm 1 10 10 [.assign 0,writes],arm 2 4 3 [.assign 0,writes]] =
      .error (.inr ()) := ⟨rfl,rfl⟩

-- spec: elab.join logic.facts.exits core.check.join
theorem common :
    trial [arm 1 10 0 [.learn .condition q,writes],arm 2 4 0 [.learn .promised q,writes]] =
      .ok (some ([root],[prop (.ref (.content 0))],
        [[.app (prop (.rigid 10)) (.rigid 1)],[.app (prop (.rigid 4)) (.rigid 2)]])) ∧
    trial [arm 1 10 0 [writes,.learn .condition q],arm 2 4 0 [.learn .promised q,writes]] =
      .ok (some ([root],[],[[],[]])) := ⟨rfl,rfl⟩

-- spec: elab.join
def gone : Arm (JoinSend.Site Unit) :=
  let a := arm 0 0 0 [writes]
  {a with site.store.contents := fun _ => none}

-- spec: elab.join values.open.join core.check.join
theorem unavailable :
    trial [gone,arm 1 0 0 []] = .ok (some ([],[],[[],[]])) ∧
    trial [gone,arm 1 0 0 []] [.read] = .error (.inl ()) ∧
    trial [gone,arm 1 0 0 []] [.borrow] = .error (.inl ()) ∧
    trial [gone,arm 1 0 0 []] [.byValue] = .error (.inl ()) ∧
    trial [gone,arm 1 0 0 []] [.initialize,.read] = .ok (some ([],[],[[],[]])) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: elab.join logic.kept
theorem leave :
    trial [arm 1 1 1 [.assign 0,writes] .returned,arm 2 0 0 []] =
      .ok (some ([],[prop (.rigid 0)],[[.app (prop (.rigid 0)) (.rigid 2)]])) ∧
    trial [arm 1 1 1 [.assign 0,writes] .returned,arm 2 0 0 [] .aborted] =
      .ok none := ⟨rfl,rfl⟩

end Reference.Validity.JoinHistoryCases
