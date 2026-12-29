import Reference.Validity.JoinCases

/-! The two sweep cases project the record under test. The loop
counter has its own independent local. The symbolic observation of
y, rather than its value on any selected path, decides the proof. -/
namespace Reference.Validity.JoinLoopCases
open JoinCases JoinLoop JoinResume JoinFrame JoinState JoinTarget VersionPath

-- spec: elab.join core.check.join core.check.loop
def writes (i : Nat) : List Place :=
  listing [root,x,y] [⟨0,true,[.field i []]⟩]

-- spec: elab.join core.check.join core.check.loop
def control (i : Nat) : Control := ⟨1,decl (writes i),decl (writes i)⟩

-- spec: core.check.join core.check.loop
def expect (p : Place) (v : Observation) : Stage Interface Unit Unit :=
  Stage.ofDecision (fun i => if i.read p = v then Except.ok (ε := Unit) () else .error ())
    (fun i _ => i.read p = v) (by rintro _ ⟨⟩; rw [guard_success]; simp)

-- spec: core.check.join core.check.loop
def retains := expect y (.available (.original (some (.rigid 1))))

-- spec: core.check.loop
def body (es : List (Transfer Unit)) : Stage Interface (Observation × List (Transfer Unit)) Unit :=
  Stage.ofDecision (fun i => Except.ok (ε := Unit) (i.read x,es))
    (fun i o => o.1 = i.read x ∧ o.2 = es)
    (by rintro i ⟨v,xs⟩; simp [eq_comm])

-- spec: elab.join core.check.join core.check.loop
def sweep (i : Nat) (next : Store) :=
  JoinSynthesis.build check (control i)
    (body [⟨1,.again,edge next⟩,⟨1,.leave,edge next⟩]) retains start

-- spec: elab.join core.check.join core.check.loop logic.version
theorem unwritten :
    sweep 0 (point 3 1) = .ok ⟨.available (.projection x []),(),[]⟩ ∧
    (atJoin check (decl [x]) retains).check [start,edge (point 3 1)] = .ok () ∧
    VersionPath.touches x y = false ∧ writes 0 = [x] := ⟨rfl,rfl,rfl,rfl⟩

-- spec: elab.join core.check.join core.check.loop logic.version
theorem written :
    sweep 1 (point 0 3) = .error () ∧ sweep 1 (point 0 1) = .error () ∧
    (atJoin check (decl [y]) retains).check [start,edge (point 0 3)] = .error (.inr ()) ∧
    VersionPath.touches y y = true ∧ writes 1 = [y] := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: core.check.join core.check.loop
theorem wrong_field :
    sweep 0 (point 3 4) = .error () ∧
    (atJoin check (decl [x]) retains).check [edge (point 3 4)] = .error (.inl ()) ∧
    agrees [root,x,y] [x] (point 0 1) {(point 3 1) with typeOf := fun _ => 9} = false ∧
    agrees [root,x,y] [x] (point 0 1) {(point 3 1) with access := fun _ => 0} = false :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: core.check.loop
def nested : Input Unit := ⟨start,[⟨1,.again,gone⟩]⟩

-- spec: core.check.loop
def outOfInner (input : Input Unit) : Except Unit (List (Transfer Unit)) := do
  let inner ← JoinLoop.loop check ⟨2,decl [],decl []⟩ input
  return inner.remaining

-- spec: core.check.loop
theorem outer_transfer :
    outOfInner nested = .ok [⟨1,.again,gone⟩] ∧
    (outOfInner nested >>= fun es => JoinLoop.loop check ⟨1,decl [],decl []⟩ ⟨start,es⟩) =
      .error () := ⟨rfl,rfl⟩

-- spec: core.check.join core.check.loop
def dependent := {decl [x] with sig.parameters :=
  [.ref (.content 0),.app (.ref (.arg 0)) (.rigid 6)]}

-- spec: core.check.join core.check.loop
def argument (n : Nat) :=
  edge (point n 1) [.rigid n,.app (.rigid n) (.rigid 6)]

-- spec: core.check.loop
def exits (es : List (Transfer Unit)) :=
  (JoinLoop.loop check ⟨1,decl [x],dependent⟩ ⟨start,es⟩).map fun out =>
    out.after.proof.context.parameters

-- spec: core.check.loop
theorem all_breaks :
    exits [⟨1,.leave,argument 1⟩,⟨1,.leave,argument 2⟩] = .ok dependent.sig.parameters ∧
    exits [⟨1,.leave,argument 1⟩,⟨1,.leave,edge (point 2 1)⟩] = .error () ∧
    exits [⟨1,.leave,argument 1⟩,⟨1,.leave,edge (point 2 1) [.rigid 2,.rigid 6]⟩] = .error () ∧
    exits [⟨1,.leave,argument 1⟩,⟨1,.leave,edge (point 2 1) (argument 1).jump.args⟩] = .error () :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: core.check.loop
theorem all_continues :
    JoinLoop.loop check ⟨1,dependent,decl [x]⟩ ⟨start,[]⟩ = .error () ∧
    JoinLoop.loop check ⟨1,dependent,decl [x]⟩
      ⟨argument 0,[⟨1,.again,edge (point 1 1)⟩]⟩ = .error () := ⟨rfl,rfl⟩

end Reference.Validity.JoinLoopCases
