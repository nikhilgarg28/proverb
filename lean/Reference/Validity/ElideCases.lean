import Reference.Validity.ElidePipeline

/-! Resolved examples. Sites retain distinct identities. The program entry has already been selected, so only events from its body appear. The arithmetic observation interprets add at the two concrete arguments under its precondition. -/
namespace Reference.Validity.ElideCases
open ElideSlots ElideBody ElideCode ElideGraph

-- spec: fn.erase
def noneTrusted : Policy := ⟨fun _ => false,fun _ => false⟩

-- spec: erase.phantom
def val (id : Nat) (part : ElideClass.Part) : Slot := ⟨id,.value,part⟩

-- spec: types.class.phantom erase.phantom
theorem pair :
    ElideClass.stage.check ⟨0,true,false,[.unit]⟩ = .ok (.marked 0) ∧
    ElideClass.stage.check ⟨1,true,false,[.marked 0,.marked 0,.proof]⟩ = .ok (.marked 1) ∧
    ElideClass.stage.check ⟨1,false,false,[.marked 0,.marked 0,.proof]⟩ = .ok (.runtime 1) :=
  ⟨rfl,rfl,rfl⟩

-- spec: types.class.phantom
theorem ticket :
    ElideClass.stage.check ⟨0,true,false,[.runtime 32]⟩ = .error () := rfl

-- spec: erase.phantom
def add (x : Nat) : Header :=
  ⟨[val 0 (.marked 1),val x (.runtime 32)],[val 2 .proof],
    [val 3 (.marked 1),val 4 (.runtime 32)],[]⟩

-- spec: fn.erase erase.phantom
def adding : Program := [⟨10,false,add 1,.code [.pureOp]⟩]

-- spec: erase.phantom
def values : List Source :=
  [.data 0 .build (val 0 (.marked 1)),.invoke 1 10 (add 1),
   .data 2 .move (val 3 (.marked 1)),.invoke 3 10 (add 2),
   .data 4 .result (val 3 (.marked 1)),.data 5 .result (val 4 (.runtime 32))]

-- spec: erase.phantom
def actual (x : Nat) : Shape := ⟨[val x (.runtime 32)],[val 4 (.runtime 32)]⟩

-- spec: erase.phantom
def plusOne : Target → Nat → Except Unit Nat
  | .invoke _ 10 ⟨[x],[_]⟩, _ => if x.id < 10 then .ok (x.id + 1) else .error ()
  | .data 5 .result _, x => .ok x
  | _, _ => .error ()

-- spec: fn.erase erase.phantom
theorem token :
    (ElidePipeline.stage noneTrusted).check ⟨adding,values⟩ =
        .ok [.invoke 1 10 (actual 1),.invoke 3 10 (actual 2),.data 5 .result (val 4 (.runtime 32))] ∧
    ElideRun.Runs noneTrusted adding plusOne values 0 (.ok 3) :=
  ⟨rfl,(ElideRun.result noneTrusted adding plusOne (out := adding) rfl ..).mp rfl⟩

-- spec: fn.erase
def half (id : Nat) := val id (.marked 5)

-- spec: fn.erase
def whole (id : Nat) := val id (.marked 6)

-- spec: fn.erase
def split : Header := ⟨[whole 0],[],[half 1,half 2],[]⟩

-- spec: fn.erase
def join : Header := ⟨[half 1,half 2],[],[whole 3],[]⟩

-- spec: fn.erase
def halves : Program := [⟨1,true,split,.code [.pureOp,.pureOp,.pureOp]⟩,
  ⟨2,true,join,.code [.pureOp,.pureOp,.pureOp]⟩]

-- spec: fn.erase
def rearrange : List Source := [.data 0 .build (whole 0),.invoke 1 1 split,.invoke 2 2 join,
  .data 3 .move (whole 3),.data 4 .result (val 2 (.runtime 32))]

-- spec: fn.erase
def result : Target → Nat → Except Unit Nat
  | .data _ .result x, _ => .ok x.id
  | _, _ => .error ()

-- spec: fn.erase erase.phantom
theorem halves_join :
    (ElidePipeline.stage noneTrusted).check ⟨halves,rearrange⟩ =
        .ok [.data 4 .result (val 2 (.runtime 32))] ∧
    ElideRun.Runs noneTrusted halves result rearrange 0 (.ok 2) :=
  ⟨rfl,(ElideRun.result noneTrusted halves result (out := halves) rfl ..).mp rfl⟩

-- spec: fn.erase
theorem spin : (ElideGraph.stage noneTrusted).check
    [⟨0,true,⟨[val 0 (.runtime 32)],[],[val 1 .unit],[]⟩,.code []⟩] = .error () := rfl

-- spec: fn.erase
theorem jump : (ElideGraph.stage noneTrusted).check
    [⟨0,true,⟨[],[],[val 1 .proof],[]⟩,.code [.assembly 1]⟩] = .error () := rfl

-- spec: fn.erase perm.deed
def forward (erased : Bool) : Program :=
  let a := val 0 .logical
  let b := val 1 .logical
  let stake := val 2 .logical
  let share := val 3 (.marked 7)
  let borrow := Slot.mk 3 .shared (.marked 7)
  [⟨1,erased,⟨[a,stake],[borrow],[],[]⟩,.code []⟩,
   ⟨2,true,⟨[a,stake,share],[],[share],[]⟩,.code [.pureOp]⟩,
   ⟨3,true,⟨[a,b,stake,share],[],[share],[]⟩,.code [.call .direct 1,.call .direct 2]⟩]

-- spec: fn.erase erase.phantom perm.deed
theorem observe :
    (ElideGraph.stage noneTrusted).check (forward false) = .error () ∧
    (ElideGraph.stage noneTrusted).check (forward true) = .ok (forward true) := ⟨rfl,rfl⟩

-- spec: fn.erase
theorem arguments (n : Nat) :
    let code := [Op.effect n,.invoke 1 1 split,.instruction 8]
    (ElidePipeline.stage noneTrusted).check ⟨halves,code⟩ = .ok [.effect n,.instruction 8] ∧
      ElideRun.Runs noneTrusted halves result code 0 (.error ()) :=
  ⟨rfl,(ElideRun.result noneTrusted halves result (out := halves) rfl ..).mp rfl⟩

end Reference.Validity.ElideCases
