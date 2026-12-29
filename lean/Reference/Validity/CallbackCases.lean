import Reference.Validity.CallbackCheck
import Reference.Validity.ClosureCases

/-! The chapter four signatures. Each rigid tag stands for a distinct
resolved constructor. Tag 1 is Lifetime, 2 and 3 are Ref and Alive,
4 is Ptr, 5 is Cell and 6 is address projection. The signature's
local names start at 7 and its slots at zero. -/
namespace Reference.Validity.CallbackCases
open SignatureRefs SignatureRows
open BarSyntax (Raw Bars Ty)
open CallbackSpecialize (Frame Values)
open SignatureValues (Operand)

-- spec: fn.param.scope
def value : Row := ⟨some 7,.take,.logical,.rigid 0⟩

-- spec: fn.param.scope
def positive : Row := ⟨some 8,.take,.proof,.app (.rigid 9) (.ref 7)⟩

-- spec: fn.param.scope
def emptyScope : Scope := start fun _ => none

-- spec: fn.param.scope
theorem earlier :
    bindRows emptyScope 0 [value,positive] =
      .ok [⟨.take,.logical,.rigid 0⟩,⟨.take,.proof,.app (.rigid 9) (.ref (.slot 0))⟩] := rfl

-- spec: fn.param.scope
theorem later :
    bindRows emptyScope 0 [positive,value] = .error () := rfl

-- spec: fn.param.scope
theorem shadow :
    let self : Row := ⟨some 7,.take,.runtime,.ref 7⟩
    bindRows emptyScope 0 [self] = .error () ∧
    bindRows (start (fun _ => some 42)) 0 [self,positive] =
      .ok [⟨.take,.runtime,.ref (.outer 42)⟩,
        ⟨.take,.proof,.app (.rigid 9) (.ref (.slot 0))⟩] := ⟨rfl,rfl⟩

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def item (id : Nat) (name : Option Nat := none) : Raw :=
  ⟨false,name,[],.bound ⟨.plain,.node id,[]⟩⟩

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def classify : Ty → Part Nat
  | .node 1 => ⟨.take,.logical,.rigid 1⟩
  | .node 2 => ⟨.take,.runtime,.app (.rigid 2) (.ref 7)⟩
  | .node 3 => ⟨.read,.permission,.app (.rigid 3) (.ref 7)⟩
  | .node 4 => ⟨.take,.runtime,.rigid 4⟩
  | .node 5 => ⟨.take,.permission,.app (.rigid 5) (.app (.rigid 6) (.ref 7))⟩
  | .node 6 => ⟨.write,.runtime,.rigid 6⟩
  | .node 7 => ⟨.read,.runtime,.rigid 7⟩
  | _ => ⟨.take,.runtime,.rigid 0⟩

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def ctx : CallbackScope.Context :=
  ⟨fun _ => none,classify,fun t => match t with
    | .node 5 => .tuple [⟨none,classify (.node 0)⟩,⟨none,classify (.node 5)⟩]
    | .node 8 => .tuple [value,positive]
    | .node 9 => .tuple [positive,value]
    | _ => .single (classify t)⟩

-- spec: fn.closure.type
theorem modes :
    (CallbackScope.pipeline ctx).check ⟨[item 4,item 7,item 6],false,.arrow (.node 0)⟩ =
      .ok ⟨[⟨.take,.runtime,.rigid 4⟩,⟨.read,.runtime,.rigid 7⟩,⟨.write,.runtime,.rigid 6⟩],
        .single,[⟨.take,.runtime,.rigid 0⟩]⟩ := rfl

-- spec: fn.closure.type
theorem contracts :
    (CallbackScope.pipeline ctx).check ⟨[],false,.needs⟩ = .error (.inl (.inl ())) ∧
    (CallbackScope.pipeline ctx).check ⟨[],false,.gives⟩ = .error (.inl (.inl ())) := ⟨rfl,rfl⟩

-- spec: fn.closure.generic fn.closure.type
def loan : Bars :=
  ⟨[item 1 (some 7),item 2 (some 8),item 3 (some 9)],false,.arrow (.node 0)⟩

-- spec: fn.closure.generic fn.closure.type
def request (key : Nat) : Values := ⟨[key,10,11],[12]⟩

-- spec: fn.closure.generic fn.closure.type
def frame (key : Nat) : Frame :=
  ⟨[(key,⟨.take,.logical,.rigid 1⟩),(10,⟨.take,.runtime,.app (.rigid 2) (.ref (some key))⟩),
    (11,⟨.read,.permission,.app (.rigid 3) (.ref (some key))⟩)],
    .single,[(12,⟨.take,.runtime,.rigid 0⟩)]⟩

-- spec: fn.closure.generic fn.closure.type
theorem lifetime (k : Nat) :
    (CallbackSpecialize.pipeline id ctx (request k)).check loan = .ok (frame k) := rfl

-- spec: fn.closure.generic fn.closure.type
theorem absent :
    (CallbackSpecialize.pipeline id ctx ⟨[19,10],[12]⟩).check loan = .error (.inr ()) := rfl

-- spec: fn.closure.generic fn.closure.type fn.closure.needs.lent
def site : CallbackPass.Site := ⟨ModeCases.one,[],[],0,[⟨BorrowCases.journal,.read⟩],[]⟩

-- spec: fn.closure.generic fn.closure.type fn.closure.needs.lent
theorem different_keys :
    (CallbackPass.pipeline ctx site id [request 20,request 21]).check loan =
      .ok ⟨ClosureCases.received,[frame 20,frame 21]⟩ := by cbv

-- spec: fn.closure.generic fn.closure.type
def fits (key : Nat) (o : Operand) : Bool :=
  match o.2.type with
  | .app (.rigid 3) (.ref (some k)) => decide (key = k)
  | _ => true

-- spec: fn.closure.generic fn.closure.type
theorem wrong_key :
    (CallbackCheck.pipeline (CallbackCheck.pointwise (fits 21)) id ctx (request 20)).check loan =
      .error (.inr ()) ∧
    (CallbackCheck.pipeline (CallbackCheck.pointwise (fits 20)) id ctx (request 20)).check loan =
      .ok (frame 20) := ⟨rfl,rfl⟩

-- spec: fn.closure.type fn.closure.result
def cell : Bars := ⟨[item 4 (some 7),item 5 (some 8)],false,.arrow (.node 5)⟩

-- spec: fn.closure.type fn.closure.result
def atAddress (p : Nat) : Part (Option Nat) :=
  ⟨.take,.permission,.app (.rigid 5) (.app (.rigid 6) (.ref (some p)))⟩

-- spec: fn.closure.type fn.closure.result
theorem with_cell (p : Nat) :
    (CallbackSpecialize.pipeline id ctx ⟨[p,11],[12,13]⟩).check cell =
      .ok ⟨[(p,⟨.take,.runtime,.rigid 4⟩),(11,atAddress p)],
        .tuple,[(12,⟨.take,.runtime,.rigid 0⟩),(13,atAddress p)]⟩ := rfl

-- spec: fn.closure.result fn.param.scope
theorem result_dependency (n : Nat) :
    (CallbackSpecialize.pipeline id ctx ⟨[],[n,22]⟩).check ⟨[],false,.arrow (.node 8)⟩ =
      .ok ⟨[],.tuple,[(n,⟨.take,.logical,.rigid 0⟩),
        (22,⟨.take,.proof,.app (.rigid 9) (.ref (some n))⟩)]⟩ ∧
    (CallbackScope.pipeline ctx).check ⟨[],false,.arrow (.node 9)⟩ = .error (.inr ()) := ⟨rfl,rfl⟩

end Reference.Validity.CallbackCases
