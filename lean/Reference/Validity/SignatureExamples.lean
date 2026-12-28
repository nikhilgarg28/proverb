import Reference.Validity.SignatureCases

/-! Literal expression identities after argument capture. The concrete
examples exercise opening, export and comparison. They do not execute
the proof search or the run-time clients of the litmus programs. -/
namespace Reference.Validity.SignatureExamples
open SignatureCall SignatureEntry SignatureFields SignatureView EquationPattern
open SignatureCases (member foreignClient)
open EquationCases (x y binary call)
open DependencyCases (owner ordered)

-- spec: logic.unfold.signature
def atMember (n : Nat) (b : NameGrant.Body) : Site :=
  ⟨22,n,true,some ⟨ordered.origin,b,fun _ _ => true⟩⟩

-- spec: logic.unfold.signature
def unary (n : Nat) (rhs : Pattern 1) : SignatureTree.Term :=
  .opening (atMember n ⟨0,1,.direct,rhs⟩) (.plain (.app (.leaf (.name n)) x))

-- spec: logic.unfold.signature
def closed := Expr.app (.leaf (.name 8)) x

-- spec: logic.unfold.signature
def ltTen := call 3 x (.leaf (.number 10))

-- spec: logic.unfold.signature logic.unfold.open
theorem through_callee :
    let proof := unary 8 (binary 3 (.slot 0) (.leaf (.number 10)))
    let ys : List Entry := [⟨⟨.proofParameter 1,ltTen⟩,[⟨8,0,⟨closed,ltTen⟩⟩]⟩]
    scan [.everywhere] member [⟨.proofParameter 1,proof⟩] = .ok ys ∧
    scan [.everywhere] foreignClient (SignatureView.imported (view ys)) =
      .ok [⟨⟨.proofParameter 1,ltTen⟩,[]⟩] ∧
    view ys ≠ [⟨.proofParameter 1,closed⟩] := ⟨rfl,rfl,by decide⟩

-- spec: logic.unfold.signature logic.unfold.open
theorem one_layer :
    let outer := unary 9 (.app (.leaf (.name 8)) (.slot 0))
    let ys : List Entry := [⟨⟨.logicalResult,closed⟩,[⟨9,0,⟨.app (.leaf (.name 9)) x,closed⟩⟩]⟩]
    scan [.everywhere] member [⟨.logicalResult,outer⟩] = .ok ys ∧
    view ys ≠ [⟨.logicalResult,ltTen⟩] := ⟨rfl,by decide⟩

-- spec: logic.unfold.signature logic.unfold.application logic.unfold.dependencies
theorem nested :
    let arg := unary 8 (binary 3 (.slot 0) (.leaf (.number 10)))
    let body := atMember 9 ⟨1,1,.direct,.leaf (.number 0)⟩
    let written := SignatureTree.Term.opening body (.app (.plain (.leaf (.name 9))) arg)
    scan [.everywhere] member [⟨.logicalResult,written⟩] =
      .ok [⟨⟨.logicalResult,.leaf (.number 0)⟩,
        [⟨8,0,⟨closed,ltTen⟩⟩,⟨9,1,⟨.app (.leaf (.name 9)) ltTen,.leaf (.number 0)⟩⟩]⟩] := rfl

-- spec: logic.unfold.signature gen.trait.contract.restate
def own : Frame := {member with owner := .restated owner}

-- spec: logic.unfold.signature gen.trait.contract.restate
def size : SignatureTree.Term := unary 10
  (.app (.app (.app (.leaf (.form 0)) (.slot 0)) (.leaf (.number 0))) (.leaf (.localId 5)))

-- spec: logic.unfold.signature gen.trait.contract.restate
def matchSize : Expr :=
  .app (.app (.app (.leaf (.form 0)) x) (.leaf (.number 0))) (.leaf (.localId 5))

-- spec: logic.unfold.signature gen.trait.contract.restate
theorem equation :
    let clauses : List Field :=
      [⟨.need 1,.app (.app (.plain (.leaf (.name 4))) size) (.plain (.leaf (.number 9)))⟩,
       ⟨.gives,.app (.plain (.app (.leaf (.name 1)) y)) size⟩]
    let receipt := OpeningRecord.Receipt.mk 10 0 ⟨.app (.leaf (.name 10)) x,matchSize⟩
    let bs : List Binding :=
      [⟨.need 1,call 4 matchSize (.leaf (.number 9))⟩,⟨.gives,call 1 y matchSize⟩]
    let ys : List Entry := bs.map fun b => ⟨b,[receipt]⟩
    scan [.everywhere] own clauses = .ok ys ∧
    restate (bs.map fun b => ⟨b,[]⟩) ys = .ok bs := ⟨rfl,rfl⟩

-- The form tags stand for if and final. The two arms test the
-- after-state either as a whole or through its n projection.
-- spec: logic.unfold.signature gen.trait.contract.restate
def step : Pattern 3 :=
  let n := fun t => Pattern.app (.leaf (.name 5)) t
  let before := n (.slot 0)
  let test := binary 1 before (.leaf (.number 0))
  let empty := binary 6 (binary 1 (.slot 1) (.leaf (.ctor 0))) (binary 1 (.slot 2) (.slot 0))
  let someItem := binary 1 (.slot 1) (.app (.leaf (.ctor 1)) before)
  let decreased := binary 1 (binary 2 (n (.slot 2)) (.leaf (.number 1))) before
  .app (.app (.app (.leaf (.form 2)) test) empty) (binary 6 someItem decreased)

-- spec: logic.unfold.signature gen.trait.contract.restate
def after := Expr.app (.leaf (.form 3)) x

-- spec: logic.unfold.signature gen.trait.contract.restate
def invoke (last : Expr) := Expr.app (call 11 x y) last

-- spec: logic.unfold.signature gen.trait.contract.restate
def gives (last : Expr) : List Field :=
  [⟨.gives,.opening (atMember 11 ⟨1,3,.direct,step⟩) (.plain (invoke last))⟩]

-- spec: logic.unfold.signature gen.trait.contract.restate
def instanceAt (last : Expr) : List Entry :=
  let rhs := fill (fun i => if i = 0 then x else if i = 1 then y else last) step
  [⟨⟨.gives,rhs⟩,[⟨11,1,⟨invoke last,rhs⟩⟩]⟩]

-- spec: logic.unfold.signature gen.trait.contract.restate
theorem countdown :
    let original : List Entry := [⟨⟨.gives,invoke after⟩,[]⟩]
    let expected := instanceAt after
    scan [.everywhere] member (gives after) = .ok expected ∧
    scan [.everywhere] own (gives after) = .ok expected ∧
    restate expected expected = .ok (view expected) ∧
    select original expected .throughBound = [⟨.gives,invoke after⟩] ∧
    select original expected .concrete ≠ view original := ⟨rfl,rfl,rfl,rfl,by decide⟩

-- spec: logic.unfold.signature gen.trait.contract.restate
theorem wrong :
    scan [.everywhere] own (gives x) = .ok (instanceAt x) ∧
    restate (instanceAt after) (instanceAt x) = .error () := ⟨rfl,rfl⟩

end Reference.Validity.SignatureExamples
