import Reference.Validity.WrittenConversion
import Reference.Validity.SignatureExamples

/-! The U1/U2 decisions of the unfolding fixtures. Ordinary computation
and the actual run-time consequences of index proofs are separate. -/
namespace Reference.Validity.WrittenCases
open EquationPattern SignatureTree WrittenCheck WrittenEquality WrittenConversion
open SignatureExamples (unary atMember closed ltTen)
open EquationCases (x y call binary)
open SignatureCases (member foreignClient)
open OpeningRecord (Receipt)

-- spec: logic.unfold.open logic.unfold.scope
def small := unary 8 (binary 3 (.slot 0) (.leaf (.number 10)))

-- spec: logic.unfold.open logic.unfold.scope
def fact : Pair := ⟨.body (.plain closed),.body small⟩

-- spec: logic.unfold.open logic.unfold.scope
def record : Receipt := ⟨8,0,⟨closed,ltTen⟩⟩

-- spec: logic.unfold.open logic.unfold.scope
theorem opens :
    elaborate member .transparent .proof fact = .ok ⟨closed,ltTen,[record],.conversion⟩ ∧
    elaborate member .sealed .proof fact =
      .ok ⟨closed,ltTen,[record],.transport (.trans (.sym (.refl closed))
        (.trans (.refl closed) (.instanceOf record)))⟩ := ⟨rfl,rfl⟩

-- spec: logic.unfold.open logic.unfold.scope
def relation := unary 8 (binary 1 (.slot 0) (.slot 0))

-- spec: logic.unfold.open logic.unfold.scope
def same : Receipt := ⟨8,0,⟨closed,call 1 x x⟩⟩

-- spec: logic.unfold.open logic.unfold.scope
theorem folds :
    let p := Pair.mk (.body relation) (.body (.plain closed))
    elaborate member .transparent .proof p = .ok ⟨call 1 x x,closed,[same],.conversion⟩ ∧
    elaborate member .sealed .proof p = .ok ⟨call 1 x x,closed,[same],
      .transport (.trans (.sym (.trans (.refl closed) (.instanceOf same))) (.refl closed))⟩ :=
  ⟨rfl,rfl⟩

-- spec: logic.unfold.open logic.unfold.scope
theorem proposition :
    elaborate member .transparent .hole ⟨.body (.plain closed),.body relation⟩ =
      .ok ⟨closed,call 1 x x,[same],.reflexivity⟩ ∧
    elaborate member .transparent .proof ⟨.body (.plain closed),.body (.plain closed)⟩ =
      .ok ⟨closed,closed,[],.conversion⟩ := ⟨rfl,rfl⟩

-- spec: logic.unfold.open logic.unfold.scope
theorem no_effect :
    let p := Pair.mk (.body (.plain closed)) (.body relation)
    elaborate member .transparent .hole p = .ok ⟨closed,call 1 x x,[same],.reflexivity⟩ ∧
    elaborate member .transparent .proof ⟨.body (.plain (call 1 x x)),.body (.plain closed)⟩ =
      .error .different ∧
    elaborate member .transparent .proof
      ⟨.body (.plain (call 1 closed (call 1 x x))),.body (.plain closed)⟩ =
      .error .different := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.open logic.unfold.scope
theorem silent :
    elaborate member .transparent .proof ⟨.body (.plain closed),.body (.plain ltTen)⟩ =
      .error .different ∧
    elaborate foreignClient .sealed .proof
      ⟨.body (.plain closed),.external ⟨.proofParameter 1,ltTen⟩⟩ =
      .error .different := ⟨rfl,rfl⟩

-- spec: logic.unfold.open logic.unfold.scope
theorem wrong :
    elaborate member .transparent .proof
      ⟨.body (.plain (.app (.leaf (.name 8)) y)),.body small⟩ = .error .different := rfl

-- spec: logic.unfold.open logic.unfold.scope
theorem inaccessible :
    elaborate {member with owner := .free} .transparent .proof fact = .error (.expected 22) ∧
    elaborate foreignClient .sealed .hole ⟨.body small,.body small⟩ =
      .error (.actual 22) := ⟨rfl,rfl⟩

-- spec: logic.unfold.open logic.unfold.scope
theorem indirect :
    let localCall := Expr.app y x
    elaborate member .transparent .hole ⟨.body (.plain localCall),
      .body (.opening ⟨7,8,true,none⟩ (.plain localCall))⟩ = .error (.expected 7) := rfl

-- spec: logic.unfold.open logic.unfold.scope
theorem identity :
    let id := unary 8 (.slot 0)
    elaborate member .transparent .hole ⟨.body (.plain closed),.body id⟩ =
      .ok ⟨closed,x,[⟨8,0,⟨closed,x⟩⟩],.reflexivity⟩ ∧
    elaborate member .transparent .hole ⟨.body (.plain closed),.body (.plain x)⟩ =
      .error .different := ⟨rfl,rfl⟩

-- spec: logic.unfold.open logic.unfold.scope
theorem field :
    let obs := unary 8 (.app (.leaf (.name 4)) (.slot 0))
    let rhs := Expr.app (.leaf (.name 4)) x
    elaborate member .transparent .hole ⟨.body (.plain closed),.body obs⟩ =
      .ok ⟨closed,rhs,[⟨8,0,⟨closed,rhs⟩⟩],.reflexivity⟩ := rfl

-- spec: logic.unfold.open logic.unfold.scope
theorem opaque_proof :
    let proof := unary 8 (.leaf (.form 0))
    elaborate member .transparent .hole ⟨.body (.plain closed),.body proof⟩ =
      .ok ⟨closed,.leaf (.form 0),[⟨8,0,⟨closed,.leaf (.form 0)⟩⟩],.reflexivity⟩ := rfl

-- spec: logic.unfold.open logic.unfold.scope
theorem both_sides :
    let left := Term.app (.app (.plain (.leaf (.name 5))) small) (.plain closed)
    let right := Term.app (.plain (.app (.leaf (.name 5)) closed)) small
    elaborate member .transparent .proof ⟨.signature left [],.body right⟩ =
      .ok ⟨call 5 ltTen closed,call 5 closed ltTen,[record,record],.conversion⟩ := rfl

-- spec: logic.unfold.open logic.unfold.scope
theorem discard :
    let raw := Expr.app (.leaf (.name 2)) closed
    let outer := atMember 2 ⟨5,1,.direct,.leaf (.number 1)⟩
    let inner := Term.app (.plain (.leaf (.name 2))) small
    let body := Expr.app (.leaf (.name 2)) ltTen
    elaborate member .sealed .hole ⟨.body (.plain raw),.body (.opening outer inner)⟩ =
      .ok ⟨raw,.leaf (.number 1),[record,⟨2,5,⟨body,.leaf (.number 1)⟩⟩],
        .equality (.trans (.sym (.refl raw)) (.trans (.congr (.refl (.leaf (.name 2)))
          (.trans (.refl closed) (.instanceOf record))) (.instanceOf ⟨2,5,⟨body,.leaf (.number 1)⟩⟩)))⟩ :=
  rfl

end Reference.Validity.WrittenCases
