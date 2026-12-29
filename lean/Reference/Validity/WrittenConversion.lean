import Reference.Validity.WrittenEvidence

/-! U1 asks for an equality proof. U2 already has a proof and checks
its expected type. Both require the same source evidence before choosing
a kernel instruction. For sealed definitions retain the actual sequence
of equation, congruence, symmetry and composition steps. -/
namespace Reference.Validity.WrittenConversion
open EquationPattern OpeningRecord SignatureCall WrittenEquality WrittenCheck WrittenEquation
open WrittenEvidence
open PublishedOpening (expand)

-- spec: logic.unfold.scope logic.unfold.open
inductive Goal where
  | hole
  | proof

-- spec: logic.unfold.scope logic.unfold.open
inductive Mode where
  | transparent
  | sealed

-- spec: logic.unfold.scope logic.unfold.open
inductive Action where
  | reflexivity
  | conversion
  | equality (path : Script)
  | transport (path : Script)

-- spec: logic.unfold.scope logic.unfold.open
def instruction (mode : Mode) (goal : Goal) (path : Script) : Action :=
  match mode,goal with
  | .transparent,.hole => .reflexivity
  | .transparent,.proof => .conversion
  | .sealed,.hole => .equality path
  | .sealed,.proof => .transport path

-- spec: logic.unfold.scope logic.unfold.open
structure Output where
  left : Expr
  right : Expr
  uses : List Receipt
  action : Action

-- spec: logic.unfold.scope logic.unfold.open
def emit (f : Frame) (mode : Mode) (goal : Goal) (p : Pair) (m : Match) : Output :=
  ⟨(expand m.left).1,(expand m.right).1,receipts m,instruction mode goal (bridge f p)⟩

-- spec: logic.unfold.scope logic.unfold.open
def elaborate (f : Frame) (mode : Mode) (goal : Goal) (p : Pair) : Except Failure Output :=
  (verify f p).map (emit f mode goal p)

-- spec: logic.unfold.scope logic.unfold.open
def Valid (f : Frame) (mode : Mode) (goal : Goal) (p : Pair) (o : Output) :=
  ∃ m, WrittenCheck.Valid f p m ∧ o = emit f mode goal p m ∧
    Derives (bridge f p) o.left o.right o.uses ∧ (∀ r ∈ o.uses, Permitted f p r)

-- spec: logic.unfold.scope logic.unfold.open
theorem accepted (f : Frame) (mode : Mode) (goal : Goal) (p : Pair) (o : Output) :
    elaborate f mode goal p = .ok o ↔ Valid f mode goal p o := by
  constructor
  · rw [elaborate]
    cases h : verify f p with
    | error => intro eq; contradiction
    | ok m =>
      intro eq
      cases Except.ok.inj eq
      have ok := (WrittenCheck.accepted ..).mp h
      exact ⟨m,ok,rfl,connects _ _ _ ok,members _ _ _ ok⟩
  · rintro ⟨m,ok,rfl,_⟩
    rw [elaborate,(WrittenCheck.accepted ..).mpr ok]; rfl

-- spec: logic.unfold.scope logic.unfold.open
theorem rejected (f : Frame) (mode : Mode) (goal : Goal) (p : Pair) (e : Failure) :
    elaborate f mode goal p = .error e ↔ Rejects f p e := by
  rw [elaborate,← WrittenCheck.rejected]
  cases verify f p <;> simp [Except.map]

-- spec: logic.unfold.scope logic.unfold.open
def stage (f : Frame) (mode : Mode) (goal : Goal) : Stage Pair Output Failure :=
  ⟨Valid f mode goal,Rejects f,elaborate f mode goal,accepted f mode goal,rejected f mode goal⟩

-- spec: logic.unfold.scope logic.unfold.open
theorem same_decision (f : Frame) (p : Pair) (a b : Mode) (x y : Goal) (e : Failure) :
    elaborate f a x p = .error e ↔ elaborate f b y p = .error e := by
  rw [rejected,rejected]

-- spec: logic.unfold.scope logic.unfold.open
theorem transparency (f : Frame) (p : Pair) (goal : Goal) (o : Output)
    (ok : elaborate f .transparent goal p = .ok o)
    (defEq : Expr → Expr → Prop) (laws : Congruence defEq)
    (bodies : ∀ r ∈ o.uses, Permitted f p r → defEq r.equation.left r.equation.right) :
    defEq o.left o.right ∧
    (match goal with | .hole => o.action = .reflexivity | .proof => o.action = .conversion) := by
  obtain ⟨m,_,eq,path,auth⟩ := (accepted ..).mp ok
  refine ⟨sound _ laws _ _ _ _ path (fun r mem => bodies r mem (auth r mem)),?_⟩
  subst o
  cases goal <;> rfl

-- spec: logic.unfold.scope logic.unfold.open
theorem sealed (f : Frame) (p : Pair) (goal : Goal) (o : Output)
    (ok : elaborate f .sealed goal p = .ok o) :
    ∃ proof, Derives proof o.left o.right o.uses ∧ (∀ r ∈ equations proof, Permitted f p r) ∧
      (match goal with | .hole => o.action = .equality proof | .proof => o.action = .transport proof) := by
  obtain ⟨m,_,eq,path,auth⟩ := (accepted ..).mp ok
  refine ⟨_,path,by rw [leaves _ _ _ _ path]; exact auth,?_⟩
  subst o
  cases goal <;> rfl

-- spec: logic.unfold.scope logic.unfold.open
theorem agree (f : Frame) (mode : Mode) (goal : Goal) (p : Pair) (o : Output)
    (ok : elaborate f mode goal p = .ok o) (other : Mode) (purpose : Goal) :
    elaborate f other purpose p =
      .ok {o with action := instruction other purpose (bridge f p)} := by
  obtain ⟨m,valid,rfl,_⟩ := (accepted ..).mp ok
  rw [elaborate,(WrittenCheck.accepted ..).mpr valid]; rfl

end Reference.Validity.WrittenConversion
