import Reference.Validity.CheckedReplay
import Reference.Validity.WrittenEvidence

/-! Derive the equality used by the written-opening rule. The only
non-congruence step is substitution in the source definition at a
valid table entry. Receipts are data, never axioms of equality. -/
namespace Reference.Validity.CheckedEquation
open EquationPattern CheckedReplay WrittenEquality WrittenCheck WrittenEquation
open SignatureCall (Frame)
open PublishedOpening (expand)
open CheckedBody (Rules Declaration)

-- spec: logic.unfold.checked logic.unfold.open
inductive Delta (p : Rules) (table : Nat → Declaration) : Expr → Expr → Prop where
  | source {k b} (key : (table k).key = k) (valid : CheckedBody.Valid p (table k) b)
      (args : Args b.arity) :
      Delta p table (fill args (head b.arity k)) (fill args b.rhs)
  | refl : Delta p table x x
  | sym : Delta p table x y → Delta p table y x
  | trans : Delta p table x y → Delta p table y z → Delta p table x z
  | app : Delta p table f g → Delta p table x y → Delta p table (.app f x) (.app g y)

-- spec: logic.unfold.checked logic.unfold.open
def authenticate (p : Rules) (table : Nat → Declaration) (f : Frame) (q : Pair) :
    Except Unit Match :=
  match verify f q with
  | .error _ => .error ()
  | .ok m =>
    if (receipts m).all fun o => replay p (table o.id) o then .ok m else .error ()

-- spec: logic.unfold.checked logic.unfold.open
def Valid (p : Rules) (table : Nat → Declaration) (f : Frame) (q : Pair) (m : Match) :=
  WrittenCheck.Valid f q m ∧ ∀ o ∈ receipts m, Derived p (table o.id) o

-- spec: logic.unfold.checked logic.unfold.open
theorem authenticated (p : Rules) (table : Nat → Declaration) (f : Frame) (q : Pair) (m : Match) :
    authenticate p table f q = .ok m ↔ Valid p table f q m := by
  simp only [authenticate,Valid,← accepted]
  cases verify f q with
  | error => simp
  | ok a =>
    simp only [Except.ok.injEq]
    split <;> rename_i tested <;> simp only [List.all_eq_true,replayed] at tested
    · simp only [Except.ok.injEq]
      exact ⟨fun h => ⟨h,h ▸ tested⟩,And.left⟩
    · exact ⟨fun h => (nomatch h),fun ⟨h,yes⟩ => (tested (h ▸ yes)).elim⟩

-- spec: logic.unfold.checked logic.unfold.open
def stage (p : Rules) (table : Nat → Declaration) (f : Frame) : Stage Pair Match Unit :=
  Stage.ofDecision (authenticate p table f) (Valid p table f) (authenticated p table f)

-- spec: logic.unfold.checked logic.unfold.open
theorem conversion (p : Rules) (table : Nat → Declaration) (f : Frame) (q : Pair) (m : Match)
    (ok : authenticate p table f q = .ok m) :
    Delta p table (expand m.left).1 (expand m.right).1 ∧
    ∀ o ∈ receipts m, WrittenEvidence.Permitted f q o ∧ Derived p (table o.id) o := by
  obtain ⟨valid,all⟩ := (authenticated ..).mp ok
  refine ⟨?_,fun o h => ⟨WrittenEvidence.members _ _ _ valid o h,all o h⟩⟩
  apply WrittenEvidence.sound (Delta p table) ⟨fun _ => .refl,Delta.sym,Delta.trans,Delta.app⟩ _ _ _ _
    (connects _ _ _ valid)
  intro o h
  obtain ⟨b,source,key,_,args,l,r⟩ := all o h
  rw [← l,← r,key.symm]
  exact .source key.symm source args

-- spec: logic.unfold.checked logic.strategy.names
theorem named (p : Rules) (table : Nat → Declaration) (k : Nat) (b : NameGrant.Body)
    (key : (table k).key = k) (body : CheckedBody.release p (table k) = .ok b)
    (env : NameEffect.Environment) (x : Expr) (i : NameEffect.Instance)
    (ok : NameEffect.use env (.definition k b) x = some i) :
    Delta p table i.equation.left i.equation.right ∧
    replay p (table k) ⟨k,b.version,i.equation⟩ = true := by
  obtain ⟨⟨a,l,_,_,eq⟩,_,_⟩ := (NameEffect.opened ..).mp ok
  have valid := (CheckedBody.accepted ..).mp body
  rw [eq,← l,replayed]
  refine ⟨.source key valid a,b,valid,key.symm,rfl,a,?_,rfl⟩
  rw [key]

end Reference.Validity.CheckedEquation
