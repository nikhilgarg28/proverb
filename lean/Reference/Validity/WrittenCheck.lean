import Reference.Validity.WrittenEquality

/-! Reject an unauthorized application even when the two marker-free
sides already coincide. The two contexts share a declaration. Only the
bindings at the signature position may differ from the body scope. -/
namespace Reference.Validity.WrittenCheck
open WrittenEquality SignatureTree SignatureCall
open PublishedOpening (Fragment expand)

-- spec: logic.unfold.scope logic.unfold.open
def contextAt (f : Frame) : Source → Frame
  | .signature _ prior => {f with earlier := prior}
  | .body _ | .external _ => f

-- spec: logic.unfold.scope logic.unfold.open
def read (f : Frame) (s : Source) := check (contextAt f s) (term s)

-- spec: logic.unfold.scope logic.unfold.open
def Approved (f : Frame) (s : Source) := Checked (contextAt f s) (term s)

-- spec: logic.unfold.scope logic.unfold.open
structure Match where
  left : Fragment
  right : Fragment
  common : EquationPattern.Expr

-- spec: logic.unfold.scope logic.unfold.open
inductive Failure where
  | actual (location : Nat)
  | expected (location : Nat)
  | different

-- spec: logic.unfold.scope logic.unfold.open
def verify (f : Frame) (p : Pair) : Except Failure Match :=
  match read f p.actual with
  | .error n => .error (.actual n)
  | .ok l =>
    match read f p.expected with
    | .error n => .error (.expected n)
    | .ok r =>
      match align p with
      | .error _ => .error .different
      | .ok e => .ok ⟨l,r,e⟩

-- spec: logic.unfold.scope logic.unfold.open
def Valid (f : Frame) (p : Pair) (m : Match) :=
  Approved f p.actual m.left ∧ Approved f p.expected m.right ∧ Same p m.common

-- spec: logic.unfold.scope logic.unfold.open
def Rejects (f : Frame) (p : Pair) : Failure → Prop
  | .actual n => Invalid (contextAt f p.actual) (term p.actual) n
  | .expected n => (∃ l, Approved f p.actual l) ∧
      Invalid (contextAt f p.expected) (term p.expected) n
  | .different => (∃ l, Approved f p.actual l) ∧ (∃ r, Approved f p.expected r) ∧
      ¬ ∃ e, Same p e

-- spec: logic.unfold.scope logic.unfold.open
theorem accepted (f : Frame) (p : Pair) (m : Match) : verify f p = .ok m ↔ Valid f p m := by
  rcases m with ⟨l,r,e⟩
  simp only [verify,Valid,Approved,← checked,← aligned,read]
  cases check (contextAt f p.actual) (term p.actual) <;>
    cases check (contextAt f p.expected) (term p.expected) <;>
      cases align p <;> simp

-- spec: logic.unfold.scope logic.unfold.open
theorem rejected (f : Frame) (p : Pair) (e : Failure) : verify f p = .error e ↔ Rejects f p e := by
  cases e <;> simp only [verify,Rejects,Approved,← checked,← aligned,← denied,read] <;>
    cases check (contextAt f p.actual) (term p.actual) <;>
      cases check (contextAt f p.expected) (term p.expected) <;>
        cases align p <;> simp

-- spec: logic.unfold.scope logic.unfold.open
def stage (f : Frame) : Stage Pair Match Failure :=
  ⟨Valid f,Rejects f,verify f,accepted f,rejected f⟩

-- spec: logic.unfold.scope logic.unfold.open
theorem local_only (f : Frame) (s : Source) (t : Term) (prior : List Binding) :
    (contextAt f s).owner = f.owner ∧ (contextAt f s).home = f.home ∧
    (contextAt f s).policy = f.policy ∧ contextAt f (.body t) = f ∧
    (contextAt f (.signature t prior)).earlier = prior := by
  cases s <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.signature logic.unfold.open
theorem prior_only (a : OpeningAudience.Audience) (f : Frame)
    (xs : List SignatureEntry.Field) (x : SignatureEntry.Field)
    (zs : List SignatureEntry.Field) (out : List SignatureEntry.Entry)
    (ok : SignatureFields.Scoped a f (xs ++ x :: zs) out) :
    ∃ pre y post t, out = pre ++ y :: post ∧ pre.length = xs.length ∧
      SignatureFields.Scoped a f xs pre ∧
      read f (.signature x.term (f.earlier ++ pre.flatMap
        (fun e => SignatureFields.introduced e.binding))) = .ok t ∧
      expand t = (y.binding.type,y.records) := by
  obtain ⟨pre,y,post,eq,len,hd,t,good,_,exp,_⟩ := SignatureFields.cut _ _ _ _ _ _ ok
  exact ⟨pre,y,post,t,eq,len,hd,(checked ..).mpr good,(PublishedOpening.expanded ..).mpr exp⟩

-- spec: logic.unfold.signature logic.unfold.open
theorem external (f : Frame) (b : Binding) :
    read f (.external b) = .ok (.plain b.type) ∧
    (verify f ⟨.external b,.body (.plain e)⟩ = .error .different ↔ b.type ≠ e) := by
  by_cases h : b.type = e <;> simp [read,verify,contextAt,term,check,align,strip,h]

end Reference.Validity.WrittenCheck
