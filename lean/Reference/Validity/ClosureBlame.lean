import Reference.Validity.ClosureParameter

/-! The loans for an ordinary closure argument precede the receiving
function's omitted entries. Decide the complete simultaneous call first. To explain a failure,
walk the closure entries in argument order, looking for a boundary
between an admissible prefix and an inadmissible extension. This choice
of diagnostic never changes the verdict or the selected bindings. -/
namespace Reference.Validity.ClosureBlame
open ClosureParameter ModeInvocation BorrowPaths BorrowSearch MergedSide

-- spec: fn.closure.needs.lent gen.trait.perm.modes
inductive Error where
  | ordinary
  | entry (loan : Loan)

-- spec: fn.closure.needs.lent gen.trait.perm.modes
def demand (hs : List Header) (ls : List Loan) := ls.map Loan.header ++ hs

-- spec: fn.closure.needs.lent gen.trait.perm.modes
def Possible (c : Frame) (hs : List Header) := ∃ bs, Valid c hs bs

-- spec: fn.closure.needs.lent gen.trait.perm.modes
inductive First (c : Frame) (rest : List Header) : List Header → List Loan → Error → Prop where
  | endList : First c rest hs [] .ordinary
  | hit : ¬ Possible c (hs ++ [l.header] ++ rest) → First c rest hs (l :: ls) (.entry l)
  | skip : Possible c (hs ++ [l.header] ++ rest) → First c rest (hs ++ [l.header]) ls e →
      First c rest hs (l :: ls) e

-- spec: fn.closure.needs.lent gen.trait.perm.modes
def seek (c : Frame) (rest : List Header) : List Header → List Loan → Error
  | _,[] => .ordinary
  | hs,l :: ls =>
    match call c (hs ++ [l.header] ++ rest) with
    | .error _ => .entry l
    | .ok _ => seek c rest (hs ++ [l.header]) ls

-- spec: fn.closure.needs.lent gen.trait.perm.modes
theorem first (c : Frame) (rest hs : List Header) (ls : List Loan) (e : Error) :
    seek c rest hs ls = e ↔ First c rest hs ls e := by
  constructor
  · rintro rfl
    induction ls generalizing hs with
    | nil => exact .endList
    | cons l ls ih =>
      rw [seek]
      cases h : call c (hs ++ [l.header] ++ rest) with
      | error err => cases err; exact .hit ((ModeInvocation.impossible ..).mp h)
      | ok bs => exact .skip ⟨_,(called ..).mp h⟩ (ih _)
  · intro h; induction h with
    | endList => rfl
    | hit bad => rw [seek,(ModeInvocation.impossible ..).mpr bad]
    | skip ok _ ih =>
      obtain ⟨_,yes⟩ := ok
      rw [seek,(called ..).mpr yes]; exact ih

-- spec: fn.closure.needs.lent gen.trait.perm.modes
theorem boundary (proof : First c rest hs ls e) (base : Possible c (hs ++ rest))
    (failed : ¬ Possible c (hs ++ demand rest ls)) :
    ∃ l pre post, ls = pre ++ l :: post ∧ e = .entry l ∧
      Possible c (hs ++ demand rest pre) ∧ ¬ Possible c (hs ++ demand rest (pre ++ [l])) := by
  induction proof with
  | endList => exact (failed (by simpa [demand] using base)).elim
  | @hit hs l ls bad =>
    exact ⟨l,[],ls,rfl,rfl,by simpa [demand] using base,by simpa [demand] using bad⟩
  | @skip hs ls e l here _ ih =>
    have eq (tail : List Loan) : (hs ++ [l.header]) ++ demand rest tail = hs ++ demand rest (l :: tail) := by
      simp [demand]
    obtain ⟨x,p,q,rfl,h,yes,no⟩ := ih here (by rw [eq]; exact failed)
    rw [eq] at yes no
    exact ⟨x,l::p,q,rfl,h,yes,no⟩

-- spec: fn.closure.needs.lent gen.trait.perm.modes
def reason (c : Frame) (hs : List Header) (ls : List Loan) : Error :=
  match call c hs with
  | .error _ => .ordinary
  | .ok _ => seek c hs [] ls

-- spec: fn.closure.needs.lent gen.trait.perm.modes
def Reason (c : Frame) (hs : List Header) (ls : List Loan) (e : Error) :=
  (¬ Possible c hs ∧ e = .ordinary) ∨ (Possible c hs ∧ First c hs [] ls e)

-- spec: fn.closure.needs.lent gen.trait.perm.modes
theorem reasoned (c : Frame) (hs : List Header) (ls : List Loan) (e : Error) :
    reason c hs ls = e ↔ Reason c hs ls e := by
  simp only [reason,Reason,Possible,← called,← first]
  cases call c hs <;> simp [eq_comm]

-- spec: fn.closure.needs.lent gen.trait.perm.modes
structure Activation where
  loans : List Loan
  bindings : List Binding

-- spec: fn.closure.needs.lent gen.trait.perm.modes
def ValidCall (c : Frame) (hs : List Header) (ls : List Loan) (out : Activation) :=
  out.loans = ls ∧ Valid c (demand hs ls) out.bindings

-- spec: fn.closure.needs.lent gen.trait.perm.modes
def Rejected (c : Frame) (hs : List Header) (ls : List Loan) (e : Error) :=
  ¬ Possible c (demand hs ls) ∧ Reason c hs ls e

-- spec: fn.closure.needs.lent gen.trait.perm.modes
def run (c : Frame) (hs : List Header) (ls : List Loan) : Except Error Activation :=
  match call c (demand hs ls) with
  | .ok bs => .ok ⟨ls,bs⟩
  | .error _ => .error (reason c hs ls)

-- spec: fn.closure.needs.lent gen.trait.perm.modes
theorem accepts (c : Frame) (hs : List Header) (ls : List Loan) (out : Activation) :
    run c hs ls = .ok out ↔ ValidCall c hs ls out := by
  cases out
  simp only [run,ValidCall,← called]
  cases call c (demand hs ls) <;> simp [eq_comm]

-- spec: fn.closure.needs.lent gen.trait.perm.modes
theorem rejects (c : Frame) (hs : List Header) (ls : List Loan) (e : Error) :
    run c hs ls = .error e ↔ Rejected c hs ls e := by
  simp only [run,Rejected,Possible,← reasoned,← called]
  cases call c (demand hs ls) <;> simp

-- spec: fn.closure.needs.lent gen.trait.perm.modes
def stage (c : Frame) (hs : List Header) : Stage (List Loan) Activation Error :=
  ⟨ValidCall c hs,Rejected c hs,run c hs,accepts c hs,rejects c hs⟩

-- spec: fn.closure.needs.lent gen.trait.perm.modes
def pipeline (c : Frame) (hs : List Header) := arguments.thenDo (stage c hs)

-- spec: fn.closure.needs.lent gen.trait.perm.modes
theorem applied (c : Frame) (hs : List Header) (xs : List Input) (out : Activation) :
    (pipeline c hs).check xs = .ok out ↔
      Collected xs out.loans ∧ Valid c (demand hs out.loans) out.bindings := by
  rw [Stage.accepts]
  change (∃ ls, Collected xs ls ∧ ValidCall c hs ls out) ↔ _
  exact ⟨by rintro ⟨ls,h,rfl,ok⟩; exact ⟨h,ok⟩,fun h => ⟨_,h.1,rfl,h.2⟩⟩

-- spec: fn.closure.needs.lent gen.trait.perm.modes
theorem named (base : Possible c hs) (ok : Collected xs ls)
    (failed : ¬ Possible c (demand hs ls)) :
    ∃ l, (pipeline c hs).check xs = .error (.inr (.entry l)) ∧
      ∃ x ∈ xs, x.argument = l.argument ∧ x.target = .closure [] ∧
        x.actual[l.index]? = some ⟨l.header.2,UnitOperand.mode l.header.1⟩ := by
  obtain ⟨l,p,q,eq,why,_,_⟩ := boundary ((first c hs [] ls _).mp rfl) base failed
  have m : l ∈ ls := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  refine ⟨l,?_,locate ok m⟩
  rw [Stage.errors]
  exact ⟨ls,ok,failed,.inr ⟨base,(first ..).mp why⟩⟩

end Reference.Validity.ClosureBlame
