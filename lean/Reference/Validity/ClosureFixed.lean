import Reference.Validity.ClosureRoute
import Reference.Validity.ModeInvocation

/-! An explicitly fixed associated requirement supplies its own isolated
call frame. All the closure's entries assigned to it are sought together.
The body has no caller locals to fill a missing component. The ordinary
place map numbers the projected paths and class evidence says which
permission leaves can be copied. -/
namespace Reference.Validity.ClosureFixed
open PermissionType (Ty)
open PermissionPlan (Mode Use)
open PermissionParts (parts)
open UnitOperand (Borrow)

-- spec: fn.closure.needs.type
structure Facts where
  location : MergedPlace.Path → Nat
  copy : Nat → Bool

-- spec: fn.closure.needs.type
structure Input where
  mode : Mode
  supplied : Ty
  requested : List Ty

-- spec: fn.closure.needs.type
inductive Supply where
  | borrowed (bs : List BorrowSearch.Binding)
  | owned (us : List Use)

-- spec: fn.closure.needs.type
def env (f : Facts) : MergedScope.Env := ⟨f.location,fun _ => false,fun _ _ => true,[]⟩

-- spec: fn.closure.needs.type
def frame (f : Facts) (k : Borrow) (t : Ty) :=
  MergedScope.frame (env f) (MergedScope.project (env f) k t []).body

-- spec: fn.closure.needs.type
def demands (k : Borrow) (ts : List Ty) : List BorrowPaths.Header := ts.map (fun t => (k,t))

-- spec: fn.closure.needs.type
def movable (f : Facts) (t : Ty) : PermissionPlan.Context :=
  let ps := parts t
  ⟨fun n => .atom (.permission n),
    ps.zipIdx.reverse.map (fun p => ⟨p.2,false,.atom (.permission p.1)⟩),
    fun m _ => decide (m = .take),
    fun x y => decide (x.place ≠ y.place) || (ps[x.place]?.any f.copy)⟩

-- spec: fn.closure.needs.type
def byValue (ts : List Ty) : List PermissionPlan.Entry :=
  (ts.flatMap parts).map (fun k => .omitted ⟨.take,.atom (.rigid (.permission k))⟩)

-- spec: fn.closure.needs.type
inductive Supplies (f : Facts) : Input → Supply → Prop where
  | borrow : MergedShape.Opens (env f) k t project →
      ModeInvocation.Valid (MergedScope.frame (env f) (project []).body) (demands k ts) bs →
      Supplies f ⟨UnitOperand.mode k,t,ts⟩ (.borrowed bs)
  | take : PermissionPlan.Fills (movable f t) [] (byValue ts) us →
      Supplies f ⟨.take,t,ts⟩ (.owned us)

-- spec: fn.closure.needs.type
def supply (f : Facts) : Input → Except Unit Supply
  | ⟨.read,t,ts⟩ => (ModeInvocation.call (frame f .shared t) (demands .shared ts)).map .borrowed
  | ⟨.write,t,ts⟩ => (ModeInvocation.call (frame f .exclusive t) (demands .exclusive ts)).map .borrowed
  | ⟨.take,t,ts⟩ => (PermissionPlan.fill (movable f t) [] (byValue ts)).map .owned

-- spec: fn.closure.needs.type fn.contract.find perm.merged
theorem supplied (f : Facts) (x : Input) (out : Supply) :
    supply f x = .ok out ↔ Supplies f x out := by
  constructor
  · rcases x with ⟨m,t,ts⟩
    cases m <;> rw [supply]
    · cases e : ModeInvocation.call _ _ <;> intro h <;> cases h
      exact .borrow (MergedShape.opened (env f) .shared t) ((ModeInvocation.called ..).mp e)
    · cases e : ModeInvocation.call _ _ <;> intro h <;> cases h
      exact .borrow (MergedShape.opened (env f) .exclusive t) ((ModeInvocation.called ..).mp e)
    · cases e : PermissionPlan.fill _ _ _ <;> intro h <;> cases h
      exact .take ((PermissionPlan.filled ..).mp e)
  · intro h; cases h with
    | @borrow k t project ts bs opened valid =>
      cases (MergedShape.projected ..).mpr opened
      have ok := (ModeInvocation.called ..).mpr valid
      cases k <;> rw [UnitOperand.mode,supply,frame] <;> rw [ok] <;> rfl
    | take h => rw [supply,(PermissionPlan.filled ..).mpr h]; rfl

-- spec: fn.closure.needs.type
def stage (f : Facts) := Stage.ofDecision (supply f) (Supplies f) (supplied f)

-- spec: fn.closure.needs.type perm.tuple.parts
theorem count (ok : Supplies f x out) :
    (match out with
      | .borrowed bs => bs.length
      | .owned us => us.length) = (x.requested.flatMap parts).length := by
  cases ok with
  | @take t ts us h =>
    change us.length = (ts.flatMap parts).length
    rw [← PermissionPlan.preserves_slots _ h,byValue,List.length_map]
  | @borrow k t p ts bs _ h =>
    have eq := congrArg List.length (ModeInvocation.order h)
    rw [List.length_map] at eq
    change bs.length = (ts.flatMap parts).length
    rw [eq]
    suffices ∀ i, (BorrowPaths.block i (demands k ts)).length = (ts.flatMap parts).length from this 0
    clear h eq
    induction ts with
    | nil => intro i; rfl
    | cons t ts ih =>
      intro i
      have size := congrArg List.length (BorrowParts.one_entry i k t).1
      rw [List.length_map] at size
      change (BorrowPaths.block i ((k,t)::demands k ts)).length = _
      rw [BorrowPaths.block,List.length_append,size,ih,List.flatMap_cons,List.length_append]

-- spec: fn.closure.needs.type fn.contract.find.choice
theorem reuse (ok : (movable f t).compatible x y = true) (same : x.place = y.place) :
    ∃ n, (parts t)[x.place]? = some n ∧ f.copy n = true := by
  simp only [movable,same,ne_eq,not_true_eq_false,decide_false,Bool.false_or] at ok
  rw [same]
  cases h : (parts t)[y.place]? with
  | none => rw [h] at ok; cases ok
  | some n => exact ⟨n,rfl,by rw [h] at ok; exact ok⟩

end Reference.Validity.ClosureFixed
