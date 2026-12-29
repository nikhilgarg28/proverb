import Reference.Validity.MergedSchedule

/-! Core observations of the permission-modes examples. Lookup has
already resolved the actual places. In the Arena examples one terminal
observation records the live count. -/
namespace Reference.Validity.MergedCases
open PermissionType MergedPlace MergedEffect MergedLoan MergedReturn

-- spec: core.check.merged
def journal : Ty := .atom (.permission 1)

-- spec: core.check.merged
def cache : Ty := .atom (.permission 2)

-- spec: core.check.merged
def m : Path := [.slot 3]

-- spec: core.check.merged
def l := child m .left

-- spec: core.check.merged
def r := child m .right

-- spec: core.check.merged
def arg (t : Ty) (p : Path) := Arg.ordinary .exclusive t [p]

-- spec: core.check.merged
def initial : Store Nat := fun _ => 0

-- spec: core.check.merged
theorem single (σ : Store V) (t : Ty) (p : Path) :
    (call σ t []).check (arg t p) = .ok (finish σ (.actual [p])) := by
  rw [called]
  exact ⟨_,.ordinary,by simp [Clear],(finished ..).mp rfl⟩

-- spec: core.check.merged core.check.apart
theorem clash (t : Ty) (a : Arg) (p : Plan) (os : Others)
    (ok : Forms .exclusive t a p) (bad : ¬ Clear .exclusive os p) :
    (pipeline .exclusive t os).check a = .error (.inr ()) := by
  rw [Stage.errors]
  refine ⟨p,ok,?_⟩
  exact fun ⟨_,clear,_⟩ => bad clear

-- spec: core.check.merged perm.merged
theorem kept (σ : Store Nat) (h : σ l = 0) :
    (pipeline .shared journal []).check (.ordinary .shared journal [l]) = .ok (.actual [l]) ∧
    (content σ m).1 [] = 0 := by
  exact ⟨(checked ..).mpr ⟨.ordinary,by simp [Clear]⟩,h⟩

-- spec: core.check.merged perm.merged
theorem lent (a b : Ty) :
    (pipeline .exclusive (.merged b (.merged a b)) []).check
      (.merged (arg b r) (.merged (arg a l) (arg b r))) =
      .ok (.pair (.actual [r]) (.pair (.actual [l]) (.actual [r]))) := by
  rw [checked]
  exact ⟨.pair .ordinary (.pair .ordinary .ordinary),by simp [Clear]⟩

-- spec: core.check.merged perm.merged
theorem reused (t : Ty) (p : Path) :
    (pipeline .exclusive (.merged t t) []).check (.merged (arg t p) (arg t p)) =
      .ok (.pair (.actual [p]) (.actual [p])) := by
  rw [checked]
  exact ⟨.pair .ordinary .ordinary,by simp [Clear]⟩

-- spec: core.check.merged perm.merged
theorem sequential :
    let first := finish initial (.actual [l])
    let second := finish first.1 (.actual [r])
    (call initial journal []).check (arg journal l) = .ok first ∧
    (call first.1 cache []).check (arg cache r) = .ok second ∧
    (call second.1 journal []).check (arg journal l) =
      .ok (finish second.1 (.actual [l])) := ⟨single ..,single ..,single ..⟩

-- spec: core.check.merged perm.merged
theorem parameter (σ : Store Nat) :
    (call σ (.merged journal journal) []).check (.merged (arg journal m) (arg journal m)) =
      .ok (finish σ (.pair (.actual [m]) (.actual [m]))) ∧
    addresses (.pair (.actual [m]) (.actual [m])) = [m,m] ∧
    use journal journal m (.project .left) = .ok (journal,l) ∧
    use journal journal m (.project .right) = .ok (journal,r) :=
  ⟨(called ..).mpr ⟨_,.pair .ordinary .ordinary,by simp [Clear],(finished ..).mp rfl⟩,
    rfl,rfl,rfl⟩

-- spec: core.check.merged perm.merged core.check.apart
theorem simultaneous :
    (pipeline .exclusive journal [(.exclusive,r)]).check (arg journal l) =
      .error (.inr ()) := by
  apply clash _ _ _ _ .ordinary
  intro h
  rcases h l List.mem_cons_self (.exclusive,r) List.mem_cons_self with bad | bad
  · cases bad.1
  · exact opposite m [] [] bad

-- spec: core.check.merged perm.merged core.check.join elab.join
theorem joined :
    (boundary initial).check ([] ++ [r]) = .ok (refresh initial [m]) ∧
    refresh initial [m] l ≠ .known 0 := ⟨rfl,by intro h; cases h⟩

-- spec: core.check.merged perm.merged core.check.call.part
theorem lost :
    (call initial journal []).check (arg journal r) = .ok (finish initial (.actual [r])) ∧
    (finish initial (.actual [r])).1 l ≠ .known 0 := ⟨single ..,by intro h; cases h⟩

-- spec: core.check.merged perm.merged core.check.apart
theorem third :
    (pipeline .exclusive (.merged journal journal) [(.shared,m)]).check
      (.merged (arg journal m) (arg journal m)) = .error (.inr ()) := by
  apply clash _ _ _ _ (.pair .ordinary .ordinary)
  intro h
  rcases h m List.mem_cons_self (.shared,m) List.mem_cons_self with bad | bad
  · cases bad.1
  · exact overlaps m [] bad

-- spec: core.check.merged perm.merged core.check.apart
theorem shared :
    (pipeline .shared journal [(.shared,r)]).check (.ordinary .shared journal [l]) =
      .ok (.actual [l]) := by
  rw [checked]
  exact ⟨.ordinary,by simp [Clear,addresses]⟩

-- spec: core.check.merged perm.tuple.parts
theorem needs (k : UnitOperand.Borrow) (os : Others) (n : Nat) :
    (pipeline k (PermissionParts.need false n) os).check .none = .ok .empty ∧
    (pipeline k (PermissionParts.need true n) os).check .none = .error (.inl ()) :=
  ⟨(nothing ..).mpr .unmarked,by
    simp [pipeline,Stage.thenDo, MergedLoan.stage,Stage.ofDecision,build,PermissionParts.need,
      PermissionParts.parts,Except.mapError]⟩

-- spec: core.check.merged perm.merged
theorem keep_other_field :
    change initial (l ++ [.slot 1]) (.replace (fun _ => 2)) (l ++ [.slot 2]) = .known 0 ∧
    change initial (l ++ [.slot 1]) (.assign (fun _ => 2)) r = .fresh r :=
  ⟨rfl,rfl⟩

end Reference.Validity.MergedCases
