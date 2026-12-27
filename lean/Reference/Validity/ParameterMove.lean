import Reference.Validity.CopyBound
import Reference.Validity.Symbolic

/-! The uses on either side of a move from a whole abstract-parameter
local, including the store that assignment supplies to its continuation. -/
namespace Reference.Validity.ParameterMove
open Proverb.CoreSpec Proverb.CoreSpec.Kernel CopyBound

/-- A write to an entire local replaces its content and invalidates any
variant information about the old value. -/
-- spec: core.check.move core.ctx
theorem root_write (P : Program) (S : State KTm KTy) (name : String) {l}
    (found : S.lookup name = some l) (v : Content KTm KTy) :
    writes (logic P) (decls P) (oracle P) S ⟨.loc name, []⟩ v =
      .ok ((S.setContent name v).forget ⟨.loc name, []⟩) := by
  simp [writes, Symbolic.no_payload, writesHere, found, replace]
  rfl

-- spec: core.check.move core.check.hold
theorem move_local (P : Program) (S : State KTm KTy) (g : Gen KTm KTy) (name : String)
    {T a t} (found : S.lookup name = some ⟨T, a, .whole t⟩)
    (sized : T.unsized = false) (data : T.isLogical = false)
    (access : S.canWrite (logic P) ⟨.loc name, []⟩) :
    Operands.one (logic P) (decls P) (oracle P) S g (.move (.loc name)) =
      .ok ((T, t, (S.setContent name .moved).forget ⟨.loc name, []⟩), g) ↔ isCopy P T = false := by
  rw [Read.move_run, place, found]
  change Read.moveResult (logic P) (decls P) (oracle P) S ((⟨.loc name, []⟩, T, .whole t), g) = _ ↔ _
  have cls : (oracle P).copy T = isCopy P T := rfl
  cases mark : isCopy P T <;>
    simp [Read.moveResult, cls, mark, sized, data, (Access.write (logic P) S _).mpr access,
      root_write P S name found, Except.mapError, Functor.map, Except.map]

-- spec: types.param.copy core.check.move core.check.hold
theorem unbounded_move (P : Program) (S : State KTm KTy) (g : Gen KTm KTy) (name x : String)
    {a t} (found : S.lookup name = some ⟨.param x, a, .whole t⟩) (absent : ¬ Bound x P.scope)
    (access : S.canWrite (logic P) ⟨.loc name, []⟩) :
    Operands.one (logic P) (decls P) (oracle P) S g (.move (.loc name)) =
      .ok (((.param x : Ty), t, (S.setContent name .moved).forget ⟨.loc name, []⟩), g) := by
  exact (move_local P S g name found rfl rfl access).mpr
    (Bool.eq_false_iff.mpr (fun h => absent ((parameter P x).mp h)))

-- spec: types.param.copy core.check.copy core.check.move
theorem empty_local (P : Program) (S : State KTm KTy) (g : Gen KTm KTy) (name : String)
    {T a} (found : S.lookup name = some ⟨T, a, .moved⟩) :
    Operands.one (logic P) (decls P) (oracle P) S g (.copy (.loc name)) = .error "core.check.copy" ∧
    Operands.one (logic P) (decls P) (oracle P) S g (.move (.loc name)) = .error "core.check.move" := by
  constructor
  · rw [Read.copy_run, place, found]; rfl
  · rw [Read.move_run, place, found]; rfl

-- spec: types.param.copy core.check.copy core.check.move
theorem after_move (P : Program) (S : State KTm KTy) (g : Gen KTm KTy) (name x : String)
    {a t} (found : S.lookup name = some ⟨.param x, a, .whole t⟩) (absent : ¬ Bound x P.scope)
    (access : S.canWrite (logic P) ⟨.loc name, []⟩) :
    ∃ S', Operands.one (logic P) (decls P) (oracle P) S g (.move (.loc name)) =
      .ok (((.param x : Ty), t, S'), g) ∧
      ∀ g', Operands.one (logic P) (decls P) (oracle P) S' g' (.copy (.loc name)) =
        .error "core.check.copy" ∧
        Operands.one (logic P) (decls P) (oracle P) S' g' (.move (.loc name)) =
          .error "core.check.move" := by
  refine ⟨_, unbounded_move P S g name x found absent access, fun g' => ?_⟩
  apply empty_local (T := .param x) (a := a)
  change (S.setContent name .moved).lookup name = _
  simp [Symbolic.update, found]

/-- The assignment checker passes the restored content to its actual
continuation. Its right hand side may change the store and generator.
Type conversion and right-hand side evaluation are separate judgments. -/
-- spec: types.param.copy core.check.assign
theorem reinitialize (P : Program) (S R : State KTm KTy) (g g' : Gen KTm KTy)
    (name x : String) {a a' c t U} (rhs : RVal KTm KTy) (sig : FnSig KTm KTy)
    (J : Joins KTm KTy) (rest : Stmt KTm KTy)
    (empty : S.lookup name = some ⟨.param x, a, .moved⟩)
    (access : S.canWrite (logic P) ⟨.loc name, []⟩)
    (value : (rval (logic P) (decls P) (oracle P) S (.param x) rhs).run g =
      .ok ((U, t, R), g'))
    (same : (oracle P).convTy R.logic [] U (.param x) = true)
    (target : R.lookup name = some ⟨.param x, a', c⟩) :
    (checkStmt (logic P) (decls P) (oracle P) sig J S (.assign (.loc name) rhs rest)).run g =
      (inRest (checkStmt (logic P) (decls P) (oracle P) sig J
        ((R.setContent name (.whole t)).forget ⟨.loc name, []⟩) rest)).run g' := by
  rw [checkStmt]
  simp [StateT.run_bind, place, empty, (Access.write (logic P) S _).mpr access,
    CTy.isLogical, need, value]
  simp [Bind.bind, Except.bind, same, root_write P R name target]
  rfl

/-- In the state that assignment gives its continuation, a new move
returns the newly assigned value even if the old value was different. -/
-- spec: types.param.copy core.check.assign core.check.move
theorem restored_move (P : Program) (R : State KTm KTy) (g : Gen KTm KTy)
    (name x : String) {a c} (t : KTm)
    (found : R.lookup name = some ⟨.param x, a, c⟩) (absent : ¬ Bound x P.scope)
    (access : R.canWrite (logic P) ⟨.loc name, []⟩) :
    let S := (R.setContent name (.whole t)).forget ⟨.loc name, []⟩
    Operands.one (logic P) (decls P) (oracle P) S g (.move (.loc name)) =
      .ok (((.param x : Ty), t, (S.setContent name .moved).forget ⟨.loc name, []⟩), g) := by
  intro S
  have whole : S.lookup name = some ⟨.param x, a, .whole t⟩ := by
    change (R.setContent name (.whole t)).lookup name = _
    simp [Symbolic.update, found]
  apply unbounded_move P S g name x whole absent
  refine ⟨access.1, ?_⟩
  have exclusive := access.2
  simp [State.exclusive, found, Content.sharedOpenOn] at exclusive
  simpa [State.exclusive, whole, Content.sharedOpenOn] using exclusive

/-- From every initialized writable local of an abstract parameter, exactly
one by-value operation is legal. The two independent conclusions specify
both the returned value and the store passed to the next operation. -/
-- spec: types.param.copy core.check.copy core.check.move
theorem choice (P : Program) (S : State KTm KTy) (g : Gen KTm KTy) (name x : String)
    {a t} (found : S.lookup name = some ⟨.param x, a, .whole t⟩)
    (access : S.canWrite (logic P) ⟨.loc name, []⟩) :
    let run := Operands.one (logic P) (decls P) (oracle P) S g
    let moved := (S.setContent name .moved).forget ⟨.loc name, []⟩
    (Bound x P.scope ↔ run (.copy (.loc name)) = .ok ((.param x, t, S), g) ∧
      run (.move (.loc name)) = .error "core.check.move") ∧
    (¬ Bound x P.scope ↔ run (.copy (.loc name)) = .error "core.check.copy" ∧
      run (.move (.loc name)) = .ok ((.param x, t, moved), g)) := by
  dsimp only
  by_cases bound : Bound x P.scope
  · have copied := (local_copy P S g name found (x := x)
        (by simp [normTy, normalizeTypeShape])).mpr
        ⟨bound, rfl, fun e member over => (access.1 e member over).elim⟩
    have yes : (oracle P).copy (.param x) = true := (parameter P x).mpr bound
    have denied : Operands.one (logic P) (decls P) (oracle P) S g (.move (.loc name)) =
        .error "core.check.move" := by
      rw [Read.move_run, place, found]
      change Read.moveResult (logic P) (decls P) (oracle P) S
        ((⟨.loc name, []⟩, .param x, .whole t), g) = _
      simp [Read.moveResult, yes]
    simp [bound, copied, denied]
  · simp [bound, no_bound P S g name x found bound,
      unbounded_move P S g name x found bound access]

end Reference.Validity.ParameterMove
