import Reference.Validity.MergedUse

/-! Lookup in the two library export tables and the implicit prelude.
Ordinary import and local resolution precede this judgment. The arguments
are normalized permission types. Both spellings build the same type. -/
namespace Reference.Validity.MergedExport
open PermissionType MergedKind

-- spec: perm.merged mod.prelude
abbrev Query := List String × List Ty

-- spec: perm.merged mod.prelude
inductive Public : List String → Prop where
  | foundation : Public ["foundation","perm","Merged"]
  | standard : Public ["std","perm","Merged"]

-- spec: perm.merged mod.prelude
inductive Resolves (f : Facts) : Query → Ty → Prop where
  | exportOf : Public path → Permitted f a → Permitted f b →
      Resolves f (path,[a,b]) (.merged a b)

-- spec: perm.merged mod.prelude
def resolve (f : Facts) (q : Query) : Except Unit Ty :=
  if q.1 = ["foundation","perm","Merged"] ∨ q.1 = ["std","perm","Merged"] then
    match q.2 with
    | [a,b] => if eligible f a && eligible f b then .ok (.merged a b) else .error ()
    | _ => .error ()
  else .error ()

-- spec: perm.merged mod.prelude
theorem resolved (f : Facts) (q : Query) (t : Ty) :
    resolve f q = .ok t ↔ Resolves f q t := by
  constructor
  · rcases q with ⟨name,args⟩
    simp only [resolve]
    split
    · rename_i h
      have pub : Public name := by rcases h with rfl|rfl <;> constructor
      split
      · split
        · rename_i ok
          rw [Bool.and_eq_true,eligible_iff,eligible_iff] at ok
          intro e; cases e; exact .exportOf pub ok.1 ok.2
        · intro e; cases e
      · intro e; cases e
    · intro e; cases e
  · intro h
    cases h with
    | exportOf pub l r =>
      have ok := Bool.and_eq_true _ _ |>.mpr ⟨(eligible_iff ..).mpr l,(eligible_iff ..).mpr r⟩
      cases pub <;> exact ite_eq_left ok

-- spec: perm.merged mod.prelude
def stage (f : Facts) := Stage.ofDecision (resolve f) (Resolves f) (resolved f)

-- spec: perm.merged
theorem reexport (f : Facts) (args : List Ty) :
    resolve f (["std","perm","Merged"],args) =
      resolve f (["foundation","perm","Merged"],args) := by rfl

-- spec: perm.merged mod.prelude
theorem no_prelude (f : Facts) (args : List Ty) :
    resolve f (["Merged"],args) = .error () := by rfl

-- spec: perm.merged
theorem borrow (f : Facts) (a b : Ty) (channel : MergedUse.Channel) (k : UnitOperand.Borrow) :
    resolve f (["std","perm","Merged"],[a,b]) = .ok (.merged a b) ↔
      MergedUse.check f (.borrow channel k) (.merged a b) = .ok (.merged a b) := by
  rw [resolved,MergedUse.only_borrowed]
  constructor
  · intro h; cases h; exact ⟨by assumption,by assumption,.borrow⟩
  · exact fun h => .exportOf .standard h.1 h.2.1

end Reference.Validity.MergedExport
