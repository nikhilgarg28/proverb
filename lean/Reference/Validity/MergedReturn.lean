import Reference.Validity.MergedLoan
import Reference.Validity.MergedEffect

/-! Return from an exclusive borrow. Read final arguments from one
common post-state, retaining the shape of the parameter. In particular
two occurrences of the same actual share one new observation. -/
namespace Reference.Validity.MergedReturn
open MergedLoan MergedEffect MergedPlace PermissionType

-- spec: core.check.merged
inductive Final (V : Type) where
  | actual (parts : List (Store V))
  | empty
  | pair (left right : Final V)

-- spec: core.check.merged
def read (σ : Store V) : Plan → Final V
  | .actual ps => .actual (ps.map (view σ))
  | .empty => .empty
  | .pair a b => .pair (read σ a) (read σ b)

-- spec: core.check.merged
inductive Reads (σ : Store V) : Plan → Final V → Prop where
  | actual : Reads σ (.actual ps) (.actual (ps.map (view σ)))
  | empty : Reads σ .empty .empty
  | pair : Reads σ l a → Reads σ r b → Reads σ (.pair l r) (.pair a b)

-- spec: core.check.merged
theorem contents (σ : Store V) (p : Plan) (u : Final V) :
    read σ p = u ↔ Reads σ p u := by
  constructor
  · rintro rfl
    induction p with
    | actual => exact .actual
    | empty => exact .empty
    | pair _ _ l r => exact .pair l r
  · intro h
    induction h with
    | actual | empty => rfl
    | pair _ _ l r => rw [read,l,r]

-- spec: core.check.merged
abbrev Output (V : Type) := Store (Snapshot V) × Final (Snapshot V)

-- spec: core.check.merged
def finish (σ : Store V) (p : Plan) : Output V :=
  let post := refresh σ (addresses p)
  (post, read post p)

-- spec: core.check.merged
def Returns (σ : Store V) (p : Plan) (o : Output V) :=
  Refreshed σ (addresses p) o.1 ∧ Reads o.1 p o.2

-- spec: core.check.merged
theorem finished (σ : Store V) (p : Plan) (o : Output V) :
    finish σ p = o ↔ Returns σ p o := by
  rcases o with ⟨post,u⟩
  simp only [finish,Prod.mk.injEq,Returns,← refreshed,← contents]
  constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩

-- spec: core.check.merged
def stage (σ : Store V) : Stage Plan (Output V) Unit :=
  Stage.ofDecision (fun p => Except.ok (ε := Unit) (finish σ p)) (Returns σ)
    (by intro p o; rw [Except.ok.injEq,finished])

-- spec: core.check.merged
def call (σ : Store V) (t : Ty) (os : Others) :=
  (pipeline .exclusive t os).thenDo (stage σ)

-- spec: core.check.merged core.check.apart
theorem called (σ : Store V) (t : Ty) (os : Others) (a : Arg) (o : Output V) :
    (call σ t os).check a = .ok o ↔
      ∃ p, Forms .exclusive t a p ∧ Clear .exclusive os p ∧ Returns σ p o := by
  rw [Stage.accepts]
  change (∃ p, (pipeline .exclusive t os).valid a p ∧ Returns σ p o) ↔ _
  simp only [← Stage.accepts,checked,and_assoc]

-- spec: core.check.merged core.check.call.part
theorem one (σ : Store V) (p : Path) :
    (finish σ (.actual [p])).1 = change σ p .endAccess := by
  funext q
  rw [ended]
  simp [finish,addresses,refresh]

-- spec: core.check.merged
theorem fresh (σ : Store V) (p : Plan) (h : q ∈ addresses p) (sub : Path) :
    (finish σ p).1 (q ++ sub) = .fresh (q ++ sub) := by
  apply ((refreshed ..).mp rfl _).2
  exact fun ok => overlaps q sub (ok q h)

-- spec: core.check.merged perm.merged core.check.call.part
theorem sibling (σ : Store V) (plan : Plan) (p xs ys : Path) (s : Side)
    (h : child p s ++ xs ∈ addresses plan) :
    (finish σ plan).1 (child p (other s) ++ ys) = .fresh (child p (other s) ++ ys) := by
  apply ((refreshed ..).mp rfl _).2
  intro ok
  have bad := (separated ..).mpr (ok _ h)
  rw [child,child,List.append_assoc,List.append_assoc,common] at bad
  cases s <;> cases bad

-- spec: core.check.merged perm.merged
theorem twice (σ : Store V) (p : Path) :
    let actual := Plan.actual [p]
    let newValue := Final.actual [fun q => Snapshot.fresh (V := V) (p ++ q)]
    (finish σ (.pair actual actual)).2 = .pair newValue newValue := by
  let both := Plan.pair (.actual [p]) (.actual [p])
  have h : view (finish σ both).1 p =
      fun q => Snapshot.fresh (V := V) (p ++ q) :=
    funext (fresh σ both (q := p) List.mem_cons_self)
  change Final.pair (.actual [view (finish σ both).1 p]) (.actual [view (finish σ both).1 p]) = _
  rw [h]

-- spec: core.check.merged perm.merged
theorem projections (σ : Store V) (a b : Ty) (p : Path) :
    (MergedPlace.stage a b p).check (.project .left) = .ok (a,child p .left) ∧
    (MergedPlace.stage a b p).check (.project .right) = .ok (b,child p .right) ∧
    content σ p = (view (view σ p) [.side .left],view (view σ p) [.side .right]) := by
  refine ⟨rfl,rfl,?_⟩
  apply Prod.ext <;> funext q <;> simp [content,view,child]

-- spec: core.check.merged
theorem intact (a b : Ty) (p : Path) :
    (MergedPlace.stage a b p).check .move = .error () ∧
    (MergedPlace.stage a b p).check .openPlace = .error () ∧
    (MergedPlace.stage a b p).check .replace = .error () ∧
    (MergedPlace.stage a b p).check .destruct = .error () :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: core.check.merged perm.merged
theorem restored (σ : Store V) (a b : Ty) (os : Others) (x y : Arg) (l r : Plan)
    (left : (pipeline .exclusive a os).check x = .ok l)
    (right : (pipeline .exclusive b os).check y = .ok r) :
    let post := refresh σ (addresses l ++ addresses r)
    (call σ (.merged a b) os).check (.merged x y) =
      .ok (post,.pair (read post l) (read post r)) := by
  have h := (checked ..).mp ((MergedLoan.pair ..).mpr ⟨left,right⟩)
  rw [called]
  exact ⟨_,h.1,h.2,(finished ..).mp rfl⟩

-- spec: core.check.merged core.check.assign
theorem set_target (σ newContent : Store V) (p sub : Path) :
    change σ p (.assign newContent) (p ++ sub) = .known (newContent (p ++ sub)) ∧
    change σ p (.replace newContent) (p ++ sub) = .known (newContent (p ++ sub)) := by
  exact ⟨((exact_effect σ p (.assign newContent) _).mp rfl _).1 ⟨sub,rfl⟩,
    ((exact_effect σ p (.replace newContent) _).mp rfl _).1 ⟨sub,rfl⟩⟩

end Reference.Validity.MergedReturn
