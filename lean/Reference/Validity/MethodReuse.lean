import Reference.Validity.MethodSchedule
import Reference.Validity.LawReview

/-! Connect a completed declaration batch to proof dependency review.
The symbolic plan may contain many uses of the same default. Every
one can consult the original saved result. The review still has to
justify its dependency order and logical totality. -/
namespace Reference.Validity.MethodReuse
open MethodDefault MethodSchedule SignatureSchedule LawAdmission LawGraph

-- spec: gen.trait.default core.check.generic-logic
def replace (d : Library) (p : Checks) (test : Nat → Definition → Except Unit Unit) : Checks :=
  let step := fun k => match d k with
    | none => p.kernel.check k
    | some m => test k m
  ⟨Stage.ofDecision step (fun k _ => step k = .ok ()) (by intro k a; cases a; rfl),p.totality⟩

-- spec: gen.trait.default core.check.generic-logic
def cached (d : Library) (p : Checks) (t : Table (Option Unit)) :=
  replace d p fun k m => match t (key k m) with
    | some (some a) => .ok a
    | _ => .error ()

-- spec: gen.trait.default core.check.generic-logic
def fresh (d : Library) (p : Checks) (body : Stage Obligation Unit Unit) :=
  replace d p fun _ m => body.check (abstractJob m)

-- spec: gen.trait.default core.check.generic-logic
theorem equivalent (ds : List SignatureOrder.Link) (ordered : ∃ r, SignatureOrder.Order ds r)
    (body : Stage Obligation Unit Unit) (d : Library) (ids : List Nat)
    (t : Batch (Option Unit))
    (steps : Steps (Fires (fire ds (run body d))) (.ok (start d ids)) (.ok t))
    (done : t.todo = []) (p : Checks) (q : Plan)
    (covered : ∀ k ∈ q.keys, ∀ m, d k.decl = some m → k.decl ∈ ids)
    (verdict : Bool) :
    LawReview.review (cached d p t.saved) q = .ok verdict ↔
      LawReview.review (fresh d p body) q = .ok verdict := by
  have same (k : LawTarget.Key) (h : k ∈ q.keys) :
      (cached d p t.saved).kernel.valid k.decl () ↔ (fresh d p body).kernel.valid k.decl () := by
    simp only [cached,fresh,replace,Stage.ofDecision]
    cases eq : d k.decl with
    | none => rfl
    | some m =>
      obtain ⟨a,read,yes⟩ := saved ds ordered body d ids t steps done _ (covered k h m eq) m eq
      simp only [read,(body.accepts ..).mpr yes]
  have iff : LawReview.Approved (cached d p t.saved) q ↔
      LawReview.Approved (fresh d p body) q :=
    and_congr_right fun _ => forall_congr' fun k => forall_congr' fun h =>
      and_congr (same k h) Iff.rfl
  rw [LawReview.reviewed,LawReview.reviewed,iff]

-- spec: gen.trait.default core.check.generic-logic
def present (d : Library) (t : Table (Option Unit)) (k : Nat) : Bool :=
  match d k with
  | none => true
  | some m => (t (key k m)).join.isSome

-- spec: gen.trait.default core.check.generic-logic
def review (d : Library) (p : Checks) (t : Table (Option Unit)) (q : Plan) :=
  if q.keys.all (fun k => present d t k.decl) then LawReview.review (cached d p t) q
  else .error ()

-- spec: gen.trait.default core.check.generic-logic
theorem incomplete (d : Library) (p : Checks) (t : Table (Option Unit)) (q : Plan)
    (k : LawTarget.Key) (mem : k ∈ q.keys) (m : Definition) (eq : d k.decl = some m)
    (no : (t (key k.decl m)).join = none) :
    review d p t q = .error () := by
  unfold review
  split
  · rename_i h
    have found := List.all_eq_true.mp h k mem
    simp [present,eq,no] at found
  · rfl

-- spec: gen.trait.default core.check.generic-logic
theorem preserves (ds : List SignatureOrder.Link) (ordered : ∃ r, SignatureOrder.Order ds r)
    (body : Stage Obligation Unit Unit) (d : Library) (ids : List Nat)
    (t : Batch (Option Unit))
    (steps : Steps (Fires (fire ds (run body d))) (.ok (start d ids)) (.ok t))
    (done : t.todo = []) (p : Checks) (q : Plan)
    (covered : ∀ k ∈ q.keys, ∀ m, d k.decl = some m → k.decl ∈ ids) :
    review d p t.saved q = LawReview.review (fresh d p body) q := by
  have all : q.keys.all (fun k => present d t.saved k.decl) = true := by
    apply List.all_eq_true.mpr
    intro k h
    unfold present
    cases eq : d k.decl with
    | none => rfl
    | some m =>
      obtain ⟨a,read,_⟩ := saved ds ordered body d ids t steps done _ (covered k h m eq) m eq
      simp [read]
  rw [review,ite_eq_left all]
  have same := equivalent ds ordered body d ids t steps done p q covered
  cases h : LawReview.review (cached d p t.saved) q with
  | ok b => exact ((same b).mp h).symm
  | error e =>
    rw [(LawReview.incomplete _ q e).mpr ((LawReview.incomplete ..).mp h)]

end Reference.Validity.MethodReuse
