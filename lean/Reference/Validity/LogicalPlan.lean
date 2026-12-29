import Reference.Validity.LogicalLift

/-! A resolved implementation and all its component requirements.
The tree records declaration identities in field order. No candidate
may be invented because the requested laws happen to be true. -/
namespace Reference.Validity.LogicalPlan
open LogicalLift

-- spec: gen.std.logical
inductive Tree where
  | missing
  | node (key : Nat) {n : Nat} (children : Fin n → Tree)

-- spec: gen.std.logical
abbrev Env := Nat → Bool

-- spec: gen.std.logical
inductive Available (env : Env) : Tree → Prop where
  | here (seen : env key = true) (all : ∀ i, Available env (children i)) :
      Available env (.node key children)

-- spec: gen.std.logical
inductive Blocked (env : Env) : Tree → Prop where
  | missing : Blocked env .missing
  | hidden (no : env key = false) : Blocked env (.node key children)
  | child (i : Fin n) {children : Fin n → Tree} (no : Blocked env (children i)) :
      Blocked env (.node key children)

variable (env : Env)

-- spec: gen.std.logical
def visible : Tree → Bool
  | .missing => false
  | .node k (n := n) cs => env k && (List.finRange n).all (fun i => visible (cs i))

-- spec: gen.std.logical
theorem available (t : Tree) : visible env t = true ↔ Available env t := by
  induction t with
  | missing => exact iff_of_false (by simp [visible]) (by intro h; cases h)
  | node k cs ih =>
    simp only [visible,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,ih]
    constructor
    · exact fun ⟨a,b⟩ => .here a b
    · intro h; cases h with | here a b => exact ⟨a,b⟩

-- spec: gen.std.logical
theorem blocked (t : Tree) : visible env t = false ↔ Blocked env t := by
  induction t with
  | missing => exact iff_of_true rfl .missing
  | node k cs ih =>
    constructor
    · intro h
      cases seen : env k with
      | false => exact .hidden seen
      | true =>
        simp only [visible,seen,Bool.true_and] at h
        have bad := congrArg Bool.not h
        rw [List.not_all_eq_any_not] at bad
        obtain ⟨i,_,no⟩ := List.any_eq_true.mp bad
        simp only [Bool.not_eq_true'] at no
        exact .child i ((ih i).mp no)
    · intro no
      cases no with
      | hidden h => simp [visible,h]
      | child i h =>
        cases seen : visible env (.node k cs) with
        | false => rfl
        | true =>
          cases (available ..).mp seen with
          | here _ all => exact False.elim (Bool.noConfusion
              (((available ..).mpr (all i)).symm.trans ((ih i).mpr h)))

-- spec: gen.std.logical
theorem monotone {other : Env} (extendsEnv : ∀ k, env k = true → other k = true)
    {t : Tree} (h : Available env t) : Available other t := by
  induction h with
  | here seen _ ih => exact .here (extendsEnv _ seen) ih

-- spec: gen.std.logical
structure Plan (m : Model) (g : Level) where
  tree : Tree
  establish : Available (fun _ => true) tree → Laws m g

-- spec: gen.std.logical
structure Entry (m : Model) (g : Level) where
  tree : Tree
  laws : Laws m g

variable {m : Model} {g : Level} (p : Plan m g)

-- spec: gen.std.logical
def lookup (p : Plan m g) (scope : Env) : Except Unit (Entry m g) :=
  if h : visible scope p.tree then
    .ok ⟨p.tree,p.establish (monotone scope (fun _ _ => rfl) ((available ..).mp h))⟩
  else .error ()

-- spec: gen.std.logical
theorem found (out : Entry m g) :
    lookup p env = .ok out ↔ Available env p.tree ∧ out.tree = p.tree := by
  rw [← available,lookup]
  cases out
  split <;> simp_all
  exact eq_comm

-- spec: gen.std.logical
theorem denied (u : Unit) : lookup p env = .error u ↔ Blocked env p.tree := by
  cases u
  rw [← blocked,lookup]
  split <;> simp_all

-- spec: gen.std.logical
def stage (p : Plan m g) : Stage Env (Entry m g) Unit where
  valid scope out := Available scope p.tree ∧ out.tree = p.tree
  rejects scope _ := Blocked scope p.tree
  check := lookup p
  accepts scope out := found scope p out
  errors scope u := denied scope p u

-- spec: gen.std.logical
theorem stable {other : Env} (more : ∀ k, env k = true → other k = true)
    (out : Entry m g) (ok : lookup p env = .ok out) : lookup p other = .ok out := by
  obtain ⟨h,eq⟩ := (found ..).mp ok
  exact (found ..).mpr ⟨monotone env more h,eq⟩

end Reference.Validity.LogicalPlan
