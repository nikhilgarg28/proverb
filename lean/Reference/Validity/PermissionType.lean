import Reference.Validity.Stage

/-! The resolver labels selected projections by their fully substituted
identity. A dictionary contains the reduced definitions of the known
members. An unresolved projection is an opaque identity, just like a
named permission, even if another declaration has the same spelling.
A Discard guarantee on a binder can establish emptiness of a Drop need
without identifying that need with the unit type. -/
namespace Reference.Validity.PermissionType

-- spec: perm.lookup.normalize perm.tuple.parts
inductive Shape (A : Type) where
  | atom (a : A)
  | tuple (fields : List (Shape A))
  | merged (left right : Shape A)

-- spec: perm.lookup.normalize perm.tuple.parts
inductive Leaf where
  | permission (identity : Nat)
  | emptyNeed (identity : Nat)
  deriving DecidableEq

-- spec: perm.lookup.normalize
abbrev Ty := Shape Leaf

-- spec: perm.lookup.normalize
inductive Name where
  | rigid (leaf : Leaf)
  | associated (key : Nat)

-- spec: perm.lookup.normalize
abbrev Request := Shape Name

-- spec: perm.lookup.normalize
abbrev Definitions := Nat → Ty

-- spec: perm.lookup.normalize
def resolve (d : Definitions) : Request → Ty
  | .atom (.rigid a) => .atom a
  | .atom (.associated k) => d k
  | .tuple xs => .tuple (xs.map (resolve d))
  | .merged l r => .merged (resolve d l) (resolve d r)

-- spec: perm.lookup.normalize
inductive Resolves (d : Definitions) : Request → Ty → Prop where
  | rigid : Resolves d (.atom (.rigid a)) (.atom a)
  | member : Resolves d (.atom (.associated k)) (d k)
  | tuple {ps : List (Request × Ty)} :
      (∀ p ∈ ps, Resolves d p.1 p.2) →
      Resolves d (.tuple (ps.map Prod.fst)) (.tuple (ps.map Prod.snd))
  | merged : Resolves d l x → Resolves d r y →
      Resolves d (.merged l r) (.merged x y)

-- spec: perm.lookup.normalize
theorem sound (d : Definitions) (t : Request) : Resolves d t (resolve d t) := by
  induction t using Shape.rec (motive_2 := fun xs =>
      ∀ x ∈ xs, Resolves d x (resolve d x)) with
  | nil _ h => cases h
  | cons x xs ih tail a m =>
    rcases List.mem_cons.mp m with rfl | mem
    · exact ih
    · exact tail a mem
  | atom a => cases a <;> rw [resolve] <;> constructor
  | merged _ _ l r => rw [resolve]; exact .merged l r
  | tuple xs ih =>
    let ps := xs.map (fun x => (x,resolve d x))
    have ok : ∀ p ∈ ps, Resolves d p.1 p.2 := by
      intro p m
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      exact ih x h
    rw [resolve]
    simpa [ps,Function.comp_def] using Resolves.tuple ok

-- spec: perm.lookup.normalize
theorem resolved (d : Definitions) (t : Request) (u : Ty) :
    resolve d t = u ↔ Resolves d t u := by
  constructor
  · rintro rfl; exact sound ..
  · intro h
    induction h with
    | rigid | member => rw [resolve]
    | merged _ _ l r => rw [resolve,l,r]
    | tuple _ ih =>
      rw [resolve,List.map_map]
      exact congrArg Shape.tuple (List.map_congr_left (fun x m => ih x m))

-- spec: perm.lookup.normalize
def stage (d : Definitions) : Stage Request Ty Unit :=
  Stage.ofDecision (fun t => Except.ok (ε := Unit) (resolve d t)) (Resolves d)
    (fun t o => by rw [Except.ok.injEq,resolved])

-- spec: perm.lookup.normalize
def extend (d : Definitions) (key : Nat) (rhs : Request) : Definitions :=
  fun k => if k = key then resolve d rhs else d k

-- spec: perm.lookup.normalize
theorem expanded (d : Definitions) (key : Nat) (rhs : Request) :
    let e := extend d key rhs
    (∀ u, Resolves e (.atom (.associated key)) u ↔ Resolves d rhs u) ∧
    (∀ k, k ≠ key → e k = d k) := by
  simp [extend,← resolved,resolve]
  exact fun _ no yes => False.elim (no yes)

variable {O E : Type}

-- spec: perm.lookup.normalize
def lookup (d : Definitions) (search : Stage Ty O E) : Stage Request O (Sum Unit E) :=
  (stage d).thenDo search

-- spec: perm.lookup.normalize
theorem searched (d : Definitions) (search : Stage Ty O E) (t : Request) (o : O) :
    (lookup d search).check t = .ok o ↔ ∃ u, Resolves d t u ∧ search.valid u o :=
  (lookup d search).accepts t o

-- spec: perm.lookup.normalize
theorem before (d : Definitions) (search : Stage Ty O E) (k : Nat) :
    (lookup d search).check (.atom (.associated k)) =
      (search.check (d k)).mapError Sum.inr := by
  have h : (stage d).check (.atom (.associated k)) = .ok (d k) :=
    ((stage d).accepts ..).mpr .member
  simp only [lookup,Stage.thenDo,h]
  cases search.check (d k) <;> rfl

-- spec: perm.lookup.normalize
theorem rejection (d : Definitions) (search : Stage Ty O E) (t : Request) (e : Sum Unit E) :
    (lookup d search).check t = .error e ↔
    ∃ u f, Resolves d t u ∧ search.rejects u f ∧ e = .inr f := by
  rw [(lookup d search).errors]
  cases e with
  | inl err =>
    change (¬ ∃ u, Resolves d t u) ↔ _
    exact iff_of_false (fun h => h ⟨_,sound d t⟩) (by rintro ⟨_,_,_,_,h⟩; cases h)
  | inr err =>
    change (∃ u, Resolves d t u ∧ search.rejects u err) ↔ _
    exact ⟨fun ⟨u,h,r⟩ => ⟨u,err,h,r,rfl⟩,by rintro ⟨u,_,h,r,e⟩; cases e; exact ⟨u,h,r⟩⟩

end Reference.Validity.PermissionType
