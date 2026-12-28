import Reference.Validity.ModeInvocation

/-! Sequential composition of two components. The generic projection
retains all four definitions even when some have zero parts. Only a
component that knows a particular permission can choose a stronger
single borrow and reborrow it for reading. -/
namespace Reference.Validity.ModeAdapter
open ModePair ModeInvocation BorrowParts BorrowSearch PermissionParts
open UnitOperand (Borrow)

-- spec: gen.trait.perm.modes gen.std.iter
def combine (a b : Pair) : Pair :=
  ⟨.tuple [a.read,b.read],.merged a.write b.write⟩

-- spec: gen.trait.perm.modes gen.std.iter
inductive Combines : Pair × Pair → Pair → Prop where
  | sequential : Combines (⟨u,v⟩,⟨x,y⟩) ⟨.tuple [u,x],.merged v y⟩

-- spec: gen.trait.perm.modes gen.std.iter
theorem combined (a b m : Pair) : combine a b = m ↔ Combines (a,b) m := by
  constructor
  · rintro rfl; exact .sequential
  · intro h; cases h; rfl

-- spec: gen.trait.perm.modes
def stage : Stage (Pair × Pair) Pair Unit :=
  Stage.ofDecision (fun p => Except.ok (ε := Unit) (combine p.1 p.2)) Combines
    (fun p m => by rw [Except.ok.injEq,combined])

-- spec: gen.trait.perm.modes
theorem well_formed (x : PermittedPair f a) (y : PermittedPair f b) :
    PermittedPair f (combine a b) := by
  refine ⟨.tuple ?_,.merged x.2 y.2⟩
  intro t h
  rcases List.mem_cons.mp h with rfl | m
  · exact x.1
  · cases List.mem_singleton.mp m; exact y.1

-- spec: gen.trait.perm.modes gen.std.iter
theorem iterator (a b : Pair) :
    ModeLibrary.check (combine a b) .iterator
      ⟨some ModeLibrary.bounds,some ModeLibrary.bounds,[ModeLibrary.entries]⟩ =
    .ok [[(.shared,.tuple [a.read,b.read]),(.exclusive,.merged a.write b.write)]] :=
  ModeLibrary.iterator _

-- spec: gen.trait.perm.modes perm.tuple.parts
theorem projections (a b : Pair) :
    parts (combine a b).read = parts a.read ++ parts b.read ∧
    parts (combine a b).write = parts a.write ++ parts b.write := by
  simp [combine,parts]

-- spec: gen.trait.perm.modes perm.tuple.parts
theorem all_occurrences (ok : call c (headers (combine a b)) = .ok bs) :
    bs.map (fun x => x.need.key) =
      (parts a.read ++ parts b.read) ++ (parts a.write ++ parts b.write) := by
  rw [keys ((called ..).mp ok),(projections a b).1,(projections a b).2]

-- spec: gen.trait.perm.modes perm.tuple
theorem shared_twice (x y : Need) (a : x.kind = .shared) (b : y.kind = .shared) (p : Nat) :
    allow ⟨x,p⟩ ⟨y,p⟩ = true :=
  (allowed ..).mpr (.inr (.inl ⟨a,b⟩))

-- spec: gen.trait.perm.modes perm.merged
theorem opposing (i p k j : Nat) (l r : MergedPlace.Path) :
    allow ⟨⟨i,.exclusive,.side .left :: l,k⟩,p⟩
      ⟨⟨i,.exclusive,.side .right :: r,j⟩,p⟩ = true :=
  (allowed ..).mpr (.inr (.inr ⟨rfl,.split (by decide)⟩))

-- spec: gen.trait.perm.modes
theorem cross_mode (ok : call c (headers (combine a b)) = .ok bs)
    (x y : Binding) (hx : x ∈ bs) (hy : y ∈ bs)
    (r : x.need.kind = .shared) (w : y.need.kind = .exclusive) :
    x.place ≠ y.place := by
  obtain ⟨l,t,rfl,lr,tr,diff⟩ := groups ((called ..).mp ok)
  have read (u : Binding) (h : u ∈ l) :=
    ((one_entry 0 .shared (combine a b).read).2 u.need (lr ▸ List.mem_map_of_mem h)).2
  have write (u : Binding) (h : u ∈ t) :=
    ((one_entry 1 .exclusive (combine a b).write).2 u.need (tr ▸ List.mem_map_of_mem h)).2
  apply diff x _ y
  · exact (List.mem_append.mp hy).resolve_left (fun h => by cases w.symm.trans (read y h))
  · exact (List.mem_append.mp hx).resolve_right (fun h => by cases r.symm.trans (write x h))

-- spec: gen.trait.perm.modes
def grants (held : Borrow) (requested : Borrow) :=
  decide (requested = .shared ∨ held = .exclusive)

-- spec: gen.trait.perm.modes
theorem reborrow (e : MergedScope.Env) (h : MergedScope.Held) (k : Borrow) :
    MergedScope.available e k h = true ↔ grants h.mode k = true ∧
      e.allowed k h.path = true ∧ ∀ a ∈ e.reserved, BorrowReserve.Free k h.path a := by
  rw [MergedScope.eligibility,grants,decide_eq_true_eq]

-- spec: gen.trait.perm.modes
theorem one_loan (k : Borrow) :
    (grants k .shared = true ∧ grants k .exclusive = true) ↔ k = .exclusive := by
  cases k <;> decide

end Reference.Validity.ModeAdapter
