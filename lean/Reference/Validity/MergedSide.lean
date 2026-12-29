import Reference.Validity.MergedRuntime

/-! A side of an exclusive owner can contain its own owners behind a
tuple. Visibility is enough to route a request. Only the complete
decision for a side can certify simultaneous access to the group. -/
namespace Reference.Validity.MergedSide
open BorrowSearch BorrowParts BorrowSequence BorrowSource BorrowGroup
open BorrowDispatch (Award)

-- spec: perm.merged
structure Side where
  visible : List Shelf
  solve : Stage (List Need) (List Binding) Unit
  order : ∀ {ns bs}, solve.valid ns bs → bs.map Binding.need = ns
  safe : ∀ {ns bs}, solve.valid ns bs → bs.Pairwise (fun x y => Compatible y x)

-- spec: perm.merged
def flat (s : Shelf) : Side :=
  ⟨[s],complete s,fun h => (all_parts h).1,fun h => (all_parts h).2⟩

-- spec: perm.merged
inductive First (ns : List Need) : List Side → Award → Prop where
  | here : s.solve.valid ns bs → First ns (s :: ss) (0,bs)
  | next : (¬ ∃ bs, s.solve.valid ns bs) → First ns ss (i,bs) →
      First ns (s :: ss) (i+1,bs)

-- spec: perm.merged
def attempt (ns : List Need) : List Side → Except Unit Award
  | [] => .error ()
  | s :: ss =>
    match s.solve.check ns with
    | .ok bs => .ok (0,bs)
    | .error _ => (attempt ns ss).map (fun a => (a.1+1,a.2))

-- spec: perm.merged
theorem impossible (s : Side) (ns : List Need) :
    s.solve.check ns = .error () ↔ ¬ ∃ bs, s.solve.valid ns bs := by
  simp only [← Stage.accepts]
  cases s.solve.check ns <;> simp

-- spec: perm.merged
theorem attempted (ns : List Need) (ss : List Side) (a : Award) :
    attempt ns ss = .ok a ↔ First ns ss a := by
  constructor
  · induction ss generalizing a with
    | nil => intro e; cases e
    | cons s ss ih =>
      rw [attempt]
      cases h : s.solve.check ns with
      | ok bs => intro e; cases e; exact .here ((Stage.accepts ..).mp h)
      | error e =>
        cases e
        cases t : attempt ns ss with
        | error => intro e; cases e
        | ok b =>
          cases b
          intro e; cases e
          exact .next ((impossible ..).mp h) (ih _ t)
  · intro h
    induction h with
    | here ok => rw [attempt,(Stage.accepts ..).mpr ok]
    | next no _ ih => rw [attempt,(impossible ..).mpr no,ih]; rfl

-- spec: perm.merged
def stage (ns : List Need) := Stage.ofDecision (attempt ns) (First ns) (attempted ns)

-- spec: perm.merged
theorem failed (ns : List Need) (ss : List Side) :
    attempt ns ss = .error () ↔ ∀ s ∈ ss, ¬ ∃ bs, s.solve.valid ns bs := by
  induction ss with
  | nil => simp [attempt]
  | cons s ss ih =>
    rw [List.forall_mem_cons,← ih,← impossible,attempt]
    cases s.solve.check ns <;> cases attempt ns ss <;> simp [Except.map]

-- spec: perm.merged
theorem received (h : First ns ss a) :
    (∃ s, ss[a.1]? = some s ∧ s.solve.valid ns a.2) ∧
      a.2.map Binding.need = ns ∧ a.2.Pairwise (fun x y => Compatible y x) := by
  induction h with
  | @here s _ _ ok => exact ⟨⟨_,rfl,ok⟩,s.order ok,s.safe ok⟩
  | next _ _ ih => exact ih

-- spec: perm.merged
theorem ordinary (ns : List Need) (ss : List Shelf) :
    attempt ns (ss.map flat) = BorrowDispatch.attempt ns ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons,attempt,BorrowDispatch.attempt,ih]
    change (match (supply s ns).mapError (fun _ => ()) with
      | .ok bs => Except.ok (ε := Unit) (0,bs)
      | .error _ => (BorrowDispatch.attempt ns ss).map (fun (a : Award) => (a.1+1,a.2))) = _
    cases supply s ns <;> rfl

-- spec: perm.merged
structure Frame where
  ordinary : Shelf
  owners : List (List Side)

-- spec: perm.merged
def sides (c : Frame) (m : Nat) := c.owners[m]?.getD []

-- spec: perm.merged
def source (c : Frame) : Context :=
  ⟨c.ordinary,List.range c.owners.length,fun m => (sides c m).flatMap Side.visible⟩

-- spec: perm.merged
theorem offered (c : Frame) (m : Nat) (n : Need) :
    eligible (source c) n m = true ↔
      ∃ side ∈ sides c m, ∃ s ∈ side.visible, Offers s n := by
  rw [has_side,Has]
  constructor
  · rintro ⟨s,h,ok⟩
    obtain ⟨side,m₁,m₂⟩ := List.mem_flatMap.mp h
    exact ⟨side,m₁,s,m₂,ok⟩
  · rintro ⟨side,m₁,s,m₂,ok⟩
    exact ⟨s,List.mem_flatMap.mpr ⟨side,m₁,m₂⟩,ok⟩

-- spec: perm.merged
def choose (c : Frame) (ts : List Ticket) (m : Nat) (n : Need) :=
  attempt (bundle (demands ts m) n) (sides c m)

-- spec: perm.merged
def Chosen (c : Frame) (ts : List Ticket) (m : Nat) (n : Need) (a : Award) :=
  ∃ group, Bundle (demands ts m) n group ∧ First group (sides c m) a

-- spec: perm.merged
theorem chosen (c : Frame) (ts : List Ticket) (m : Nat) (n : Need) (a : Award) :
    choose c ts m n = .ok a ↔ Chosen c ts m n a := by
  simp only [choose,attempted,Chosen,← grouped]
  constructor
  · exact fun h => ⟨_,rfl,h⟩
  · rintro ⟨_,rfl,h⟩; exact h

-- spec: perm.merged
theorem agree (h : y ∈ bundle (demands ts m) x) :
    choose c ts m x = choose c ts m y := by
  rw [choose,choose,same h]

-- spec: perm.merged
theorem different_sides (hx : (x,Origin.inside m) ∈ ts) (hy : (y,Origin.inside m) ∈ ts)
    (a : Chosen c ts m x i) (b : Chosen c ts m y j) (ne : i.1 ≠ j.1) :
    x.entry = y.entry ∧ x.kind = .exclusive ∧ y.kind = .exclusive ∧ arm x.path ≠ arm y.path := by
  apply only_sides ((assigned ..).mpr hx) ((assigned ..).mpr hy)
  intro eq
  have h : choose c ts m x = choose c ts m y := by rw [choose,choose,eq]
  rw [(chosen ..).mpr a,(chosen ..).mpr b] at h
  exact ne (congrArg Prod.fst (Except.ok.inj h))

-- spec: perm.merged
theorem found_request (ok : Chosen c ts m n a) (mem : (n,Origin.inside m) ∈ ts) :
    ∃ b ∈ a.2, b.need = n := by
  obtain ⟨g,h,r⟩ := ok
  apply List.mem_map.mp
  rw [(received r).2.1,← (grouped ..).mpr h]
  exact includes_self ((assigned ..).mpr mem)

end Reference.Validity.MergedSide
