import Reference.Validity.BorrowGroup

/-! Try sides in their written order. Failure of a side means that
no admissible scan of that side meets every demand. No previously
selected owner or outside permission changes during this search. -/
namespace Reference.Validity.BorrowDispatch
open BorrowParts BorrowSearch BorrowSequence BorrowGroup BorrowSource

-- spec: perm.merged
abbrev Award := Nat × List Binding

-- spec: perm.merged
inductive First (ns : List Need) : List Shelf → Award → Prop where
  | here : Supplies s ns bs → First ns (s :: ss) (0,bs)
  | next : (¬ ∃ bs, Supplies s ns bs) → First ns ss (i,bs) →
      First ns (s :: ss) (i+1,bs)

-- spec: perm.merged
def attempt (ns : List Need) : List Shelf → Except Unit Award
  | [] => .error ()
  | s :: ss =>
    match supply s ns with
    | .ok bs => .ok (0,bs)
    | .error _ => (attempt ns ss).map (fun a => (a.1+1,a.2))

-- spec: perm.merged
theorem impossible (s : Shelf) (ns : List Need) :
    supply s ns = .error () ↔ ¬ ∃ bs, Supplies s ns bs := by
  simp only [← supplied]
  cases supply s ns <;> simp

-- spec: perm.merged
theorem attempted (ns : List Need) (ss : List Shelf) (a : Award) :
    attempt ns ss = .ok a ↔ First ns ss a := by
  constructor
  · induction ss generalizing a with
    | nil => intro e; cases e
    | cons s ss ih =>
      rw [attempt]
      cases h : supply s ns with
      | ok bs => intro e; cases e; exact .here ((supplied ..).mp h)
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
    | here ok => rw [attempt,(supplied ..).mpr ok]
    | next no _ ih => rw [attempt,(impossible ..).mpr no,ih]; rfl

-- spec: perm.merged
def stage (ns : List Need) := Stage.ofDecision (attempt ns) (First ns) (attempted ns)

-- spec: perm.merged
theorem failed (ns : List Need) (ss : List Shelf) :
    attempt ns ss = .error () ↔ ∀ s ∈ ss, ¬ ∃ bs, Supplies s ns bs := by
  induction ss with
  | nil => simp [attempt]
  | cons s ss ih =>
    rw [List.forall_mem_cons,← ih,← impossible,attempt]
    cases supply s ns <;> cases attempt ns ss <;> simp [Except.map]

-- spec: perm.merged perm.tuple.parts
theorem received (h : First ns ss a) :
    (∃ s, ss[a.1]? = some s ∧ Supplies s ns a.2) ∧
      a.2.map Binding.need = ns ∧ a.2.Pairwise (fun x y => Compatible y x) := by
  induction h with
  | here ok => exact ⟨⟨_,rfl,ok⟩,all_parts ok⟩
  | next _ _ ih => exact ih

-- spec: perm.merged
def choose (c : Context) (ts : List Ticket) (m : Nat) (n : Need) :=
  attempt (bundle (demands ts m) n) (c.sides m)

-- spec: perm.merged
def Chosen (c : Context) (ts : List Ticket) (m : Nat) (n : Need) (a : Award) :=
  ∃ group, Bundle (demands ts m) n group ∧ First group (c.sides m) a

-- spec: perm.merged
theorem chosen (c : Context) (ts : List Ticket) (m : Nat) (n : Need) (a : Award) :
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

end Reference.Validity.BorrowDispatch
