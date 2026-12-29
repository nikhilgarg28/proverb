import Reference.Validity.JoinCover

/-! Each field selector records its ordinal and the resolved sibling
type reads at that level. Array elements, ranges, variants and either
side of Merged use the enclosing field as their smallest region. -/
namespace Reference.Validity.JoinTarget
open VersionPath JoinRegion JoinCover

-- spec: elab.join
inductive Step where
  | field (index : Nat) (mentioned : List Nat)
  | element | range | payload | merged

-- spec: elab.join
structure Write where
  localId : Nat
  whole : Bool
  path : List Step

-- spec: elab.join
def fields : List Step → List Nat
  | .field i _ :: xs => i :: fields xs
  | _ => []

-- spec: elab.join
def independent : List Step → Bool
  | .field i uses :: xs => !(uses.any fun k => decide (k = i)) && independent xs
  | _ => true

-- spec: elab.join
inductive Through : List Step → List Nat → Prop where
  | endAt : Through [] []
  | element : Through (.element :: xs) []
  | range : Through (.range :: xs) []
  | payload : Through (.payload :: xs) []
  | merged : Through (.merged :: xs) []
  | field : Through xs ps → Through (.field i reads :: xs) (i::ps)

-- spec: elab.join
inductive Dependent : List Step → Prop where
  | here : i ∈ uses → Dependent (.field i uses :: xs)
  | deeper : Dependent xs → Dependent (.field i uses :: xs)

-- spec: elab.join
theorem path (xs : List Step) (ps : List Nat) : fields xs = ps ↔ Through xs ps := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .endAt
    | cons x xs ih =>
      cases x <;> first | exact .field ih | constructor
  · intro h; induction h with
    | field _ ih => rw [fields,ih]
    | _ => rfl

-- spec: elab.join
theorem dependency (xs : List Step) : independent xs = false ↔ Dependent xs := by
  induction xs with
  | nil => constructor <;> intro h <;> cases h
  | cons x xs ih =>
    cases x with
    | field i uses =>
      have hit : (uses.any fun k => decide (k = i)) = true ↔ i ∈ uses := by
        simp only [List.any_eq_true,decide_eq_true_eq,exists_eq_right]
      rw [independent,Bool.and_eq_false_iff,Bool.not_eq_false',hit,ih]
      constructor
      · exact fun h => h.elim Dependent.here Dependent.deeper
      · intro h; cases h with
        | here m => exact .inl m
        | deeper m => exact .inr m
    | _ => constructor <;> intro h <;> cases h

-- spec: elab.join
def region (w : Write) : Place :=
  ⟨w.localId,if w.whole && independent w.path then fields w.path else []⟩

-- spec: elab.join
def Target (w : Write) (p : Place) :=
  p.home = w.localId ∧
    ((w.whole = true ∧ ¬Dependent w.path ∧ Through w.path p.path) ∨
     ((w.whole = false ∨ Dependent w.path) ∧ p.path = []))

-- spec: elab.join
theorem targeted (w : Write) (p : Place) : region w = p ↔ Target w p := by
  cases p with
  | mk id ps =>
    simp only [region,Target,Place.mk.injEq,← dependency,← path]
    cases w.whole <;> cases independent w.path <;> simp [eq_comm]

-- spec: elab.join
theorem ancestor (w : Write) : Covers (region w) ⟨w.localId,fields w.path⟩ := by
  constructor
  · rfl
  · simp only [region]; split
    · exact ⟨[],List.append_nil _⟩
    · exact ⟨_,rfl⟩

-- spec: elab.join
def listing (order : List Place) (ws : List Write) := emit order (ws.map region)

-- spec: elab.join
def Valid (order : List Place) (ws : List Write) (out : List Place) :=
  ∃ ps, Each Target ws ps ∧ Lists ps order out

-- spec: elab.join
theorem projected (ws : List Write) (ps : List Place) : ws.map region = ps ↔ Each Target ws ps := by
  constructor
  · rintro rfl; induction ws with
    | nil => exact .nil
    | cons w _ ih => exact .cons ((targeted ..).mp rfl) ih
  · intro h; induction h with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons,(targeted ..).mpr h,ih]

-- spec: elab.join
theorem listed (order : List Place) (ws : List Write) (out : List Place) :
    listing order ws = out ↔ Valid order ws out := by
  rw [listing,emitted]
  constructor
  · exact fun h => ⟨_,(projected ..).mp rfl,h⟩
  · rintro ⟨ps,t,h⟩; rw [(projected ..).mpr t]; exact h

-- spec: elab.join
def stage (order : List Place) : Stage (List Write) (List Place) Unit :=
  Stage.ofDecision (fun ws => Except.ok (ε := Unit) (listing order ws))
    (Valid order) (by intro ws ps; rw [Except.ok.injEq,listed])

-- spec: elab.join
theorem captured (all : ∀ w ∈ ws, region w ∈ order) (m : w ∈ ws) :
    ∃ p ∈ listing order ws, Covers p ⟨w.localId,fields w.path⟩ := by
  have coversAll : ∀ p ∈ ws.map region, p ∈ order := by
    intro p mem
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mem
    exact all u mu
  obtain ⟨p,inList,h,_⟩ := every coversAll (List.mem_map_of_mem m)
  exact ⟨p,inList,trans h (ancestor w)⟩

end Reference.Validity.JoinTarget
