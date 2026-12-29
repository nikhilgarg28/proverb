import Reference.Validity.JoinOrigin

/-! At an ordinary branch join a kept proof can name historical
values. Loop *entry* and continues have the stronger CarryGate
requirement. An assignment establishes the saved versions at that
instant. A later write invalidates only the reads it overlaps. -/
namespace Reference.Validity.JoinSaved
open JoinOrigin VersionPath JoinTarget JoinFactMerge JoinFactFresh

-- spec: elab.join logic.kept
structure Bindings where
  order : List Nat
  type : Nat → Fact
  prior : Nat → List Place

variable {A : Type}

-- spec: elab.join logic.kept
def since (b : Bindings) (k : Nat) : List Event → List Place
  | [] => b.prior k
  | .write w :: xs => region w :: since b k xs
  | .learn .. :: xs => since b k xs
  | .assign j :: xs => if k = j then [] else since b k xs

-- spec: elab.join logic.kept
inductive After (b : Bindings) (k : Nat) : List Event → Place → Prop where
  | prior : p ∈ b.prior k → After b k [] p
  | here : After b k (.write w :: xs) (region w)
  | write : After b k xs p → After b k (.write w :: xs) p
  | learn : After b k xs p → After b k (.learn o q :: xs) p
  | other : k ≠ j → After b k xs p → After b k (.assign j :: xs) p

-- spec: elab.join logic.kept
theorem past (b : Bindings) (k : Nat) (xs : List Event) (p : Place) :
    p ∈ since b k xs ↔ After b k xs p := by
  constructor
  · induction xs with
    | nil => exact After.prior
    | cons a xs ih =>
      cases a with
      | write w =>
        rw [since,List.mem_cons]
        rintro (rfl|h)
        · exact .here
        · exact .write (ih h)
      | assign j =>
        rw [since]; split
        · intro m; cases m
        · exact fun m => .other (by assumption) (ih m)
      | learn => exact fun m => .learn (ih m)
  · intro h
    induction h with
    | prior m => exact m
    | here => exact List.mem_cons_self
    | write _ ih => exact List.mem_cons_of_mem _ ih
    | learn _ ih => exact ih
    | other ne _ ih => rw [since,ite_eq_right ne]; exact ih

variable (b : Bindings) (xs : List (Arm A))

-- spec: elab.join logic.kept
def Historical (k : Nat) (p : Place) :=
  ∃ a ∈ xs, Arrives a.exit ∧ ∃ w, After b k a.events w ∧ Overlap w p

-- spec: elab.join logic.kept
def stale (k : Nat) (p : Place) :=
  (arriving xs).any fun a => (since b k a.events).any fun w => touches w p

-- spec: elab.join logic.kept
theorem historical (k : Nat) (p : Place) :
    stale b xs k p = true ↔ Historical b xs k p := by
  simp only [stale,Historical,List.any_eq_true,arrival,past,overlap,and_assoc]

-- spec: elab.join logic.kept logic.version
theorem current (k : Nat) (p : Place) (v : Versions) :
    stale b xs k p = false ↔
      ∀ a ∈ xs, Arrives a.exit → run v (since b k a.events) p = v p := by
  have test (a : Arm A) :
      run v (since b k a.events) p = v p ↔
      ∀ w, After b k a.events w → ¬ Overlap w p := by
    simp only [VersionPath.unchanged,past]
  simp only [test,Bool.eq_false_iff,ne_eq,historical,Historical,not_exists,not_and]

-- spec: elab.join logic.kept
def keys := b.order.filter (marks xs)

-- spec: elab.join logic.kept
theorem key (k : Nat) :
    k ∈ keys b xs ↔ k ∈ b.order ∧ ∃ a ∈ xs, Event.assign k ∈ a.events := by
  rw [keys,List.mem_filter,marked]

-- spec: elab.join logic.kept
def snapshots : List (Nat × Place) :=
  AuxNormalize.retain [] ((keys b xs).flatMap fun k =>
    ((VersionRead.refs (b.type k)).filter (stale b xs k)).map (Prod.mk k))

-- spec: elab.join logic.kept
theorem saved (k : Nat) (p : Place) :
    (k,p) ∈ snapshots b xs ↔
      k ∈ keys b xs ∧ p ∈ VersionRead.refs (b.type k) ∧ Historical b xs k p := by
  unfold snapshots
  rw [AuxNormalize.contains ((AuxNormalize.retained ..).mp rfl)]
  simp [List.mem_flatMap,historical]

-- spec: elab.join logic.kept
theorem once : (snapshots b xs).Nodup :=
  AuxNormalize.unique ((AuxNormalize.retained ..).mp rfl)

end Reference.Validity.JoinSaved
