import Reference.Validity.MethodDefault

/-! Start one job per default at the trait, even for a trait with no
implementations. The input contains the complete list of declaration
identities in scope. Repetition due to imports cannot duplicate work.
Neither the list of receivers nor any override is an input. -/
namespace Reference.Validity.MethodSchedule
open MethodDefault ProofInputs SignatureOrder SignatureSchedule SignatureJobs

variable {A E : Type}

-- spec: gen.trait.default
abbrev Library := Nat → Option Definition

-- spec: gen.trait.default
def key (k : Nat) (m : Definition) : Item :=
  match m.kind with
  | .runtime => .runtime k
  | .logical => .logical k

-- spec: gen.trait.default
def lookup (d : Library) : Item → Option Definition
  | .logical k | .runtime k => d k
  | .signature _ => none

-- spec: gen.trait.default
theorem original (d : Library) (k : Nat) (m : Definition) :
    lookup d (key k m) = d k := by
  unfold key; split <;> rfl

-- spec: gen.trait.default
def start (d : Library) (ids : List Nat) : Batch (Option A) :=
  ⟨ids.filterMap fun k => (d k).map (key k),fun _ => none⟩

-- spec: gen.trait.default
theorem requested (d : Library) (ids : List Nat) (i : Item) :
    i ∈ (start (A := A) d ids).todo ↔
      ∃ k ∈ ids, ∃ m, d k = some m ∧ i = key k m := by
  simp only [start,List.mem_filterMap,Option.map_eq_some_iff]
  simp only [eq_comm (a := i)]

-- spec: gen.trait.default
def run (p : Stage Obligation A E) (d : Library) :=
  runAt (stage p) (lookup d)

-- spec: gen.trait.default logic.unfold.defaults
theorem every_trace (ds : List Link) (p : Stage Obligation A E) (d : Library)
    (ids : List Nat) (is : List Item) (last : Except (Item × E) (Batch (Option A)))
    (h : DefaultSchedule.Trace (fire ds (run p d)) (.ok (start d ids)) is last) :
    is.Nodup ∧ (∀ i ∈ is, ∃ k ∈ ids, ∃ m, d k = some m ∧ i = key k m) ∧
    ∀ out, last = .ok out → out.todo = [] → ∀ k ∈ ids, ∀ m, d k = some m → key k m ∈ is := by
  obtain ⟨nd,subset,complete⟩ := DefaultSchedule.once _ _ _ _ _ h
  refine ⟨nd,fun i mem => (requested (A := A) ..).mp (subset i mem),?_⟩
  intro out eq done k mem m decl
  have inside := (requested (A := A) d ids _).mpr ⟨k,mem,m,decl,rfl⟩
  exact (complete out eq _ inside).resolve_right (by simp [done])

-- spec: gen.trait.default logic.unfold.defaults
theorem exactly_once (ds : List Link) (p : Stage Obligation A E) (d : Library)
    (ids : List Nat) (out : Batch (Option A))
    (steps : Steps (Fires (fire ds (run p d))) (.ok (start d ids)) (.ok out))
    (done : out.todo = []) :
    ∃ is, DefaultSchedule.Trace (fire ds (run p d)) (.ok (start d ids)) is (.ok out) ∧
      is.Nodup ∧ ∀ i, i ∈ is ↔ ∃ k ∈ ids, ∃ m, d k = some m ∧ i = key k m := by
  obtain ⟨is,h⟩ := (DefaultSchedule.recorded ..).mp steps
  obtain ⟨nd,subset,complete⟩ := every_trace _ _ _ _ _ _ h
  refine ⟨is,h,nd,fun i => ⟨subset i,?_⟩⟩
  rintro ⟨k,mem,m,decl,rfl⟩
  exact complete _ rfl done k mem m decl

-- spec: gen.trait.default logic.unfold.defaults
theorem saved (ds : List Link) (ordered : ∃ r, Order ds r) (p : Stage Obligation A E)
    (d : Library) (ids : List Nat) (out : Batch (Option A))
    (steps : Steps (Fires (fire ds (run p d))) (.ok (start d ids)) (.ok out))
    (done : out.todo = []) (k : Nat) (mem : k ∈ ids) (m : Definition) (atSite : d k = some m) :
    ∃ a, out.saved (key k m) = some (some a) ∧ p.valid (abstractJob m) a := by
  have requestedKey := (requested (A := A) d ids (key k m)).mpr ⟨k,mem,m,atSite,rfl⟩
  obtain ⟨a,h,v⟩ := (complete_table ds ordered (stage p) (lookup d) _ _ steps done).1 _ requestedKey
  rw [original,atSite] at v
  change Checked p (some m) a at v
  cases a with
  | none => contradiction
  | some a =>
    obtain ⟨j,formedJob,good⟩ := v
    exact ⟨a,h,((formed ..).mpr formedJob).symm ▸ good⟩

-- spec: gen.trait.default
theorem fault (ds : List Link) (ordered : ∃ r, Order ds r) (p : Stage Obligation A E)
    (d : Library) (ids : List Nat) (i : Item) (e : E)
    (steps : Steps (Fires (fire ds (run p d))) (.ok (start d ids)) (.error (i,e))) :
    ∃ k ∈ ids, ∃ m, d k = some m ∧ i = key k m ∧ p.rejects (abstractJob m) e := by
  obtain ⟨mem,bad⟩ := justified ds ordered (stage p) (lookup d) _ _ _ steps
  obtain ⟨k,h,m,atSite,rfl⟩ := (requested ..).mp mem
  rw [original,atSite] at bad
  change Failed p (some m) e at bad
  obtain ⟨j,formedJob,no⟩ := bad
  exact ⟨k,h,m,atSite,rfl,((formed ..).mpr formedJob).symm ▸ no⟩

-- spec: gen.trait.default
theorem progress (ds : List Link) (ordered : ∃ r, Order ds r) (p : Stage Obligation A E)
    (d : Library) (ids : List Nat) :
    ∃ t, Steps (Fires (fire ds (run p d))) (.ok (start d ids)) t ∧
      (rules ds ordered (run p d)).Final t (meaning (run p d) (start d ids)) :=
  finishes _ ordered _ _

-- spec: gen.trait.default
theorem unique (ds : List Link) (ordered : ∃ r, Order ds r) (p : Stage Obligation A E)
    (d : Library) (ids : List Nat) (u v : Except (Item × E) (Batch (Option A)))
    (x y : Option (Table (Option A))) :
    let r := run p d
    Steps (Fires (fire ds r)) (.ok (start d ids)) u →
    Steps (Fires (fire ds r)) (.ok (start d ids)) v →
    (rules ds ordered r).Final u x → (rules ds ordered r).Final v y → x = y :=
  agree ds ordered _ _ _ _ _ _

end Reference.Validity.MethodSchedule
