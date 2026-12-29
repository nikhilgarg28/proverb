import Reference.Validity.ProofRecheck

/-! Ordering constraints are available before checking a body. A use
from a body needs a signature, including on a recursive call. A written
opening needs the targeted body. Keep the source site on that edge.
No expanded term or assumed equation is needed to find a cycle. -/
namespace Reference.Validity.SignatureOrder
open ProofInputs ProofRecheck StrategyCycle

-- spec: logic.unfold.signature logic.unfold.application
inductive Link where
  | read (logical : Bool) (body decl : Nat)
  | opens (owner : Item) (site decl : Nat)

-- spec: logic.unfold.signature logic.unfold.application
def source : Link → Item
  | .read true b _ => .logical b
  | .read false b _ => .runtime b
  | .opens a _ _ => a

-- spec: logic.unfold.signature logic.unfold.application
def prerequisite : Link → Item
  | .read _ _ k => .signature k
  | .opens _ _ k => .logical k

-- spec: logic.unfold.signature logic.unfold.application
def project (e : Link) := edge (source e) (prerequisite e)

-- spec: logic.unfold.signature logic.unfold.application
inductive Path (ds : List Link) : Item → Item → Prop where
  | refl : Path ds a a
  | next : e ∈ ds → Path ds (prerequisite e) z → Path ds (source e) z

-- spec: logic.unfold.signature logic.unfold.application
def reaches (ds : List Link) (a b : Item) :=
  let es := ds.map project
  visit es (code b) es.length (es.map Edge.source) (code a)

-- spec: logic.unfold.signature logic.unfold.application
theorem reached (ds : List Link) (a b : Item) : reaches ds a b = true ↔ Path ds a b := by
  unfold reaches
  dsimp only
  rw [visited _ _ _ _ _ (by simp)]
  constructor
  · intro h
    generalize x : code a = i at h
    generalize y : code b = j at h
    induction h generalizing a with
    | same =>
      have eq := (faithful a b).mp (x.trans y.symm)
      cases eq
      exact .refl
    | step mem _ _ ih =>
      obtain ⟨e,here,rfl⟩ := List.mem_map.mp mem
      have eq := (faithful a (source e)).mp x
      subst a
      exact .next here (ih _ rfl y)
  · intro h
    induction h with
    | refl => exact .same
    | @next e _ mem _ ih =>
      have entry : project e ∈ ds.map project := List.mem_map_of_mem mem
      exact .step entry (List.mem_map_of_mem entry) ih

-- spec: logic.unfold.signature
def Order (ds : List Link) (whenReady : Item → Nat) :=
  ∀ e ∈ ds, whenReady (prerequisite e) < whenReady (source e)

-- spec: logic.unfold.signature logic.unfold.application
def Closing (ds : List Link) (site : Nat) :=
  ∃ a k, Link.opens a site k ∈ ds ∧ Path ds (.logical k) a

-- spec: logic.unfold.signature
theorem earlier (ds : List Link) (r : Item → Nat) (ordered : Order ds r)
    (a b : Item) (path : Path ds a b) : r b ≤ r a := by
  induction path with
  | refl => exact Nat.le_refl _
  | next mem _ ih => exact Nat.le_trans ih (Nat.le_of_lt (ordered _ mem))

-- spec: logic.unfold.signature logic.unfold.application
theorem obstructs (ds : List Link) (site : Nat) (cycle : Closing ds site) :
    ¬ ∃ r, Order ds r := by
  rintro ⟨r,h⟩
  obtain ⟨a,k,mem,back⟩ := cycle
  exact (Nat.not_lt_of_ge (earlier ds r h _ _ back)) (h _ mem)

-- spec: logic.unfold.signature logic.unfold.application
theorem append {ds : List Link} {x y z : Item} (p : Path ds x y) (q : Path ds y z) :
    Path ds x z := by
  induction p with
  | refl => exact q
  | next edge _ ih => exact .next edge (ih q)

-- spec: logic.unfold.signature logic.unfold.application
theorem through_signature (ds : List Link) (s : Nat) (b : Item)
    (body : b ≠ .signature s) (back : Path ds b (.signature s))
    (path : Path ds (.signature s) b) : ∃ site, Closing ds site := by
  generalize h : Item.signature s = x at path
  cases path with
  | refl => exact False.elim (body h.symm)
  | @next e _ mem rest =>
    cases e with
    | read log _ _ => cases log <;> contradiction
    | opens a loc k =>
      change Item.signature s = a at h
      subst a
      exact ⟨loc,_,k,mem,append rest back⟩

-- spec: logic.unfold.signature
theorem acyclic (ds : List Link) (none : ∀ site, ¬ Closing ds site)
    (e : Link) (mem : e ∈ ds) : ¬ Path ds (prerequisite e) (source e) := by
  intro h
  cases e with
  | opens a loc k => exact none loc ⟨a,k,mem,h⟩
  | read log b s =>
    have diff : source (.read log b s) ≠ .signature s := by cases log <;> simp [source]
    obtain ⟨loc,hit⟩ := through_signature ds s _ diff (.next mem .refl) h
    exact none loc hit

-- spec: logic.unfold.signature
def waiting (ds : List Link) (a : Item) := (ds.map source).filter (reaches ds a)

-- spec: logic.unfold.signature
theorem subset (ds : List Link) (e : Link) (mem : e ∈ ds) (xs : List Item) :
    (xs.filter (reaches ds (prerequisite e))).Sublist (xs.filter (reaches ds (source e))) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [List.filter_cons,List.filter_cons]
    split
    · next h =>
      have yes := (reached ds _ x).mpr (.next mem ((reached ..).mp h))
      rw [ite_eq_left yes]
      exact .cons_cons _ ih
    · split
      · exact .cons _ ih
      · exact ih

-- spec: logic.unfold.signature
theorem ranked (ds : List Link) (none : ∀ site, ¬ Closing ds site) :
    Order ds (fun a => (waiting ds a).length) := by
  intro e mem
  apply Nat.lt_of_not_ge
  intro le
  have eq : waiting ds (prerequisite e) = waiting ds (source e) :=
    (subset ds e mem _).eq_of_length_le le
  have yes : source e ∈ waiting ds (source e) :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem mem,(reached ..).mpr .refl⟩
  rw [← eq] at yes
  exact acyclic ds none e mem ((reached ..).mp (List.mem_filter.mp yes).2)

-- spec: logic.unfold.signature
theorem feasible (ds : List Link) :
    (∃ r, Order ds r) ↔ ∀ site, ¬ Closing ds site :=
  ⟨fun h site cycle => obstructs ds site cycle h,fun none => ⟨_,ranked ds none⟩⟩

-- spec: logic.unfold.signature logic.unfold.application
theorem endpoints (i : Item) (k n loc : Nat) :
    (source (.read true k n),prerequisite (.read true k n)) = (.logical k,.signature n) ∧
    (source (.read false k n),prerequisite (.read false k n)) = (.runtime k,.signature n) ∧
    (source (.opens i loc n),prerequisite (.opens i loc n)) = (i,.logical n) :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.SignatureOrder
