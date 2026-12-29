import Reference.Validity.BorrowSource

/-! Collect the requests routed to each owner, in declaration order.
An exclusive Merged entry is recognizable by an initial side edge.
Consecutive side edges flatten immediately nested Merged sides.
A tuple stops that descent. -/
namespace Reference.Validity.BorrowGroup
open BorrowSource BorrowParts MergedPlace

-- spec: perm.merged
def arm : Path → List Side
  | .side s :: xs => s :: arm xs
  | _ => []

-- spec: perm.merged
def demands (ts : List Ticket) (m : Nat) : List Need :=
  (ts.filter (fun t => decide (t.2 = .inside m))).map Prod.fst

-- spec: perm.merged
theorem assigned (ts : List Ticket) (m : Nat) (n : Need) :
    n ∈ demands ts m ↔ (n,Origin.inside m) ∈ ts := by
  simp [demands,List.mem_map,List.mem_filter]

-- spec: perm.merged
def Belongs (i : Nat) (n : Need) :=
  n.entry = i ∧ n.kind = .exclusive ∧ arm n.path ≠ []

-- spec: perm.merged
def Single (ns : List Need) :=
  ns ≠ [] ∧ ∃ i, ∀ n ∈ ns, Belongs i n

-- spec: perm.merged
def test (i : Nat) (n : Need) :=
  decide (n.entry = i ∧ n.kind = .exclusive ∧ arm n.path ≠ [])

-- spec: perm.merged
def single : List Need → Bool
  | [] => false
  | x :: xs => (x :: xs).all (test x.entry)

-- spec: perm.merged
theorem single_iff (ns : List Need) : single ns = true ↔ Single ns := by
  cases ns with
  | nil => simp [single,Single]
  | cons x xs =>
    rw [single,List.all_eq_true]
    simp only [test,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨List.cons_ne_nil _ _,x.entry,h⟩
    · rintro ⟨_,i,h⟩
      rw [(h x List.mem_cons_self).1]
      exact h

-- spec: perm.merged
def bundle (ns : List Need) (n : Need) : List Need :=
  if single ns then ns.filter (fun y => decide (arm y.path = arm n.path)) else ns

-- spec: perm.merged
inductive Bundle (ns : List Need) (n : Need) : List Need → Prop where
  | together : ¬ Single ns → Bundle ns n ns
  | separately : Single ns →
    Bundle ns n (ns.filter (fun y => decide (arm y.path = arm n.path)))

-- spec: perm.merged
theorem grouped (ns : List Need) (n : Need) (out : List Need) :
    bundle ns n = out ↔ Bundle ns n out := by
  constructor
  · rintro rfl
    unfold bundle
    split
    · exact .separately ((single_iff ..).mp (by assumption))
    · exact .together (mt (single_iff ..).mpr (by assumption))
  · intro h
    cases h with
    | together no => rw [bundle,ite_eq_right (mt (single_iff ..).mp no)]
    | separately yes => rw [bundle,ite_eq_left ((single_iff ..).mpr yes)]

-- spec: perm.merged
theorem member (ns : List Need) (x y : Need) :
    y ∈ bundle ns x ↔ y ∈ ns ∧ (Single ns → arm y.path = arm x.path) := by
  rw [bundle]
  split
  · rename_i h
    simp [List.mem_filter,(single_iff ..).mp h]
  · rename_i h
    simp [mt (single_iff ..).mpr h]

-- spec: perm.merged
theorem same (h : y ∈ bundle ns x) : bundle ns y = bundle ns x := by
  rw [bundle,bundle]
  split
  · rw [((member ..).mp h).2 ((single_iff ..).mp (by assumption))]
  · rfl

-- spec: perm.merged
theorem mixed (a : x ∈ ns) (b : y ∈ ns) (ne : x.entry ≠ y.entry) (n : Need) :
    bundle ns n = ns := by
  apply (grouped ..).mpr
  apply Bundle.together
  rintro ⟨_,i,h⟩
  exact ne ((h x a).1.trans (h y b).1.symm)

-- spec: perm.merged
theorem includes_self (h : x ∈ ns) : x ∈ bundle ns x :=
  (member ..).mpr ⟨h,fun _ => rfl⟩

-- spec: perm.merged
theorem only_sides (h : x ∈ ns) (k : y ∈ ns) (ne : bundle ns x ≠ bundle ns y) :
    x.entry = y.entry ∧ x.kind = .exclusive ∧ y.kind = .exclusive ∧ arm x.path ≠ arm y.path := by
  have different : Single ns ∧ arm x.path ≠ arm y.path := by
    cases e : single ns with
    | false => exact False.elim (ne (by simp [bundle,e]))
    | true =>
      exact ⟨(single_iff ns).mp e,fun eq => ne (by rw [bundle,bundle,eq])⟩
  obtain ⟨_,i,ok⟩ := different.1
  exact ⟨(ok x h).1.trans (ok y k).1.symm,(ok x h).2.1,(ok y k).2.1,different.2⟩

-- spec: perm.merged
def stage (ns : List Need) : Stage Need (List Need) Unit :=
  Stage.ofDecision (fun n => Except.ok (ε := Unit) (bundle ns n))
    (Bundle ns) (fun n xs => by rw [Except.ok.injEq,grouped])

end Reference.Validity.BorrowGroup
