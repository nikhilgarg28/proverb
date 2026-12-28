import Reference.Validity.BorrowSearch

/-! The outer pass may defer a request. A side, once tried, must
satisfy every request assigned to it. Both use the same declaration
order and neither retries a previously chosen permission. -/
namespace Reference.Validity.BorrowSequence
open BorrowParts BorrowSearch

-- spec: perm.merged perm.tuple.parts
abbrev Slot := Need × Option Nat

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
def scan (s : Shelf) : List Binding → List Need → List Slot
  | _,[] => []
  | prior,n :: ns =>
    match pick s prior n with
    | none => (n,none) :: scan s prior ns
    | some p => (n,some p) :: scan s (⟨n,p⟩ :: prior) ns

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
inductive Scans (s : Shelf) : List Binding → List Need → List Slot → Prop where
  | empty : Scans s prior [] []
  | later : Pick s prior n none → Scans s prior ns xs →
      Scans s prior (n :: ns) ((n,none) :: xs)
  | found : Pick s prior n (some p) → Scans s (⟨n,p⟩ :: prior) ns xs →
      Scans s prior (n :: ns) ((n,some p) :: xs)

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
theorem scanned (s : Shelf) (prior : List Binding) (ns : List Need) (xs : List Slot) :
    scan s prior ns = xs ↔ Scans s prior ns xs := by
  constructor
  · rintro rfl
    induction ns generalizing prior with
    | nil => exact .empty
    | cons n ns ih =>
      rw [scan]
      cases h : pick s prior n
      · exact .later ((picked ..).mp h) (ih _)
      · exact .found ((picked ..).mp h) (ih _)
  · intro h
    induction h with
    | empty => rfl
    | later h _ ih | found h _ ih => rw [scan,(picked ..).mpr h]; simp only [ih]

-- spec: perm.merged perm.tuple.parts
def stage (s : Shelf) (prior : List Binding) : Stage (List Need) (List Slot) Unit :=
  Stage.ofDecision (fun ns => Except.ok (ε := Unit) (scan s prior ns)) (Scans s prior)
    (fun ns xs => by rw [Except.ok.injEq,scanned])

-- spec: perm.merged perm.tuple.parts
theorem ordered (h : Scans s prior ns xs) : xs.map Prod.fst = ns := by
  induction h with
  | empty => rfl
  | later _ _ ih | found _ _ ih => simp [ih]

-- spec: perm.merged perm.tuple.parts
def used : List Slot → List Binding
  | [] => []
  | (_,none) :: xs => used xs
  | (n,some p) :: xs => ⟨n,p⟩ :: used xs

-- spec: perm.merged perm.tuple.parts
theorem respects (h : Scans s prior ns xs) :
    ∀ a ∈ used xs, ∀ b ∈ prior, Compatible a b := by
  induction h with
  | empty => simp [used]
  | later _ _ ih => exact ih
  | found ok _ ih =>
    intro a m b mem
    rcases List.mem_cons.mp m with rfl | tail
    · exact (taken_part ok).2 _ mem
    · exact ih _ tail b (List.mem_cons_of_mem _ mem)

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
theorem coexist (h : Scans s prior ns xs) :
    (used xs).Pairwise (fun a b => Compatible b a) := by
  induction h with
  | empty => exact .nil
  | later _ _ ih => exact ih
  | found _ run ih =>
    exact .cons (fun a m => respects run a m _ List.mem_cons_self) ih

-- spec: perm.merged perm.tuple.parts
def filled (b : Binding) : Slot := (b.need,some b.place)

-- spec: perm.merged perm.tuple.parts
def collect : List Slot → Except Unit (List Binding)
  | [] => .ok []
  | (_,none) :: _ => .error ()
  | (n,some p) :: xs => (collect xs).map (⟨n,p⟩ :: ·)

-- spec: perm.merged perm.tuple.parts
theorem collected (xs : List Slot) (bs : List Binding) :
    collect xs = .ok bs ↔ xs = bs.map filled := by
  constructor
  · induction xs generalizing bs with
    | nil => intro e; cases e; rfl
    | cons x xs ih =>
      rcases x with ⟨n,_|p⟩
      · intro e; cases e
      · rw [collect]
        cases h : collect xs <;> intro e <;> cases e
        rw [ih _ h]; rfl
  · rintro rfl
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [filled,collect,ih,Except.map]

-- spec: perm.merged perm.tuple.parts
theorem retained (bs : List Binding) : used (bs.map filled) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [filled,used,ih]

-- spec: perm.merged perm.tuple.parts
def supply (s : Shelf) (ns : List Need) := collect (scan s [] ns)

-- spec: perm.merged perm.tuple.parts
def Supplies (s : Shelf) (ns : List Need) (bs : List Binding) :=
  Scans s [] ns (bs.map filled)

-- spec: perm.merged perm.tuple.parts
theorem supplied (s : Shelf) (ns : List Need) (bs : List Binding) :
    supply s ns = .ok bs ↔ Supplies s ns bs := by
  rw [supply,collected,scanned,Supplies]

-- spec: perm.merged perm.tuple.parts
def complete (s : Shelf) := Stage.ofDecision (supply s) (Supplies s) (supplied s)

-- spec: perm.merged perm.tuple.parts
theorem all_parts (h : Supplies s ns bs) :
    bs.map Binding.need = ns ∧ bs.Pairwise (fun a b => Compatible b a) := by
  have order := ordered h
  have ok := coexist h
  rw [retained] at ok
  rw [List.map_map] at order
  exact ⟨order,ok⟩

end Reference.Validity.BorrowSequence
