import Reference.Validity.MergedExport
import Reference.Validity.BorrowReserve

/-! A bottom-up reduction at a written argument, in either channel.
Whole places have an already checked type and mode. The root footprint
is for reservations. The projections are for passing the actual parts.
Groups are the flattened tuple syntax, including () for zero parts. -/
namespace Reference.Validity.MergedOperand
open PermissionType PermissionParts MergedPlace BorrowPaths BorrowWritten BorrowReserve
open UnitOperand (Borrow)

-- spec: perm.merged
structure Value where
  roots : List Path
  slots : List BorrowParts.Part

-- spec: perm.merged
abbrev Item := Header × Value

-- spec: perm.merged perm.tuple.parts
def operand (x : Item) : Operand := ⟨x.1,x.2.roots⟩

-- spec: perm.merged
def whole (t : Ty) (p : Path) : Value :=
  ⟨[p],(BorrowParts.expand .exclusive t).map (fun x => (p ++ x.1,x.2))⟩

-- spec: perm.merged
def join (x y : Value) : Value := ⟨x.roots ++ y.roots,x.slots ++ y.slots⟩

-- spec: perm.merged perm.tuple.parts
def grouped (xs : List Item) : Value :=
  ⟨xs.flatMap (fun x => x.2.roots),xs.flatMap (fun x => x.2.slots)⟩

-- spec: perm.merged
inductive Node where
  | place (h : Header) (p : Path)
  | pair (x y : Item)
  | group (xs : List Item)

-- spec: perm.merged perm.tuple.parts
inductive Groupable : Ty → Prop where
  | tuple : Groupable (.tuple ts)
  | empty : Empty t → Groupable t

-- spec: perm.merged perm.tuple.parts
def canGroup : Ty → Bool
  | .tuple _ => true
  | t => decide (parts t = [])

-- spec: perm.merged perm.tuple.parts
theorem groupable (t : Ty) : canGroup t = true ↔ Groupable t := by
  constructor
  · cases t with
    | tuple => exact fun _ => .tuple
    | atom | merged =>
      intro e; exact .empty ((empty _).mp (of_decide_eq_true e))
  · intro h; cases h with
    | tuple => rfl
    | empty e => cases t <;> simp [canGroup,(empty _).mpr e]

-- spec: perm.merged perm.tuple.parts
inductive Forms : Header → Node → Value → Prop where
  | place : Forms h (.place h p) (whole h.2 p)
  | pair : Forms (k,.merged a b) (.pair ((k,a),x) ((k,b),y)) (join x y)
  | group : Groupable h.2 → xs.map Prod.fst = expected h →
      (xs.map operand).Pairwise Apart → Forms h (.group xs) (grouped xs)

-- spec: perm.merged perm.tuple.parts
def reduce (h : Header) : Node → Except Unit Value
  | .place g p => if signature g = signature h then .ok (whole g.2 p) else .error ()
  | .pair x y =>
    match h.2 with
    | .merged a b =>
      if signature x.1 = signature (h.1,a) ∧ signature y.1 = signature (h.1,b)
      then .ok (join x.2 y.2) else .error ()
    | _ => .error ()
  | .group xs =>
    if canGroup h.2 ∧ (xs.map Prod.fst).map signature = (expected h).map signature ∧
        BorrowReserve.check (xs.map operand)
    then .ok (grouped xs) else .error ()

-- spec: perm.merged perm.tuple.parts
theorem reduced (h : Header) (n : Node) (v : Value) :
    reduce h n = .ok v ↔ Forms h n v := by
  constructor
  · rcases h with ⟨k,t⟩
    cases n with
    | place g p =>
      rw [reduce]
      split
      · rename_i e; have eq := (exact_signature ..).mp e; cases eq; intro a; cases a; exact .place
      · intro e; cases e
    | pair x y =>
      rcases x with ⟨g,x⟩
      rcases y with ⟨j,y⟩
      cases t <;> simp only [reduce] <;> try (intro e; cases e)
      split
      · rename_i ok
        rw [exact_signature,exact_signature] at ok
        rcases ok with ⟨rfl,rfl⟩; intro e; cases e; exact .pair
      · intro e; cases e
    | group xs =>
      rw [reduce]
      split
      · rename_i ok
        rw [groupable,exact_list,BorrowReserve.checked] at ok
        intro e; cases e; exact .group ok.1 ok.2.1 ok.2.2
      · intro e; cases e
  · intro ok; cases ok with
    | place | pair => simp [reduce]
    | group t eq ap => simp [reduce,groupable,eq,t,BorrowReserve.checked,ap]

-- spec: perm.merged
def stage (_channel : MergedUse.Channel) (h : Header) :=
  Stage.ofDecision (reduce h) (Forms h) (reduced h)

-- spec: perm.merged
theorem channels (h : Header) (n : Node) :
    (stage .parameter h).check n = (stage .entry h).check n := rfl

-- spec: perm.merged
theorem reuse (k : Borrow) (t : Ty) (p : Path) :
    let x := whole t p
    reduce (k,.merged t t) (.pair ((k,t),x) ((k,t),x)) = .ok (join x x) :=
  (reduced ..).mpr .pair

-- spec: perm.merged perm.tuple.parts
theorem lend_group (ok : Forms h (.group xs) v) :
    lend h (.group (xs.map operand)) = .ok (xs.map operand) ∧
      BorrowReserve.check (xs.map operand) = true := by
  cases ok with
  | group _ eq ap =>
    refine ⟨(lent ..).mpr (.group ?_),(BorrowReserve.checked _).mpr ap⟩
    rw [List.map_map]; exact eq

-- spec: perm.merged
theorem alternatives (ok : Forms (k,.merged a b) n v)
    (nonempty : ¬ Empty (.merged a b)) :
    (∃ p, n = .place (k,.merged a b) p ∧ v = whole (.merged a b) p) ∨
    (∃ x y, n = .pair ((k,a),x) ((k,b),y) ∧ v = join x y) := by
  cases ok with
  | place => exact .inl ⟨_,rfl,rfl⟩
  | pair => exact .inr ⟨_,_,rfl,rfl⟩
  | group can => cases can; exact (nonempty (by assumption)).elim

-- spec: perm.merged
def inputs : Node → List Item
  | .place _ _ => []
  | .pair x y => [x,y]
  | .group xs => xs

-- spec: perm.merged
inductive Built : Item → Prop where
  | node : Forms h n v → (∀ x ∈ inputs n, Built x) → Built (h,v)

-- spec: perm.merged perm.tuple.parts
theorem layout (ok : Built x) : x.2.slots.map Prod.snd = parts x.1.2 := by
  induction ok with
  | @node h n v step _ ih =>
    cases step with
    | place =>
      simp only [whole,List.map_map]
      exact BorrowParts.keys (BorrowParts.visits _ _)
    | @pair _ a b x y =>
      rw [join,List.map_append,parts]
      have l := ih _ (List.mem_cons_self)
      have r := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact congr (congrArg List.append l) r
    | @group h xs _ eq _ =>
      change (xs.flatMap fun x => x.2.slots).map Prod.snd = parts h.2
      rw [List.map_flatMap]
      have each : xs.flatMap (fun x => x.2.slots.map Prod.snd) =
          (xs.map Prod.fst).flatMap (fun g => parts g.2) := by
        rw [List.flatMap_map]
        rw [List.flatMap_def,List.flatMap_def]
        exact congrArg List.flatten (List.map_congr_left fun x m => ih x m)
      rw [each,eq,expected,List.flatMap_map]
      exact BorrowFields.same_parts _

end Reference.Validity.MergedOperand
