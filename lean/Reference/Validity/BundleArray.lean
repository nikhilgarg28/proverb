import Reference.Validity.BundleNamed

/-! A named covering view holds the array. Its Core content is an array snapshot at every version, even across a call whose contract says nothing about length. The range expression used as a slice reads that same snapshot. -/
namespace Reference.Validity.BundleArray
open BundleAlias BundleNamed BundleIndex RestAccess

-- spec: core.check.alias
abbrev Snapshot (A : Type) (n : Nat) := {xs : List A // xs.length = n}

variable {A : Type} {n : Nat}

-- spec: core.check.alias
def observe (v : Snapshot A n) := v.val

-- spec: core.check.alias
def update (v : Snapshot A n) (writes : List (Snapshot A n)) :=
  writes.foldl (fun _ w => w) v

-- spec: core.check.alias
theorem length (v : Snapshot A n) (writes : List (Snapshot A n)) :
    (observe (update v writes)).length = n := (update v writes).property

-- spec: core.check.alias
theorem latest (v w : Snapshot A n) (writes : List (Snapshot A n)) :
    update v (writes ++ [w]) = w := by simp [update]

-- spec: core.check.alias
theorem holds_after (e : Env) (k b : Nat) (low : e i = .literal 0) (high : e j = .literal n)
    (p : SepPath.Place) (v w : Snapshot A n) (writes : List (Snapshot A n))
    (fact : List A → Prop) (ok : fact (observe w)) :
    let alias := create e k b .exclusive (.range p (some (.literal n)) i j)
    alias.target.held = .path p.root (freeze e p.path) ∧
    (holds alias [.endOf (.block b)]).outcome = .release ∧
    fact (update v (writes ++ [w])).val := by
  exact ⟨(array e (.literal n) p k low high).1,by simp [holds,create,BundleExit.schedule,
    BundleExtent.splitAt,BundleExtent.leaves,BundleExtent.restAt,BundleExit.finish],
    by rw [latest]; exact ok⟩

-- spec: core.check.alias
theorem forwarded (e : Env) (k b : Nat) (low : e i = .literal 0) (high : e j = .literal n)
    (p : SepPath.Place) (v w : Snapshot A n) :
    let alias := create e k b .exclusive (.range p (some (.literal n)) i j)
    sliceUse k alias.target = .path k [.range ⟨i,.literal 0⟩ ⟨j,.literal n⟩] ∧
    (holds alias [.returning [k]]).outcome = .transfer ∧ observe (update v [w]) = w.val := by
  letI : LawfulBEq Nat := instLawfulBEq
  exact ⟨(array e (.literal n) p k low high).2,
    by simp [holds,create,BundleExit.schedule,BundleExtent.splitAt,BundleExtent.leaves,
      BundleExtent.restAt,BundleExit.finish],rfl⟩

-- spec: core.check.alias
theorem held (e : Env) (low : e i = .literal 0) (high : e j = .literal n)
    (root idx : Nat) (valuation : SepFootprint.Valuation) :
    (resolve e (.range ⟨root,[]⟩ (some (.literal n)) i j)).held = .path root [] ∧
    ¬CanUse valuation [⟨⟨root,[]⟩,.write⟩] ⟨⟨root,[.elem idx]⟩,.write⟩ := by
  refine ⟨(array e (.literal n) ⟨root,[]⟩ 0 low high).1,?_⟩
  intro ok
  have h := ok _ List.mem_cons_self
    ⟨rfl,[.index (valuation idx)],.elem .whole,.whole⟩
  cases h.1

-- spec: core.check.alias
theorem direct_only (p : SepPath.Place) (k : Nat) :
    let env : Env := fun t => if t = 0 then .literal 0 else .other k
    (resolve env (.range p (some (.literal 3)) 0 1)).suffix = [] ∧
    (resolve env (.range p none 0 1)).suffix = [] ∧
    (resolve (fun i => if i = 0 then .literal 0 else .parameter k)
      (.range p (some (.parameter k)) 0 1)).held = .path p.root
        (freeze (fun i => if i = 0 then .literal 0 else .parameter k) p.path) := by
  exact ⟨rfl,rfl,(array (fun i => if i = 0 then .literal 0 else .parameter k) (.parameter k) p 0 (i := 0) (j := 1) rfl rfl).1⟩

end Reference.Validity.BundleArray
