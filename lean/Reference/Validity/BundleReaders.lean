import Reference.Validity.BundleGroups

/-! Two independently named views of one field have different lexical owners. Releasing the innermost reader restores its previous environment, which may still prohibit writing exactly that field. -/
namespace Reference.Validity.BundleReaders
open RestAccess RestChecks RestTypes BundleCall BundleExtent
open YieldExamples (a b atName)

-- spec: values.alias.extent
def reader (key : Nat) (prior : List SepPair.Use) (x : Nat) : Group Nat :=
  ⟨key,⟨any Nat,free [sharedPart (addr 0) x],safe _ _,[(.shared,a)],prior⟩,
    .empty,trivial,fun _ => [],[],[],fun _ => ⟨id,id,id⟩⟩

-- spec: values.alias.extent
def first (x : Nat) := reader 1 [] x

-- spec: values.alias.extent
def second (x : Nat) := reader 2 (live (first x).parent) x

-- spec: values.alias.extent
theorem blocked (k x : Nat) (env : List SepPair.Use) :
    ¬CanUse id (live (reader k env x).parent) ⟨a,.write⟩ :=
  RestAccess.blocked (mode := .shared) (p := a) List.mem_cons_self
    ⟨rfl,[.field 0],.field .whole,.field .whole⟩ (.inr (by decide))

-- spec: values.alias.extent
theorem read (x : Nat) :
    CanUse id (live (first x).parent) ⟨a,.read⟩ ∧
    CanUse id (live (first x).parent) ⟨b,.write⟩ := by
  constructor
  · intro y m _
    obtain rfl : y = ⟨a,.read⟩ := List.mem_singleton.mp m
    exact ⟨rfl,rfl⟩
  · intro y m
    obtain rfl : y = ⟨a,.read⟩ := List.mem_singleton.mp m
    rintro ⟨_,_,l,r⟩
    cases l; cases r

-- spec: values.alias.extent
theorem two (x : Nat) :
    (stage (second x) (.block 2)).check [.usePart 0,.endOf (.block 2)] =
      .ok (.ended [(addr 0,x)] (live (first x).parent) []) ∧
    (stage (first x) (.block 1)).check [.usePart 0,.endOf (.block 2),.other] =
      .ok (.live (first x)) ∧ ¬CanUse id (live (first x).parent) ⟨a,.write⟩ :=
  ⟨rfl,rfl,blocked 1 x []⟩

-- spec: values.alias.extent
theorem after (x : Nat) :
    (stage (first x) (.block 1)).check [.endOf (.block 2),.endOf (.block 1)] =
      .ok (.ended [(addr 0,x)] [] []) ∧ CanUse id [] ⟨a,.write⟩ :=
  ⟨rfl,by intro _ h; cases h⟩

-- spec: values.alias.extent
def child (x : Nat) : Group Nat :=
  {first x with children := .parent .empty (any Nat) (free [sharedPart (addr 0) x]) (fun _ => []), certified := ⟨trivial,safe _ _⟩}

-- spec: values.alias.extent
theorem extended (x : Nat) :
    (stage (child x) (.block 1)).check [.endOf (.statement 1),.other] = .ok (.live (child x)) ∧
    (stage (child x) (.block 1)).check [.endOf (.statement 1),.other,.endOf (.block 1)] =
      .ok (.ended [(addr 0,x)] [] []) := ⟨rfl,rfl⟩

-- spec: values.alias.extent
theorem dependent (x : Nat) :
    (stage (child x) (.block 1)).check [.endOf (.statement 1)] = .ok (.live (child x)) ∧
    ¬CanUse id (live (child x).parent) ⟨a,.write⟩ := ⟨rfl,blocked 1 x []⟩

-- spec: values.alias.extent
theorem wrong_field :
    (stage (first 7) (.block 1)).check [.endOf (.block 1)] ≠
      .ok (.ended [(addr 0,42)] [] []) := by
  intro h
  have y : (stage (first 7) (.block 1)).check [.endOf (.block 1)] =
    .ok (.ended [(addr 0,7)] [] []) := rfl
  cases y.symm.trans h

end Reference.Validity.BundleReaders
