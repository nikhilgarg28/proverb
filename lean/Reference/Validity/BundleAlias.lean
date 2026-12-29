import Reference.Validity.BundleIndex
import Reference.Validity.BundleExit
import Reference.Validity.YieldBase

/-! The terminal range has a special representation only for a covering view of an array. The typed input supplies the shape immediately before this last projection. All preceding projections are ordinary frozen path segments. -/
namespace Reference.Validity.BundleAlias
open BundleIndex BundleExtent BundleExit YieldBase

-- spec: core.check.alias
inductive Length where
  | literal (n : Nat)
  | parameter (id : Nat)

-- spec: core.check.alias
def upper : Length → Term
  | .literal n => .literal n
  | .parameter n => .parameter n

-- spec: core.check.alias
inductive Source where
  | root (id : Nat)
  | field (p : SepPath.Place) (i : Nat)
  | elem (p : SepPath.Place) (i : Nat)
  | range (p : SepPath.Place) (array : Option Length) (i j : Nat)
  | call (key : Nat)

-- spec: core.check.alias
inductive Backing where
  | path (root : Nat) (saved : List Fixed)
  | call (key : Nat)

-- spec: core.check.alias
structure Target where
  held : Backing
  suffix : List Fixed

-- spec: core.check.alias
def Covers (e : Env) (len : Option Length) (i j : Nat) :=
  ∃ n, len = some n ∧ e i = .literal 0 ∧ e j = upper n

-- spec: core.check.alias
def covers (e : Env) (len : Option Length) (i j : Nat) :=
  len.any (fun n => decide (e i = .literal 0 ∧ e j = upper n))

-- spec: core.check.alias
theorem covering (e : Env) (len : Option Length) (i j : Nat) :
    covers e len i j = true ↔ Covers e len i j := by
  cases len <;> simp [Covers,covers]

variable (e : Env)

-- spec: core.check.alias
def direct (p : SepPath.Place) (last : SepPath.Step) : Target :=
  ⟨.path p.root (freeze e (p.path ++ [last])),[]⟩

-- spec: core.check.alias
def view (p : SepPath.Place) (i j : Nat) : Target :=
  ⟨.path p.root (freeze e p.path),[.range (save e i) (save e j)]⟩

-- spec: core.check.alias
inductive Resolves : Source → Target → Prop where
  | root : Resolves (.root i) ⟨.path i [],[]⟩
  | field : Resolves (.field p i) (direct e p (.field i))
  | elem : Resolves (.elem p i) (direct e p (.elem i))
  | slice : ¬Covers e n i j → Resolves (.range p n i j) (direct e p (.range i j))
  | array : Covers e n i j → Resolves (.range p n i j) (view e p i j)
  | call : Resolves (.call k) ⟨.call k,[]⟩

-- spec: core.check.alias
def resolve : Source → Target
  | .root i => ⟨.path i [],[]⟩
  | .field p i => direct e p (.field i)
  | .elem p i => direct e p (.elem i)
  | .range p n i j => if covers e n i j then view e p i j else direct e p (.range i j)
  | .call k => ⟨.call k,[]⟩

-- spec: core.check.alias
theorem resolved (s : Source) (t : Target) : resolve e s = t ↔ Resolves e s t := by
  constructor
  · rintro rfl; cases s <;> rw [resolve] <;> try constructor
    split
    · exact .array ((covering ..).mp (by assumption))
    · exact .slice (fun h => by have := (covering ..).mpr h; contradiction)
  · intro h
    cases h <;> rw [resolve]
    · rw [ite_eq_right (fun h => by have := (covering ..).mp h; contradiction)]
    · rw [ite_eq_left ((covering ..).mpr (by assumption))]

-- spec: core.check.alias
def stage : Stage Source Target Unit where
  valid := Resolves e
  check s := .ok (resolve e s)
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,resolved]
  errors _ _ := by simp

-- spec: core.check.alias
def sliceUse (name : Nat) (t : Target) : Backing := .path name t.suffix

-- spec: core.check.alias
theorem array (n : Length) (p : SepPath.Place) (name : Nat)
    (low : e i = .literal 0) (high : e j = upper n) :
    let t := resolve e (.range p (some n) i j)
    t.held = .path p.root (freeze e p.path) ∧
    sliceUse name t = .path name [.range ⟨i,.literal 0⟩ ⟨j,upper n⟩] := by
  have h := (resolved e _ _).mpr (Resolves.array (p := p) ⟨n,rfl,low,high⟩)
  simp [h,view,sliceUse,save,low,high]

-- spec: core.check.alias
theorem unchanged (p : SepPath.Place) (n : Option Length) (i j : Nat) :
    ∃ path, (resolve e (.range p n i j)).held = .path p.root path ∧
      path ++ (resolve e (.range p n i j)).suffix = freeze e (p.path ++ [.range i j]) := by
  rw [resolve]; split <;> simp [direct,view,freeze,capture]

-- spec: core.check.alias elab.accessor-extent
theorem indexed (p : SepPath.Place) (i : Nat) (v : Term → Nat) :
    let t := resolve e (.elem p i)
    t.held = .path p.root (freeze e p.path ++ [.elem ⟨i,e i⟩]) ∧
    useAt v (.elem (save e i)) = .elem (v (e i)) := by
  simp [resolve,direct,freeze,capture,save,useAt]

end Reference.Validity.BundleAlias
