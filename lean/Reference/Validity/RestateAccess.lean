import Reference.Validity.ContractRename

/-! Authorized applications on the trait side of the comparison.
The abstract resolver gives the selected implementation and the
implementations satisfying its supertraits. Both that identity and
the full receiver must agree. The chapter 22 access check still
applies. The outer receiver constructor alone cannot grant the
restatement right of RFC 0148. -/
namespace Reference.Validity.RestateAccess
open EquationPattern SignatureCall

-- spec: gen.trait.contract.restate
structure Provider where
  implementation : Nat
  selfType : Expr
  site : Site

-- spec: gen.trait.contract.restate
structure Catalog where
  own : Nat
  supers : List Nat
  selfType : Expr
  member : Nat → Option Provider

-- spec: gen.trait.contract.restate
def eligible (c : Catalog) (i : Nat) (p : Provider) : Bool :=
  letI : LawfulBEq Nat := instLawfulBEq
  decide (p.site.id = i ∧ p.selfType = c.selfType ∧
    (p.implementation = c.own ∨ p.implementation ∈ c.supers)) &&
  match p.site.supply with
  | some s => match s.origin.owner with
    | .member _ => true
    | _ => false
  | none => false

-- spec: gen.trait.contract.restate
def Eligible (c : Catalog) (i : Nat) (p : Provider) :=
  p.site.id = i ∧ p.selfType = c.selfType ∧
    (p.implementation = c.own ∨ p.implementation ∈ c.supers) ∧
    ∃ s r, p.site.supply = some s ∧ s.origin.owner = .member r

-- spec: gen.trait.contract.restate
theorem allowed (c : Catalog) (i : Nat) (p : Provider) :
    eligible c i p = true ↔ Eligible c i p := by
  letI : LawfulBEq Nat := instLawfulBEq
  unfold eligible Eligible
  cases h : p.site.supply with
  | none => simp
  | some s => cases v : s.origin.owner <;> simp [v]

-- spec: gen.trait.contract.restate
def headId : Expr → Option Nat
  | .leaf (.name k) => some k
  | .app f _ => headId f
  | _ => none

-- spec: gen.trait.contract.restate
def lookup (c : Catalog) (original : Expr) : Option Provider :=
  (headId original).bind fun i => (c.member i).filter (eligible c i)

-- spec: gen.trait.contract.restate
def Found (c : Catalog) (original : Expr) (p : Provider) :=
  ∃ i, headId original = some i ∧ c.member i = some p ∧ Eligible c i p

-- spec: gen.trait.contract.restate
theorem found (c : Catalog) (e : Expr) (p : Provider) :
    lookup c e = some p ↔ Found c e p := by
  simp [lookup,Found,Option.bind_eq_some_iff,Option.filter_eq_some_iff,allowed]

-- spec: gen.trait.contract.restate logic.unfold.signature
def expand (c : Catalog) (f : Frame) (original actual : Expr) : Option Expr :=
  (lookup c original).bind fun p =>
    (openAt f p.site actual).map (fun r => r.equation.right)

-- spec: gen.trait.contract.restate logic.unfold.signature
def Opens (c : Catalog) (f : Frame) (original actual out : Expr) :=
  ∃ p r, Found c original p ∧ SignatureCall.Valid f p.site actual r ∧
    r.equation.right = out

-- spec: gen.trait.contract.restate logic.unfold.signature
theorem expanded (c : Catalog) (f : Frame) (original actual out : Expr) :
    expand c f original actual = some out ↔ Opens c f original actual out := by
  simp only [expand,Option.bind_eq_some_iff,Option.map_eq_some_iff,found,opened,Opens]
  constructor
  · rintro ⟨p,ok,r,v,eq⟩; exact ⟨p,r,ok,v,eq⟩
  · rintro ⟨p,r,ok,v,eq⟩; exact ⟨p,ok,r,v,eq⟩

-- spec: gen.trait.contract.restate
theorem unrelated (c : Catalog) (e : Expr) (p : Provider)
    (wrong : p.selfType ≠ c.selfType ∨
      (p.implementation ≠ c.own ∧ p.implementation ∉ c.supers)) :
    lookup c e ≠ some p := by
  intro h
  obtain ⟨_,_,_,_,same,which,_⟩ := (found ..).mp h
  exact wrong.elim (· same) fun no => which.elim no.1 no.2

end Reference.Validity.RestateAccess
