import Reference.Validity.TupleBuild

/-! One resolved tuple boundary. A node can be supplied as a
single place or opened into parts. The ordinary type judgment supplies
the type trees and the declaration behind each nested tuple. Place
identities stand for resolved paths with their origin and extent. -/
namespace Reference.Validity.LoanShape
open SignatureRows TupleReads
open PermissionPlan (Mode)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
abbrev Ty := VersionRead.Tree TupleReads.Use

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
inductive Data where
  | runtime | permission

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def data : Data → Kind
  | .runtime => .runtime
  | .permission => .permission

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def field (k : Kind) (t : Ty) : Field := ⟨.take,k,t⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
inductive Rows where
  | nil
  | place (k : Data) (ty : Ty) (rest : Rows)
  | proof (ty : Ty) (rest : Rows)
  | nested (ty : Ty) (child rest : Rows)
  | logical (ty : Ty) (rest : Rows)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
def fields : Rows → List Field
  | .nil => []
  | .place k t xs => field (data k) t :: fields xs
  | .proof t xs => field .proof t :: fields xs
  | .nested t _ xs => field .runtime t :: fields xs
  | .logical t xs => field .logical t :: fields xs

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def proofs : Rows → List Ty
  | .nil => []
  | .place _ _ xs | .nested _ _ xs | .logical _ xs => proofs xs
  | .proof t xs => t :: proofs xs

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def places : Rows → Nat
  | .nil => 0
  | .place _ _ xs | .nested _ _ xs => places xs + 1
  | .proof _ xs | .logical _ xs => places xs

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def ghost : Rows → Bool
  | .nil => false
  | .logical .. => true
  | .place _ _ xs | .nested _ _ xs | .proof _ xs => ghost xs

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem partition (xs : Rows) (h : ghost xs = false) :
    (fields xs).length = places xs + (proofs xs).length := by
  induction xs <;> simp_all [fields,places,proofs,ghost] <;> omega

-- The outer list of terms belongs only to this level. A single
-- place has no place for a list, including a place of tuple type.
-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
inductive Parts (A : Type) where
  | nil
  | one (id : Nat) (rest : Parts A)
  | node (inner : Parts A) (terms : List A) (rest : Parts A)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
structure Group (A : Type) where
  parts : Parts A
  terms : List A

variable {A : Type}

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def empty : Group A := ⟨.nil,[]⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def one (i : Nat) (g : Group A) : Group A := ⟨.one i g.parts,g.terms⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def attach (a : A) (g : Group A) : Group A := ⟨g.parts,a :: g.terms⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def nest (c g : Group A) : Group A := ⟨.node c.parts c.terms g.parts,g.terms⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def count : Parts A → Nat
  | .nil => 0
  | .one _ xs | .node _ _ xs => count xs + 1

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def liftParts : Parts Nat → Parts (Option Nat)
  | .nil => .nil
  | .one i xs => .one i (liftParts xs)
  | .node c ts xs => .node (liftParts c) (ts.map some) (liftParts xs)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def written (g : Group Nat) : Group (Option Nat) := ⟨liftParts g.parts,g.terms.map some⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem lists (g c : Group Nat) (i a : Nat) :
    written (one i g) = one i (written g) ∧
    written (attach a g) = attach (some a) (written g) ∧
    written (nest c g) = nest (written c) (written g) := ⟨rfl,rfl,rfl⟩

-- spec: values.place.tuple.proofs
inductive Source where
  | nil
  | place (mode : Mode) (id : Nat) (rest : Source)
  | term (argument : Option Nat) (rest : Source)
  | nested (inner rest : Source)

end Reference.Validity.LoanShape
