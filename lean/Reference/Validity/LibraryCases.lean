import Reference.Validity.LibraryProgram
import Reference.Validity.TupleCode
import Reference.Validity.OrderCases

/-! Boundary uses of the checked comparison declarations. -/
namespace Reference.Validity.LibraryCases
open TupleCatalog LibraryBuild LibraryUse LibraryCode

-- spec: gen.std.tuple-impl
def compare (n : Nat) (op : Runtime) : Query :=
  ⟨.tuple n op,fun i => some (.inl op,10+i.val)⟩

-- spec: gen.std.tuple-impl
def wrong : Query := ⟨.tuple 1 .eq,fun _ => some (.inl .partialEq,10)⟩

-- spec: gen.std.tuple-impl
def missing : Query := ⟨.tuple 1 .partialEq,fun _ => none⟩

-- spec: gen.std.tuple-impl
theorem conditions :
    ready (compare 0 .ord) = true ∧ ready (compare 12 .partialEq) = true ∧
    ready wrong = false ∧ ready missing = false := ⟨rfl,rfl,rfl,rfl⟩

-- spec: gen.std.tuple-impl
theorem denied {C : Type} (lib : Library C) :
    select lib missing = .error () ∧ select lib wrong = .error () := ⟨rfl,rfl⟩

-- spec: gen.std.tuple-impl
theorem past_twelve {C E B : Type} (ordinary : Stage (Key × B) C E) (src : Source B)
    (lib : Library C) (ok : (LibraryBuild.stage ordinary).check src = .ok lib)
    (n : Nat) (wide : 12 < n) (op : Runtime) :
    select lib (compare n op) = .error () := by
  cases h : select lib (compare n op) with
  | error => rfl
  | ok decl =>
    have no := (admissible ordinary src lib ok _).mp ⟨decl,h⟩
    exact False.elim (Nat.not_le_of_lt wide no.1)

-- spec: gen.std.tuple-impl
theorem one :
    let a := fun _ : Fin 1 => (1 : OrderCases.Word)
    let b := fun _ : Fin 1 => (2 : OrderCases.Word)
    let v := fun _ : Fin 1 => EqualityCases.u32
    (StructuralLibrary.product v).eq a a = true ∧
      (TupleComparison.method (v := v) (fun _ => OrderCases.word)).cmp a b = some .lt :=
  ⟨rfl,rfl⟩

-- spec: gen.std.tuple-impl gen.compile
def body : Template Unit Nat (Option Ordering) (Option Ordering) :=
  ⟨⟨11,4,8,[5]⟩,fun n _ => TupleCode.ordering (List.finRange n)⟩

-- spec: gen.std.tuple-impl gen.compile
def entry : Library (Template Unit Nat (Option Ordering) (Option Ordering)) :=
  [(.tuple 2 .partialOrd,body)]

-- spec: gen.std.tuple-impl gen.compile
def execute (mode : Mode) (first : Option Ordering) : Except Unit (Option Ordering × List Nat) :=
  match LibraryLink.link mode (compare 2 .partialOrd) entry with
  | .ok ⟨_,_,some f⟩ =>
    invokeAt (fun target _ trace => .ok (if target = 10 then first else some .gt,trace ++ [target]))
      f () []
  | _ => .error ()

-- spec: gen.std.tuple-impl gen.std.ordering gen.compile
theorem early :
    execute .dictionary none = .ok (none,[10]) ∧
    execute .specialized (some .lt) = .ok (some .lt,[10]) ∧
    execute .dictionary (some .eq) = .ok (some .gt,[10,11]) ∧
    execute .specialized (some .eq) = .ok (some .gt,[10,11]) :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: gen.std.tuple-impl gen.compile
theorem erased (mode : Mode) :
    let k := Key.model 0 .equiv
    let q : Query := ⟨k,fun _ => none⟩
    LibraryLink.link mode q [(k,body)] = .ok ⟨[(k,body)],⟨(k,body),q⟩,none⟩ := rfl

end Reference.Validity.LibraryCases
