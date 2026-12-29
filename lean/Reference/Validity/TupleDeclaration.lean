import Reference.Validity.TupleScope

/-! Reattach occurrence marks supplied by the enclosing expression
grammar. The position of final! is a fact about a particular free
occurrence, independent of which declaration its name denotes. -/
namespace Reference.Validity.TupleDeclaration
open TupleReads SignatureRows SignatureRefs
open VersionRead (Tree refs)

-- spec: types.tuple.dependent fn.contract.final
abbrev Marks := Nat → List Bool → Bool

-- spec: types.tuple.dependent fn.contract.final
def annotate (marks : List Bool → Bool) (path : List Bool) : Tree Root → Tree Use
  | .ref r => .ref ⟨r,marks path⟩
  | .rigid n => .rigid n
  | .app f x => .app (annotate marks (false :: path) f) (annotate marks (true :: path) x)

-- spec: types.tuple.dependent fn.contract.final
def fields (marks : Marks) (i : Nat) : List Slot → List Field
  | [] => []
  | x :: xs => ⟨x.mode,x.kind,annotate (marks i) [] x.type⟩ :: fields marks (i+1) xs

-- spec: types.tuple.dependent fn.contract.final
theorem forget (m : List Bool → Bool) (p : List Bool) (t : Tree Root) :
    VersionRead.subst Use.root (annotate m p t) = t := by
  induction t generalizing p <;> simp_all [annotate,VersionRead.subst]

-- spec: types.tuple.dependent fn.contract.final
theorem resolved (m : Marks) (i : Nat) (xs : List Slot) :
    (fields m i xs).map base = xs := by
  induction xs generalizing i <;> simp_all [fields,base,forget]

-- spec: types.tuple.dependent
theorem ordinary (i : Nat) (xs : List Slot) :
    fields (fun _ _ => false) i xs = xs.map plain := by
  have same (t : Tree Root) (p : List Bool) : annotate (fun _ => false) p t =
      VersionRead.subst (fun r => Use.mk r false) t := by
    induction t generalizing p <;> simp_all [annotate,VersionRead.subst]
  induction xs generalizing i <;> simp_all [fields,plain]

-- spec: types.tuple.dependent fn.contract.final
def decorate (m : Marks) : Stage TupleBoundary.Boundary (List Field) Unit where
  valid b xs := fields m 0 b.fields = xs
  rejects _ _ := False
  check b := .ok (fields m 0 b.fields)
  accepts _ _ := by rw [Except.ok.injEq]
  errors _ _ := by simp

-- spec: types.tuple.dependent fn.contract.final
def environment (classes : Nat → Source) : TupleBoundary.Site → Env
  | .type => ⟨.ordinary,classes⟩
  | .resultList => ⟨.result,classes⟩

variable (classes : Nat → Source) (m : Marks) (outer : Nat → Option Nat)

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
def pipeline (site : TupleBoundary.Site) :=
  ((TupleBoundary.pipeline site (start outer) 0).thenDo (decorate m)).thenDo
    (TupleScope.stage (environment classes site) [])

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
theorem source (site : TupleBoundary.Site) (g : TupleSyntax.Group) (xs : List Field) :
    (pipeline classes m outer site).check g = .ok xs ↔
      (∃ b, (TupleBoundary.pipeline site (start outer) 0).valid g b ∧ fields m 0 b.fields = xs) ∧
      TupleScope.Valid (environment classes site) [] xs := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨_,a,b,rfl⟩; exact ⟨a,b⟩
  · rintro ⟨a,b⟩; exact ⟨_,a,b,rfl⟩

-- spec: types.tuple.dependent types.struct.dependent
theorem underlying (ok : (pipeline classes m outer site).check g = .ok xs) :
    ∃ rows, TupleSyntax.Valid g (.components rows) ∧
      Binds (start outer) 0 rows (xs.map base) := by
  obtain ⟨⟨b,⟨_,parse,rows,rfl,_,bound,_⟩,rfl⟩,_⟩ := (source ..).mp ok
  rw [resolved]; exact ⟨_,parse,bound⟩

-- spec: types.tuple.dependent types.tuple
theorem packed (ok : (pipeline classes m outer .type).check g = .ok xs) :
    (TupleFields.pipeline (start outer) 0).check g = .ok (TupleFields.pack (xs.map base)) := by
  obtain ⟨⟨b,h,rfl⟩,_⟩ := (source ..).mp ok
  rw [resolved]; exact (TupleFields.source ..).mpr ⟨b,h,(TupleFields.packed ..).mp rfl⟩

end Reference.Validity.TupleDeclaration
