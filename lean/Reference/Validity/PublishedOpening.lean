import Reference.Validity.ProofRecheck

/-! Resolved signature fragments after checking each application.
An opening node holds the instantiated equation. Its argument proof
records survive even if substitution drops an unused parameter.
A plain fragment is already closed under written openings. Forms,
binders, types and fields have rigid identities in Expr. -/
namespace Reference.Validity.PublishedOpening
open EquationPattern OpeningRecord ProofInputs ProofRecheck

-- spec: logic.unfold.signature logic.unfold.dependencies
inductive Fragment where
  | plain (e : Expr)
  | app (f x : Fragment)
  | opened (o : Receipt) (arguments : List Receipt)

-- spec: logic.unfold.signature logic.unfold.dependencies
inductive Expands : Fragment → Expr → List Receipt → Prop where
  | plain : Expands (.plain e) e []
  | app : Expands f g a → Expands x y b → Expands (.app f x) (.app g y) (a ++ b)
  | opened : Expands (.opened o args) o.equation.right (args ++ [o])

-- spec: logic.unfold.signature logic.unfold.dependencies
def expand : Fragment → Expr × List Receipt
  | .plain e => (e,[])
  | .app f x =>
    let (g,a) := expand f
    let (y,b) := expand x
    (.app g y,a ++ b)
  | .opened o args => (o.equation.right,args ++ [o])

-- spec: logic.unfold.signature logic.unfold.dependencies
theorem expanded (s : Fragment) (e : Expr) (os : List Receipt) :
    expand s = (e,os) ↔ Expands s e os := by
  constructor
  · have existsExpansion : Expands s (expand s).1 (expand s).2 := by
      induction s with
      | plain => exact .plain
      | opened => exact .opened
      | app _ _ f x => exact .app f x
    intro eq
    rw [eq] at existsExpansion
    exact existsExpansion
  · intro h
    induction h with
    | plain | opened => rfl
    | app _ _ f x => simp [expand,f,x]

-- spec: logic.unfold.signature logic.unfold.dependencies mod.signature
structure Interface where
  signature : Expr
  fingerprint : Expr

-- spec: logic.unfold.signature logic.unfold.dependencies mod.signature
def publish (s : Fragment) : Interface × List Use :=
  let (e,os) := expand s
  (⟨e,e⟩,os.map Use.opened)

-- spec: logic.unfold.signature logic.unfold.dependencies mod.signature
def Valid (s : Fragment) (out : Interface × List Use) :=
  ∃ os, Expands s out.1.signature os ∧ out.1.fingerprint = out.1.signature ∧
    out.2 = os.map Use.opened

-- spec: logic.unfold.signature logic.unfold.dependencies mod.signature
theorem published (s : Fragment) (out : Interface × List Use) :
    publish s = out ↔ Valid s out := by
  constructor
  · rintro rfl
    exact ⟨(expand s).2,(expanded ..).mp rfl,rfl,rfl⟩
  · rcases out with ⟨⟨e,k⟩,us⟩
    rintro ⟨os,valid,eq,record⟩
    change k = e at eq
    change us = _ at record
    subst k us
    rw [publish,(expanded ..).mpr valid]

-- spec: logic.unfold.signature logic.unfold.dependencies mod.signature
def stage : Stage Fragment (Interface × List Use) Empty :=
  ⟨Valid,fun _ _ => False,fun s => .ok (publish s),
    fun s out => by simp only [Except.ok.injEq,published],fun _ e => nomatch e⟩

-- spec: logic.unfold.signature logic.unfold.dependencies mod.signature
theorem fingerprint (s t : Fragment) :
    (publish s).1.fingerprint = (publish t).1.fingerprint ↔
      (expand s).1 = (expand t).1 := Iff.rfl

-- spec: logic.unfold.signature logic.unfold.dependencies mod.signature
theorem all_users (book : Book) (id : Nat) (s : Fragment) (other : List Use)
    (row : (.signature id,other ++ (publish s).2) ∈ book)
    (e : Expr) (os : List Receipt) (valid : Expands s e os)
    (o : Receipt) (member : o ∈ os) (user : Item)
    (uses : Depends book user (.signature id)) :
    affected book user (.logical o.id) = true := by
  apply (exact_change ..).mpr
  apply ProofInputs.trans uses
  refine .via ⟨_,row,.opened o,?_,.openBody⟩ .same
  rw [publish,(expanded ..).mpr valid]
  exact List.mem_append_right _ (List.mem_map_of_mem member)

-- spec: logic.unfold.dependencies mod.check
theorem propagate (book : Book) (proof : Item) (uses : List Use)
    (row : (proof,uses) ∈ book) (u : Use) (mem : u ∈ uses)
    (id v : Nat) (opened : version u = some (id,v)) (client : Item)
    (later : Depends book client proof) :
    affected book client (.logical id) = true :=
  (exact_change ..).mpr (ProofInputs.trans later
    (.via ⟨_,row,u,mem,(exact_body ..).mpr ⟨v,opened⟩⟩ .same))

end Reference.Validity.PublishedOpening
