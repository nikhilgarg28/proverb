import Reference.Validity.DecisionFunction
import Reference.Validity.DecisionRecursion

/-! The owner is provisionally in scope while resolving its body.
Call sites already have distinct keys and argument projections. Methods
for other owners come from ordinary signature lookup. The resolver
receives the declaration premises, never a future caller's evidence. -/
namespace Reference.Validity.GeneratedBody
open DecisionHeader DecisionCall DecisionForm DecisionScan StructuralCalls
attribute [local instance high] instLawfulBEq

-- spec: logic.decide.fn
def publish (f : Owner) := project f (.generated f.name) []

-- spec: logic.decide.fn
def premises (f : Owner) : Facts := ⟨f.bounds.contains, f.needs.contains⟩

-- spec: logic.decide.fn
theorem own (f : Owner) (k : Nat) :
    ((premises f).need k = true ↔ k ∈ f.needs) ∧
    ((premises f).bound k = true ↔ k ∈ f.bounds) := by
  simp [premises]

-- spec: logic.decide.fn
theorem exported (f : Owner) (e : Facts) (code : Code) :
    select e (some (publish f)) = .ok code ↔
      Has e.bound f.bounds ∧ Has e.need f.needs ∧ code = .generated f.name := by
  rw [publish,generated_call]
  exact and_assoc

-- spec: logic.decide.fn
def SelfAt (f : Owner) (q : Request) : Prop :=
  ∃ s, q.atom = .application (some s) ∧ s.owner = f.name

-- spec: logic.decide.fn
def recursive (f : Owner) (q : Request) : Bool :=
  match q.atom with
  | .application (some s) => s.owner == f.name
  | _ => false

-- spec: logic.decide.fn
theorem identified (f : Owner) (q : Request) : recursive f q = true ↔ SelfAt f q := by
  cases h : q.atom with
  | application s => cases s <;> simp [SelfAt,recursive,h]
  | _ => simp [SelfAt,recursive,h]

-- spec: logic.decide.fn logic.decide.forms
structure Source (n : Nat) where
  owner : Owner
  arity : owner.parameters.length = n
  parameters : Fin n → Smaller.Parameter
  arguments : Nat → Fin n → Smaller.Argument n
  resolve : Facts → Resolve
  body : Form
  binding : ∀ q ∈ requests [] body, SelfAt owner q →
    q.atom = .application (some (publish owner))

variable {n : Nat} (s : Source n)

-- spec: logic.decide.fn
def context : Resolve := s.resolve (premises s.owner)

-- spec: logic.decide.fn logic.decide.forms
def visit (q : Request) : Call n := ⟨q.site,s.arguments q.site⟩

-- spec: logic.decide.fn logic.decide.itself
def calls : List (Call n) :=
  ((requests [] s.body).filter (recursive s.owner)).map (visit s)

-- spec: logic.decide.fn logic.decide.itself
theorem occurs (c : Call n) :
    c ∈ calls s ↔ ∃ q ∈ requests [] s.body, SelfAt s.owner q ∧
      c.site = q.site ∧ c.argument = s.arguments q.site := by
  rw [calls,List.mem_map]
  simp only [List.mem_filter,identified]
  constructor
  · rintro ⟨q,⟨mem,self⟩,rfl⟩
    exact ⟨q,mem,self,rfl,rfl⟩
  · rintro ⟨q,mem,self,site,args⟩
    exact ⟨q,⟨mem,self⟩,by cases c; simp_all [visit]⟩

-- spec: logic.decide.fn logic.decide.forms
theorem self_method (out : Program) (ok : compile (context s) [] s.body = .ok out)
    (q : Request) (site : q ∈ requests [] s.body) (self : SelfAt s.owner q) :
    CanCall s.owner ((context s) q.site q.scope).context.facts ∧
      DecisionAtom.Selection.predicate (.generated s.owner.name) ∈ out.decisions := by
  have plan := ((compiled ..).mp ok).2
  obtain ⟨_,_,app⟩ := (complete ..).mp ⟨_,plan⟩ q site
  rw [s.binding q site self] at app
  obtain ⟨sig,eq,avail,_⟩ := app
  cases eq
  refine ⟨⟨avail.1,avail.2.1⟩,?_⟩
  suffices h : some (DecisionAtom.Selection.predicate (.generated s.owner.name)) ∈
      out.decisions.map some by simpa using h
  rw [← DecisionInput.choices _ _ _ plan]
  refine List.mem_map.mpr ⟨q,site,?_⟩
  rw [s.binding q site self]
  exact (DecisionAtom.selected ..).mpr ⟨_,rfl,avail,rfl⟩

end Reference.Validity.GeneratedBody
