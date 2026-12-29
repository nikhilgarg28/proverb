import Reference.Validity.IndexNormal

/-! Tagged<a> for Owned<a>. Dictionary 17 has been specialized at
the binder of the owner. The bound asks for an independently resolved
binder. 4 denotes AllocId, 0 denotes Nat. These numbers name types and
terms, never runtime addresses. -/
namespace Reference.Validity.IndexCases
open IndexRequest WitnessRoute

-- spec: gen.trait.logical
def direct : Table := fun _ _ => none

-- spec: gen.trait.logical
def first : Route := ⟨.argument 0,[]⟩

-- spec: gen.trait.logical
def owner (a : Nat) : Term Nat := (4,.variableRef a)

-- spec: gen.trait.logical
def slot (b : Nat) : Slot Nat Nat := ⟨.logical 4 true,4,.variableRef b⟩

-- spec: gen.trait.logical
def syntaxKey (x : Term Nat) : Nat × Nat × Nat := (x.1, match x.2 with
  | .variableRef a => (0,a)
  | .named d => (1,d)
  | .literal v => (2,v))

-- spec: gen.trait.logical
def owned (a : Nat) := IndexRoute.stage direct [17] (fun _ => [owner a])

-- spec: gen.trait.logical
def ask (a : Nat) :=
  IndexRequest.application (owned a) (IndexNormal.stage syntaxKey) first Nat

-- spec: gen.trait.logical gen.impl.coherence
theorem tagged (a b : Nat) :
    (ask a).check [slot b] = .ok ⟨⟨17,[owner a]⟩,[owner b]⟩ ↔ a = b := by
  rw [ask,IndexRequest.accepted]
  have ok : Each Admitted [slot b] [owner b] := .cons ⟨⟨true,rfl⟩,rfl,.variableRef⟩ .nil
  have chosen : (owned a).valid first ⟨17,[owner a]⟩ := ((owned a).accepts ..).mp rfl
  rw [IndexNormal.normalized]
  rw [and_iff_right ok,and_iff_right chosen]
  simp only [true_and,List.map_cons,List.map_nil,List.cons.injEq,and_true,
    syntaxKey,owner,Prod.mk.injEq]

-- spec: gen.trait.logical gen.impl.coherence
theorem crossing (a b : Nat) (ne : a ≠ b) :
    (ask a).check [slot b] = .error (.inr (.inr ())) := by
  rw [ask,IndexRequest.failed]
  refine ⟨[owner b],⟨17,[owner a]⟩,.cons ⟨⟨true,rfl⟩,rfl,.variableRef⟩ .nil,
    ((owned a).accepts ..).mp rfl,?_⟩
  rw [IndexNormal.normalized]
  simp [owner,syntaxKey,ne]

-- spec: gen.trait.logical types.param.index
theorem places :
    arguments [slot 2,⟨.logical 0 false,0,.literal 3⟩,⟨.logical 0 false,0,.named 3⟩] =
      .ok [owner 2,(0,.literal 3),(0,.named 3)] ∧
    (ask 2).check [{slot 2 with actual := 0}] = .error (.inl ()) ∧
    (ask 2).check [{slot 2 with domain := .runtime 4}] = .error (.inl ()) ∧
    (ask 2).check [{slot 2 with arg := .expression 2}] = .error (.inl ()) ∧
    (ask 2).check [{slot 2 with arg := .named 2}] = .error (.inr (.inr ())) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: gen.trait.logical gen.impl.coherence
theorem evidence :
    let chosen := IndexRoute.stage direct [17] (fun _ => [8,2])
    let exactKey := IndexNormal.stage (id : Nat → Nat)
    let normalized := IndexNormal.stage (fun n : Nat => if n = 9 then 8 else n)
    (IndexUse.stage chosen exactKey [9,2]).check first = .error (.inr ()) ∧
    (IndexUse.stage chosen normalized [9,2]).check first = .ok ⟨⟨17,[8,2]⟩,[9,2]⟩ ∧
    (IndexUse.stage chosen normalized [2,9]).check first = .error (.inr ()) ∧
    (IndexUse.stage chosen normalized [9]).check first = .error (.inr ()) ∧
    (IndexUse.stage chosen normalized [9,2,2]).check first = .error (.inr ()) ∧
    (IndexUse.stage chosen normalized [9,2]).check ⟨.argument 1,[]⟩ = .error (.inl ()) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.IndexCases
