import Reference.Validity.DeciderReach
import Reference.Validity.ClassicalGuard

/-! Build a signature summary for each resolved function. Decider
admission reads only the summary of the function it is given. Failures
contain the path from that function to the offending use. -/
namespace Reference.Validity.DeciderSignature
open DeciderReach

variable {n : Nat}

-- spec: logic.decide.computes
structure Signature (n : Nat) where
  classical : Option (List (Fin n))
  choose : Option (List (Fin n))

-- spec: logic.decide.computes
structure Problem (n : Nat) where
  cause : Ban
  chain : List (Fin n)

-- spec: logic.decide.computes
def summarize (g : Graph n) (i : Fin n) : Signature n :=
  ⟨report g .classical i,report g .choose i⟩

-- spec: logic.decide.computes logic.classical
def admit (s : Signature n) : Except (Problem n) Unit :=
  match s.classical,s.choose with
  | some path,_ => .error ⟨.classical,path⟩
  | none,some path => .error ⟨.choose,path⟩
  | none,none => .ok ()

-- spec: logic.decide.computes
theorem admitted (s : Signature n) (out : Unit) :
    admit s = .ok out ↔ s.classical = none ∧ s.choose = none := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> simp [admit]

-- spec: logic.decide.computes
theorem errors (s : Signature n) (e : Problem n) :
    admit s = .error e ↔
      (e.cause = .classical ∧ s.classical = some e.chain) ∨
      (e.cause = .choose ∧ s.classical = none ∧ s.choose = some e.chain) := by
  rcases s with ⟨a,b⟩
  rcases e with ⟨k,path⟩
  cases a <;> cases b <;> cases k <;> simp [admit]

-- spec: logic.decide.computes
def stage (n : Nat) : Stage (Signature n) Unit (Problem n) where
  valid s _ := s.classical = none ∧ s.choose = none
  rejects s e :=
    (e.cause = .classical ∧ s.classical = some e.chain) ∨
    (e.cause = .choose ∧ s.classical = none ∧ s.choose = some e.chain)
  check := admit
  accepts := admitted
  errors := errors

variable (g : Graph n) (i : Fin n)

-- spec: logic.decide.computes logic.classical
theorem safe :
    admit (summarize g i) = .ok () ↔ ¬ Reaches g .classical i ∧ ¬ Reaches g .choose i := by
  rw [admitted]
  exact and_congr (exact_report ..) (exact_report ..)

-- spec: logic.decide.computes logic.classical
theorem reported (e : Problem n) (bad : admit (summarize g i) = .error e) :
    Path g e.cause i e.chain := by
  rcases (errors ..).mp bad with ⟨kind,h⟩ | ⟨kind,_,h⟩ <;> rw [kind] <;>
    exact found g _ n (List.finRange n) i e.chain h

-- spec: logic.decide.computes
theorem failure :
    (∃ e, admit (summarize g i) = .error e) ↔ ∃ b, Reaches g b i := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e.cause,e.chain,reported g i e h⟩
  · rintro ⟨b,hit⟩
    cases h : admit (summarize g i) with
    | error e => exact ⟨e,rfl⟩
    | ok =>
      obtain ⟨a,c⟩ := (safe g i).mp h
      cases b <;> contradiction

-- spec: logic.decide.computes
theorem inherited (j : Fin n) (call : j ∈ (g i).calls) (ok : admit (summarize g i) = .ok ()) :
    admit (summarize g j) = .ok () := by
  have never : ∀ b, ¬ Reaches g b i := by
    intro b
    cases b
    · exact ((safe ..).mp ok).1
    · exact ((safe ..).mp ok).2
  have next : ∀ b, ¬ Reaches g b j := by
    rintro b ⟨chain,path⟩
    exact never b ⟨i::chain,.next call path⟩
  exact (safe ..).mpr ⟨next _,next _⟩

/-- A call edge changes the owner of a subtree. Ordinary decisions are
already evaluated inputs. An opaque demand must occur at a recorded use. -/
-- spec: logic.decide.computes logic.classical
inductive Located {R : Type} : Fin n → ClassicalGuard.Program R → Prop where
  | done : Located root (.done r)
  | plain : (∀ b, Located root (k b)) → Located root (.ask (.plain v) k)
  | decision : (∀ b, Located root (k b)) → Located root (.ask (.decision p d) k)
  | classical : .classical ∈ (g root).uses → Located root (.ask (.classical p) k)
  | call : j ∈ (g root).calls → Located j t → Located root t

-- spec: logic.decide.computes logic.classical
theorem recorded {R : Type} {t : ClassicalGuard.Program R} (h : Located g i t)
    (demand : ClassicalGuard.Demands t) : Reaches g .classical i := by
  induction h with
  | done => cases demand
  | plain _ ih => cases demand with | plain rest => exact ih _ rest
  | decision _ ih => cases demand with | decision rest => exact ih _ rest
  | classical used => exact ⟨_,.here used⟩
  | call edge _ ih =>
    obtain ⟨path,h⟩ := ih demand
    exact ⟨_ :: path,.next edge h⟩

-- spec: logic.decide.computes logic.classical
theorem cannot_demand {R : Type} (t : ClassicalGuard.Program R)
    (located : Located g i t)
    (admitted : admit (summarize g i) = .ok ()) : ∃ result, ClassicalGuard.run t = .ok result := by
  cases h : ClassicalGuard.run t with
  | ok result => exact ⟨result,rfl⟩
  | error => exact (((safe ..).mp admitted).1 (recorded g i located ((ClassicalGuard.stuck ..).mp h))).elim

-- spec: logic.decide.computes
structure Declaration (n : Nat) where
  body : Signature n
  proof : Signature n

-- spec: logic.decide.computes
def register (d : Declaration n) := admit d.body

-- spec: logic.decide.computes
theorem independent (s p q : Signature n) : register ⟨s,p⟩ = register ⟨s,q⟩ := rfl

-- spec: logic.decide.computes
def exampleGraph : Graph 4 := fun vertex =>
  match vertex.val with
  | 0 => ⟨[.classical],[]⟩
  | 1 => ⟨[],[0]⟩
  | 2 => ⟨[],[1]⟩
  | _ => ⟨[],[]⟩

-- spec: logic.decide.computes logic.classical
theorem direct :
    admit (summarize exampleGraph 1) = .error ⟨.classical,[1,0]⟩ := rfl

-- spec: logic.decide.computes logic.classical
theorem two_calls :
    admit (summarize exampleGraph 2) = .error ⟨.classical,[2,1,0]⟩ := rfl

-- spec: logic.decide.computes logic.classical
theorem in_proof :
    register ⟨summarize exampleGraph 3,summarize exampleGraph 0⟩ = .ok () := rfl

end Reference.Validity.DeciderSignature
