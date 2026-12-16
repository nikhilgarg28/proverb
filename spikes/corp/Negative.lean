import Examples
open Native Proof Heap Proverb.Charter
namespace Controls

theorem noFabrication (p : Ptr) (v : Word) : ¬ Exchange corp empty (PointsTo p v) := by
  intro ex
  have start : Fits corp initial (join empty empty) := by rw [unit]; exact boot
  have eq := ex initial.get empty start p
  rw [unit] at eq
  simp [PointsTo,one,record,initial] at eq

theorem noGhostWrite (p : Ptr) (u v : Word) (diff : u ≠ v) :
    ¬ Exchange corp (PointsTo p u) (PointsTo p v) := by
  intro ex
  let a : Ptr → Option Cell := fun j => if j = p then some (.value .plain u) else none
  have start : corp.balanced a (join (PointsTo p u) empty) := by
    rw [unit]
    intro j
    by_cases e : j = p <;> simp [a,PointsTo,one,e,record]
  have eq := ex a empty start p
  rw [unit] at eq
  simp [PointsTo,one,a,record,Ne.symm diff] at eq

theorem noUnownedLoad (p : Ptr) (Q : Word → Shares → Prop) :
    ¬ Triple corp empty (.load p .plain) Q := by
  intro proof
  obtain ⟨_,_,_,e,_⟩ := proof initial empty (by rw [unit]; exact boot)
  cases e

theorem halfCannotFree (p : Ptr) (v : Word) :
    ¬ CanIssue corp (Half p v) (.free p) := by
  simp [CanIssue,touch,corp,Half,one,grants]

theorem halfCannotStore (p : Ptr) (v : Word) :
    ¬ CanIssue corp (Half p v) (.store p .plain v) := by
  simp [CanIssue,touch,corp,Half,one,grants]

/-- Key control. A before/after test ALONE admits a same-value store by
    a reader. The independent access check is what makes this illegal. -/
theorem valueOnlyWouldPass (p : Ptr) (v : Word) :
    Triple corp (Half p v) (.store p .plain v) (fun _ q => q = Half p v) := by
  intro m f ok
  obtain ⟨result,_,_,step,_,ret,_⟩ := readHalf p v m f ok
  subst result
  have hit : m.get p = some (.value .plain v) := by
    cases e : m.get p with
    | none => simp [exec,e] at step
    | some cell =>
      rcases cell with _ | ⟨_ | _,w⟩ <;> simp [exec,e] at step
      rw [step.1]
  refine ⟨(),m.put p (some (.value .plain v)),Half p v,by simp [exec,hit],patch ok ?_,rfl⟩
  rw [← hit]
  exact focus ok

def sameWriter (p : Ptr) : Code := .call (.store p .plain 42) fun _ => .done 0
def twoWriters (p : Ptr) : Code := .fork (sameWriter p) (sameWriter p) fun _ _ => .done 0

theorem cannotCertifyWriters (p : Ptr) (r : Shares) (v : valid r) (Q : Post Shares) :
    ¬ Checks corp r (twoWriters p) Q := by
  intro cert
  have ready : Ready (sameWriter p) p .exclusive := .call rfl
  have bad := (raceFree cert v).2.2 p _ _ ready ready
  simp [Access.together] at bad

/-- Replacing a single atomic RMW with two instructions loses updates. -/
def unsafeWorker (p : Ptr) : Code :=
  .call (.load p .plain) fun v => .call (.store p .plain (v+1)) fun _ => .done 0

def lostUpdate : Code :=
  .call .alloc fun p =>
    .call (.init p .plain 0) fun _ =>
      .fork (unsafeWorker p) (unsafeWorker p) fun _ _ => Examples.cleanup p .plain

theorem loss : ∃ m, Steps ⟨initial,lostUpdate⟩ ⟨m,.done 1⟩ := by
  let write := fun (s : Memory) (x : Word) => s.put ⟨0⟩ (some (.value .plain x))
  let m := write (write (write (initial.put ⟨0⟩ (some .vacant)) 0) 1) 1
  refine ⟨(m.put ⟨0⟩ (some .vacant)).put ⟨0⟩ none,.next (.instr ..) (.next (.instr ..) ?_)⟩
  -- Both read zero before either stores one.
  refine .next (.left (.instr ..)) (.next (.right (.instr ..)) ?_)
  refine .next (.left (.instr ..)) (.next (.right (.instr ..)) ?_)
  exact .next (.join ..) (.next (.instr ..) (.next (.instr ..) (.refl _)))

theorem lostUpdateRejected (Q : Post Shares) : ¬ Checks corp empty lostUpdate Q := by
  intro cert
  let t := resume initial .alloc (fun p => .call (.init p .plain 0) fun _ =>
    .fork (unsafeWorker p) (unsafeWorker p) fun _ _ => Examples.cleanup p .plain)
  let u := resume t.mem (.init ⟨0⟩ .plain 0) (fun _ =>
    .fork (unsafeWorker ⟨0⟩) (unsafeWorker ⟨0⟩) fun _ _ => Examples.cleanup ⟨0⟩ .plain)
  let v := resume u.mem (.load ⟨0⟩ .plain) (fun n =>
    .call (.store ⟨0⟩ .plain (n+1)) fun _ => .done 0)
  let bad : MachineState := ⟨v.mem,.fork v.threads (unsafeWorker ⟨0⟩)
    (fun _ _ => Examples.cleanup ⟨0⟩ .plain)⟩
  have reach : Steps ⟨initial,lostUpdate⟩ bad :=
    .next (.instr ..) (.next (.instr ..) (.next (.left (.instr ..)) (.refl _)))
  have ok : Fits corp initial (join empty empty) := by rw [unit]; exact boot
  have race : RaceFree bad.threads := (safety reach cert ok).2.1
  have badPair := race.2.2 ⟨0⟩ .exclusive .read (.call rfl) (.call rfl)
  simp [Access.together] at badPair
end Controls
