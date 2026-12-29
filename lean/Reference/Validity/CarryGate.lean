import Reference.Validity.CarryParameter

/-! Only entry and edges to this loop top supply parameters. Check the
entry first. A mismatch on a continue means the kept binding was not
re-established. This decision uses exactly the source invariant. -/
namespace Reference.Validity.CarryGate
open CarryParameter LoopExitBindings JoinFactFresh VersionRead

variable {K V : Type} (p : K → Fact)

-- spec: elab.kept logic.kept.loop
def Fits (k : K) (s : Site K V) := (s.locals k).type = read s.now (p k)

-- spec: elab.kept logic.kept.loop
def check (z : K × Site K V) : Except Unit Unit :=
  if (z.2.locals z.1).type = read z.2.now (p z.1) then .ok () else .error ()

-- spec: elab.kept logic.kept.loop
theorem checked (z : K × Site K V) (u : Unit) :
    check p z = .ok u ↔ Fits p z.1 z.2 := by
  cases u
  rw [check,guard_success,and_iff_left rfl,Fits]

-- spec: elab.kept logic.kept.loop
def gate : Stage (K × Site K V) Unit Unit :=
  Stage.ofDecision (check p) (fun z _ => Fits p z.1 z.2) (checked p)

-- spec: elab.kept
def Entry (i : Input K V) :=
  ∀ k ∈ i.bindings, Assigned i.edges k → Fits p k i.entry

-- spec: elab.kept
def Back (i : Input K V) :=
  ∀ k ∈ i.bindings, Assigned i.edges k →
    ∀ a ∈ i.edges, a.exit = .back → Fits p k a.site

-- spec: elab.kept
def entryOk (i : Input K V) :=
  (required i).all fun k => meets (gate p) k i.entry

-- spec: elab.kept
theorem entered (i : Input K V) : entryOk p i = true ↔ Entry p i := by
  simp only [entryOk,required,List.all_eq_true,List.mem_filter,marked_iff,met,and_imp,Entry]
  rfl

-- spec: elab.kept logic.kept.loop
theorem incoming (i : Input K V) (ks : List K) :
    LoopExitBindings.run (gate p) i = .ok ks ↔
      Entry p i ∧ Back p i ∧ ks = required i := by
  rw [ran]
  exact ⟨fun ⟨h,e⟩ => ⟨fun k m a => (h k m a).1,fun k m a => (h k m a).2,e⟩,
    fun ⟨h,b,e⟩ => ⟨fun k m a => ⟨h k m a,b k m a⟩,e⟩⟩

-- spec: elab.kept
inductive Error where
  | entryMismatch
  | notReestablished

-- spec: elab.kept
def select (i : Input K V) : Except Error (List K) :=
  if entryOk p i then
    (LoopExitBindings.run (gate p) i).mapError (fun _ => .notReestablished)
  else .error .entryMismatch

-- spec: elab.kept logic.kept.loop
theorem selected (i : Input K V) (ks : List K) :
    select p i = .ok ks ↔ Entry p i ∧ Back p i ∧ ks = required i := by
  have same : (LoopExitBindings.run (gate p) i).mapError (fun _ => Error.notReestablished)
      = .ok ks ↔ LoopExitBindings.run (gate p) i = .ok ks := by
    cases LoopExitBindings.run (gate p) i <;> simp [Except.mapError]
  rw [select,guard_success,entered,same,incoming,and_self_left]

-- spec: elab.kept
def Rejected (i : Input K V) : Error → Prop
  | .entryMismatch => ¬ Entry p i
  | .notReestablished => Entry p i ∧ ¬ Back p i

-- spec: elab.kept
theorem rejected (i : Input K V) (e : Error) :
    select p i = .error e ↔ Rejected p i e := by
  have eq := incoming p i (required i)
  cases h : LoopExitBindings.run (gate p) i with
  | ok ks =>
    obtain ⟨a,b,_⟩ := (incoming ..).mp h
    cases e <;> simp [select,h,Except.mapError,Rejected,a,b,(entered ..).mpr a]
  | error _ =>
    rw [h] at eq
    have bad : Entry p i → ¬ Back p i := fun a b => by cases eq.mpr ⟨a,b,rfl⟩
    rw [select,h]
    split
    · next yes =>
      have a := (entered ..).mp yes
      cases e <;> simp [Except.mapError,Rejected,a,bad a]
    · next no =>
      have a : ¬ Entry p i := fun h => no ((entered ..).mpr h)
      cases e <;> simp [Rejected,a]

-- spec: elab.kept
def stage : Stage (Input K V) (List K) Error :=
  ⟨fun i ks => Entry p i ∧ Back p i ∧ ks = required i,Rejected p,select p,selected p,rejected p⟩

end Reference.Validity.CarryGate
