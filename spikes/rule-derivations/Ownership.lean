import Std

/- A narrow surface language after name and type resolution. A block has one
immutable, initially uninitialized binding. Sources supply already typed
values. A by-value use passes the local to a consuming sink. A logical read
binds an unused snapshot. There are no permissions, borrows or subplaces. -/
namespace Ground.Local

inductive Kind where
  | copy | plainMove | managed | linear
  deriving DecidableEq, Repr

structure Field where
  kind : Kind
  logical : Bool

structure Marks where
  copy : Bool
  linear : Bool
  drop : Bool
  logical : Bool

-- Field classes are established inputs. A managed field requires cleanup.
def copyOK (a : Marks) (fs : List Field) :=
  !a.copy || (!a.linear && !a.drop && fs.all (fun f => decide (f.kind = .copy)))

def fieldsOK (a : Marks) (fs : List Field) :=
  !(a.linear && a.drop) && (a.linear || a.drop || fs.all (fun f => decide (f.kind ≠ .linear)))

def logicOK (a : Marks) (fs : List Field) :=
  !a.logical || fs.all (·.logical)

def classify (a : Marks) (fs : List Field) : Option Kind :=
  if !(copyOK a fs && fieldsOK a fs && logicOK a fs) then none
  else if a.copy then some .copy
  else if a.linear then some .linear
  else if a.drop || fs.any (fun f => decide (f.kind = .managed)) then some .managed
  else some .plainMove

-- Class prerequisites for a Copy declaration with any number of non-permission fields.
-- spec: types.class.copy
theorem copyDecl (a : Marks) (fs : List Field) (h : a.copy = true) :
    copyOK a fs = true ↔ a.linear = false ∧ a.drop = false ∧ ∀ f ∈ fs, f.kind = .copy := by
  simp [copyOK, h, and_assoc]

-- A linear field forces exactly one of !Discard and Drop. Checking the body is separate.
-- spec: types.class.discard.fields
theorem linearField (a : Marks) (fs : List Field) (h : ∃ f ∈ fs, f.kind = .linear) :
    fieldsOK a fs = true ↔ a.linear ≠ a.drop := by
  obtain ⟨f, mem, lin⟩ := h
  have no : ¬ (∀ x ∈ fs, x.kind ≠ .linear) := fun h => h f mem lin
  cases a with
  | mk c l d g => cases l <;> cases d <;> simp [fieldsOK, no]

-- Logical derivation checks every field.
-- spec: types.class.logical
theorem logicalFields (a : Marks) (fs : List Field) (h : a.logical = true) :
    logicOK a fs = true ↔ ∀ f ∈ fs, f.logical = true := by
  simp [logicOK, h]

-- Default is movable and discardable, even if field cleanup makes it non-plain.
-- spec: types.class.default
theorem unmarked (fs : List Field) (h : ∀ f ∈ fs, f.kind ≠ .linear) :
    let k := classify ⟨false, false, false, false⟩ fs
    k = some .plainMove ∨ k = some .managed := by
  simp [classify, copyOK, fieldsOK, logicOK]
  grind

inductive Slot where
  | fresh | spent | full (token : Nat)
  deriving DecidableEq, Repr
inductive Cmd where
  | assign (token : Nat) | give | snapshot
  deriving Repr
inductive Op where
  | store (token : Nat) | copy | move | ghost | drop | endLocal
  deriving DecidableEq, Repr
inductive Event where
  | passed (token : Nat) | dropped (token : Nat)
  deriving DecidableEq, Repr
inductive Fault where
  | reassigned | unavailable | unconsumed
  deriving DecidableEq, Repr

/-- Declarative source semantics. Evidence lives in Prop, never in the executable output. -/
inductive Step (k : Kind) : Slot → Cmd → Op → Slot → List Event → Prop where
  | initLocal : Step k .fresh (.assign n) (.store n) (.full n) []
  | copy : k = .copy → Step k (.full n) .give .copy (.full n) [.passed n]
  | move : k ≠ .copy → Step k (.full n) .give .move .spent [.passed n]
  | snapshot : Step k (.full n) .snapshot .ghost (.full n) []

inductive Finish (k : Kind) : Slot → List Op → List Event → Prop where
  | fresh : Finish k .fresh [.endLocal] []
  | spent : Finish k .spent [.endLocal] []
  | plain : (k = .copy ∨ k = .plainMove) → Finish k (.full n) [.endLocal] []
  | managed : k = .managed → Finish k (.full n) [.drop, .endLocal] [.dropped n]

/-- A derivation must cover the entire input and close the local. -/
inductive Valid (k : Kind) : Slot → List Cmd → List Op → List Event → Prop where
  | done : Finish k s code obs → Valid k s [] code obs
  | next : Step k s c op t now → Valid k t cs code later →
      Valid k s (c :: cs) (op :: code) (now ++ later)

inductive Bad : Slot → Cmd → Fault → Prop where
  | reassigned : s ≠ .fresh → Bad s (.assign n) .reassigned
  | readFresh : Bad .fresh .give .unavailable
  | readSpent : Bad .spent .give .unavailable
  | snapFresh : Bad .fresh .snapshot .unavailable
  | snapSpent : Bad .spent .snapshot .unavailable

/-- The first error is preceded by a derivation of the legal prefix. -/
inductive Reject (k : Kind) : Slot → List Cmd → Fault → Prop where
  | exit : k = .linear → Reject k (.full n) [] .unconsumed
  | here : Bad s c why → Reject k s (c :: cs) why
  | later : Step k s c op t now → Reject k t cs why → Reject k s (c :: cs) why

-- Executable implementation, with no call to the relations above.
def lower (k : Kind) (s : Slot) : Cmd → Except Fault (Op × Slot)
  | .assign n => if s = .fresh then .ok (.store n, .full n) else .error .reassigned
  | .give => match s with
    | .full _ => if k = .copy then .ok (.copy, s) else .ok (.move, .spent)
    | _ => .error .unavailable
  | .snapshot => match s with
    | .full _ => .ok (.ghost, s)
    | _ => .error .unavailable

def finish (k : Kind) (s : Slot) : Except Fault (List Op) :=
  match s, k with
  | .full _, .linear => .error .unconsumed
  | .full _, .managed => .ok [.drop, .endLocal]
  | _, _ => .ok [.endLocal]

def check (k : Kind) (s : Slot) : List Cmd → Except Fault (List Op)
  | [] => finish k s
  | c :: cs =>
    match lower k s c with
    | .error e => .error e
    | .ok (op, t) => (op :: ·) <$> check k t cs

-- An uninitialized declaration can be assigned once, even if the value later moves.
-- spec: values.local
theorem assignOnce (k : Kind) (s : Slot) (n : Nat) :
    lower k s (.assign n) = .ok (.store n, .full n) ↔ s = .fresh := by
  cases s <;> simp [lower]

-- By-value use chooses the appropriate operand and changes availability.
-- spec: values.modes
theorem passing (k : Kind) (n : Nat) :
    lower k (.full n) .give =
      .ok (if k = .copy then (.copy, .full n) else (.move, .spent)) := by
  cases k <;> rfl

-- An owned non-plain discardable local emits a drop before the scope ends.
-- spec: values.drop
theorem cleanup (s : Slot) :
    finish .managed s = .ok [.drop, .endLocal] ↔ ∃ n, s = .full n := by
  cases s <;> simp [finish]

theorem step_correct (k : Kind) (s : Slot) (c : Cmd) :
    match lower k s c with
    | .ok (op,t) => ∃ events, Step k s c op t events
    | .error e => Bad s c e := by
  cases c <;> cases s <;> cases k <;> simp [lower] <;>
    first | exact .readFresh | exact .readSpent | exact .snapFresh | exact .snapSpent
          | exact .reassigned (by simp)
          | exact ⟨_, .initLocal⟩ | exact ⟨_, .snapshot⟩
          | exact ⟨_, .copy rfl⟩ | exact ⟨_, .move (by decide)⟩

theorem correct (k : Kind) (s : Slot) (cs : List Cmd) :
    match check k s cs with
    | .ok code => ∃ obs, Valid k s cs code obs
    | .error e => Reject k s cs e := by
  induction cs generalizing s with
  | nil =>
    cases s <;> cases k <;> simp [check, finish] <;>
      first | exact .exit rfl | exact ⟨_, .done .fresh⟩ | exact ⟨_, .done .spent⟩
            | exact ⟨_, .done (.plain (by simp))⟩ | exact ⟨_, .done (.managed rfl)⟩
  | cons c cs ih =>
    have l := step_correct k s c
    rw [check]
    cases eq : lower k s c with
    | error e =>
      rw [eq] at l
      exact .here l
    | ok pair =>
      obtain ⟨op,t⟩ := pair
      rw [eq] at l
      obtain ⟨now, step⟩ := l
      simp only
      have rest := ih t
      cases he : check k t cs with
      | error e => rw [he] at rest; exact .later step rest
      | ok code =>
        rw [he] at rest
        obtain ⟨later, valid⟩ := rest
        exact ⟨_, .next step valid⟩

theorem Step.lowered (h : Step k s c op t now) : lower k s c = .ok (op,t) := by
  cases h with
  | initLocal | snapshot => rfl
  | copy eq => simp [lower, eq]
  | move ne => simp [lower, ne]

-- All supported surface derivations generate exactly their prescribed Core sequence.
-- spec: elab.table
theorem complete (h : Valid k s cs code events) : check k s cs = .ok code := by
  induction h with
  | done h =>
    cases h with
    | plain eq => rcases eq with rfl | rfl <;> rfl
    | managed eq => subst k; rfl
    | _ => rfl
  | next h _ ih => rw [check, h.lowered]; simp [ih]; rfl

theorem reject_complete (h : Reject k s cs e) : check k s cs = .error e := by
  induction h with
  | exit eq => subst k; rfl
  | here h =>
    cases h with
    | reassigned ne => rw [check]; simp [lower, ne]
    | _ => rfl
  | later step _ ih => rw [check, step.lowered]; simp [ih]; rfl

theorem sound (h : check k s cs = .ok code) : ∃ events, Valid k s cs code events := by
  have a := correct k s cs
  rw [h] at a
  exact a

theorem reject_sound (h : check k s cs = .error e) : Reject k s cs e := by
  have a := correct k s cs
  rw [h] at a
  exact a

theorem disjoint (yes : Valid k s cs code events) (no : Reject k s cs e) : False := by
  have bad := (complete yes).symm.trans (reject_complete no)
  cases bad

-- Determinism of the relation, even though two proofs may use different evidence.
-- spec: elab.deterministic
theorem unique (a : Valid k s cs p obs) (b : Valid k s cs q obs') : p = q :=
  Except.ok.inj ((complete a).symm.trans (complete b))

-- On entry with a live linear value, every successful derivation consumes
-- exactly that value once, with no trace of an implicit drop.
-- spec: types.class.discard
theorem linearOnce (h : Valid .linear (.full n) cs code obs) :
    obs = [.passed n] := by
  suffices ∀ s, Valid .linear s cs code obs →
      obs = (match s with | .full v => [.passed v] | _ => []) ∨ s = .fresh by
    exact (this _ h).resolve_right (by simp)
  intro s valid
  clear h
  induction valid with
  | done exit =>
    cases exit with
    | plain h | managed h => simp at h
    | _ => simp
  | next step _ ih =>
    cases step with
    | initLocal => simp
    | copy h => contradiction
    | move _ | snapshot => simp_all

/- An independent checker over instructions. Once surface mutability has
   been checked, Core only distinguishes empty and occupied slots. It may
   therefore accept code that an immutable surface binding cannot generate. -/
def update (k : Kind) (slot : Option Nat) : Op → Option (Option Nat)
  | .store n => if slot.isSome then none else some (some n)
  | .copy => if k = .copy && slot.isSome then some slot else none
  | .move => if k ≠ .copy && slot.isSome then some none else none
  | .ghost => if slot.isSome then some slot else none
  | .drop => if k = .managed && slot.isSome then some none else none
  | .endLocal => none

def mayEnd (k : Kind) (slot : Option Nat) : Bool :=
  slot.isNone || decide (k = .copy) || decide (k = .plainMove)

def core (k : Kind) (slot : Option Nat) : List Op → Bool
  | [] => false
  | .endLocal :: rest => rest.isEmpty && mayEnd k slot
  | i :: rest => (update k slot i).any fun next => core k next rest

-- Copy requires a live Copy local and preserves its content.
-- spec: core.check.copy
theorem copy (k : Kind) (s t : Option Nat) :
    update k s .copy = some t ↔ k = .copy ∧ ∃ x, s = some x ∧ t = some x := by
  cases s <;> simp [update, eq_comm, and_comm]

-- Move requires an owned, occupied non-Copy local and empties it.
-- spec: core.check.move
theorem move (k : Kind) (s t : Option Nat) :
    update k s .move = some t ↔ k ≠ .copy ∧ s ≠ none ∧ t = none := by
  cases k <;> cases s <;> simp [update] <;> grind

-- These right-hand sides are already evaluated and type-correct.
-- spec: core.check.assign
theorem assign (k : Kind) (s t : Option Nat) (n : Nat) :
    update k s (.store n) = some t ↔ s = none ∧ t = some n := by
  cases s <;> simp [update, eq_comm]

-- Ending a hold-free, unopened local is legal precisely when empty or plain.
-- spec: core.check.end
theorem close (k : Kind) (s : Option Nat) :
    core k s [.endLocal] = true ↔ s = none ∨ k = .copy ∨ k = .plainMove := by
  simp [core, mayEnd, or_assoc]

def content : Slot → Option Nat
  | .full x => some x
  | _ => none

theorem preserves (h : Valid k s cs code events) : core k (content s) code = true := by
  induction h with
  | done exit =>
    cases exit with
    | plain eq => rcases eq with rfl | rfl <;> rfl
    | managed eq => subst k; rfl
    | _ => rfl
  | next step _ ih =>
    cases step with
    | initLocal | snapshot => exact ih
    | copy eq => subst k; exact ih
    | move ne => simp [core, update, ne, content] at *; exact ih

/- An erased slot is just a number. Reading by move and copying both become
   a load. The runtime doesn't clear moved bits or store a live flag. -/
inductive IR where
  | store (n : Nat) | send | cleanup
  deriving Repr

def erase : List Op → List IR
  | [] => []
  | .store n :: xs => .store n :: erase xs
  | .copy :: xs | .move :: xs => .send :: erase xs
  | .drop :: xs => .cleanup :: erase xs
  | .ghost :: xs | .endLocal :: xs => erase xs

def run (bits : Nat) : List IR → List Event
  | [] => []
  | .store v :: xs => run v xs
  | .send :: xs => .passed bits :: run bits xs
  | .cleanup :: xs => .dropped bits :: run bits xs

-- An erased slot can hold arbitrary stale bits when its source is unavailable.
def Represents (s : Slot) (bits : Nat) : Prop :=
  ∀ n, content s = some n → bits = n

-- Compare the runtime event trace with that of the derivation. This includes
-- payloads, ordering, drops and the erasure of unused logical snapshots.
-- spec: core.dyn.erasure
theorem erasure (h : Valid k s cs code events) (rep : Represents s bits) :
    run bits (erase code) = events := by
  induction h generalizing bits with
  | done exit =>
    cases exit with
    | managed _ => rw [rep _ rfl]; rfl
    | _ => rfl
  | next step _ ih =>
    cases step with
    | initLocal => exact ih (by simp [Represents, content])
    | snapshot => exact ih rep
    | copy _ => rw [erase, run, ih rep, rep _ rfl]; rfl
    | move _ => rw [erase, run, ih (by simp [Represents, content]), rep _ rfl]; rfl

-- One pipeline theorem. Announcing a result requires the intermediate
-- invariant and the runtime simulation, not merely a legal final state.
theorem pipeline (k : Kind) (cmds : List Cmd) :
    match check k .fresh cmds with
    | .error why => Reject k .fresh cmds why ∧
        ¬ ∃ code obs, Valid k .fresh cmds code obs
    | .ok code => core k none code = true ∧
        ∃ obs, Valid k .fresh cmds code obs ∧ ∀ bits, run bits (erase code) = obs := by
  cases eq : check k .fresh cmds with
  | error why =>
    have bad := reject_sound eq
    exact ⟨bad, fun ⟨_, _, h⟩ => disjoint h bad⟩
  | ok code =>
    obtain ⟨obs, valid⟩ := sound eq
    exact ⟨preserves valid, obs, valid, fun _ => erasure valid (by simp [Represents, content])⟩

end Ground.Local
