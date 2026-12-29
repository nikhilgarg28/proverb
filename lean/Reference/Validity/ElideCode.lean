import Reference.Validity.ElideReturns

/-! Runtime projection at a resolved site. The enclosing control flow supplies sites in order. Evaluation and cleanup have their own sites, distinct from payload construction, passing and result writes. Each call carries the resolved callee's header instantiated with actual slots. -/
namespace Reference.Validity.ElideCode
open ElideSlots ElideBody

-- spec: fn.erase erase.phantom
inductive Use where
  | build | move | argument | result

-- spec: fn.erase erase.phantom
def role : Use → Role
  | .argument => .argument
  | _ => .stored

-- spec: fn.erase erase.phantom
inductive Op (H : Type) where
  | data (site : Nat) (use : Use) (slot : Slot)
  | invoke (site name : Nat) (header : H)
  | effect (site : Nat)
  | instruction (site : Nat)

-- spec: fn.erase erase.phantom
abbrev Source := Op Header
-- spec: fn.erase erase.phantom
abbrev Target := Op Shape

variable (ds : Program)

-- spec: fn.erase erase.phantom
def emit : Source → Option Target
  | .data i u s => if skip (role u) s then none else some (.data i u s)
  | .invoke i n h => if marked ds n then none else some (.invoke i n (lower h))
  | .effect i => some (.effect i)
  | .instruction i => some (.instruction i)

-- spec: fn.erase erase.phantom
inductive Produces : Source → Option Target → Prop where
  | ghost : Absent (role u) s → Produces (.data i u s) none
  | payload : ¬ Absent (role u) s → Produces (.data i u s) (some (.data i u s))
  | erased : Marked ds n → Produces (.invoke i n h) none
  | runtime : ¬ Marked ds n → Layout h shape →
      Produces (.invoke i n h) (some (.invoke i n shape))
  | effect : Produces (.effect i) (some (.effect i))
  | instruction : Produces (.instruction i) (some (.instruction i))

-- spec: fn.erase erase.phantom
theorem emitted (o : Source) (v : Option Target) : emit ds o = v ↔ Produces ds o v := by
  constructor
  · rintro rfl
    cases o with
    | effect => exact .effect
    | instruction => exact .instruction
    | data i u s =>
      rw [emit]; split
      · exact .ghost ((skipped ..).mp ‹_›)
      · exact .payload (by rw [← skipped]; assumption)
    | invoke i n h =>
      rw [emit]; split
      · exact .erased ((found ..).mp ‹_›)
      · exact .runtime (by rw [← found]; assumption) ((ElideSlots.stage.accepts ..).mp rfl)
  · intro h
    cases h with
    | ghost a => simp [emit,skipped,a]
    | payload a => simp [emit,skipped,a]
    | erased a => simp [emit,found,a]
    | runtime a layout =>
      have eq := (ElideSlots.stage.accepts ..).mpr layout
      change Except.ok (ε := Empty) _ = _ at eq
      cases eq
      simp [emit,found,a]
    | effect | instruction => rfl

-- spec: fn.erase erase.phantom
def compile (xs : List Source) := xs.filterMap (emit ds)

-- spec: fn.erase erase.phantom
inductive ProgramOf : List Source → List Target → Prop where
  | nil : ProgramOf [] []
  | remove : Produces ds a none → ProgramOf xs ys → ProgramOf (a::xs) ys
  | keep : Produces ds a (some b) → ProgramOf xs ys → ProgramOf (a::xs) (b::ys)

-- spec: fn.erase erase.phantom
theorem compiled (xs : List Source) (ys : List Target) :
    compile ds xs = ys ↔ ProgramOf ds xs ys := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      cases h : emit ds x
      · simpa [compile,h] using ProgramOf.remove ((emitted ..).mp h) ih
      · simpa [compile,h] using ProgramOf.keep ((emitted ..).mp h) ih
  · intro h
    induction h with
    | nil => rfl
    | remove a _ ih | keep a _ ih => simp [compile,(emitted ..).mpr a] at ih ⊢; exact ih

-- spec: fn.erase erase.phantom
def stage : Stage (List Source) (List Target) Empty where
  check xs := .ok (compile ds xs)
  valid := ProgramOf ds
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq]; exact compiled ..
  errors _ e := nomatch e

-- spec: fn.erase erase.phantom
theorem splice (xs ys : List Source) :
    compile ds (xs ++ ys) = compile ds xs ++ compile ds ys := List.filterMap_append

-- spec: erase.phantom
theorem payload (ph : ElideClass.Phantom t) (u : Use) (i j : Nat) :
    emit ds (.data i u ⟨j,.value,t⟩) = none :=
  (emitted ..).mpr (.ghost ⟨ph,.inl rfl⟩)

-- spec: erase.phantom
theorem pointer (ph : ElideClass.Phantom t) (ref : m ≠ .value) (i j : Nat) :
    let s := Slot.mk j m t
    emit ds (.data i .argument s) = none ∧
    emit ds (.data i .move s) = some (.data i .move s) := by
  exact ⟨(emitted ..).mpr (.ghost ⟨ph,.inr rfl⟩),
    (emitted ..).mpr (.payload (by simp [Absent,ref,role]))⟩

-- spec: fn.erase
theorem instruction (xs ys : List Source) (i : Nat) :
    compile ds (xs ++ .instruction i :: ys) =
      compile ds xs ++ .instruction i :: compile ds ys := by
  rw [splice]; rfl

-- spec: fn.erase erase.phantom
theorem unmarked (plain : ¬ Marked ds n) (h : Header) (i : Nat) :
    emit ds (.invoke i n h) = some (.invoke i n (lower h)) :=
  (emitted ..).mpr (.runtime plain ((ElideSlots.stage.accepts ..).mp rfl))

-- spec: fn.erase erase.phantom
theorem removed (ok : (ElideGraph.stage p).check ds = .ok out) (n i : Nat) (h : Header) :
    emit ds (.invoke i n h) = none ↔ ElideReturns.Returns p ds n := by
  rw [← ElideReturns.justified p ds ok]
  simp [emit]

end Reference.Validity.ElideCode
