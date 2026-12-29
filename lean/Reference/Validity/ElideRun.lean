import Reference.Validity.ElideCode

/-! A straight-line segment, or the executed path through an enclosing control-flow graph. Observable operations may return any state or fail, including during argument evaluation. Each removed call needs a finite derivation, and kept calls see the projected argument and result slots. -/
namespace Reference.Validity.ElideRun
open ElideSlots ElideBody ElideCode ElideReturns

variable {S E : Type} (p : ElideGraph.Policy) (ds : Program)
    (step : Target → S → Except E S)

-- spec: fn.erase erase.phantom
inductive Act (s : S) : Source → Except E S → Prop where
  | ghost : Absent (role u) slot → Act s (.data i u slot) (.ok s)
  | payload : ¬ Absent (role u) slot →
      Act s (.data i u slot) (step (.data i u slot) s)
  | erased : Returns p ds n → Act s (.invoke i n h) (.ok s)
  | runtime : ¬ Marked ds n → Layout h shape →
      Act s (.invoke i n h) (step (.invoke i n shape) s)
  | effect : Act s (.effect i) (step (.effect i) s)
  | instruction : Act s (.instruction i) (step (.instruction i) s)

-- spec: fn.erase erase.phantom
inductive Runs : List Source → S → Except E S → Prop where
  | nil : Runs [] s (.ok s)
  | stop : Act p ds step s a (.error e) → Runs (a::xs) s (.error e)
  | next : Act p ds step s a (.ok t) → Runs xs t result → Runs (a::xs) s result

-- spec: fn.erase erase.phantom
def run : List Target → S → Except E S
  | [], s => .ok s
  | a::xs, s => step a s >>= run xs

-- spec: fn.erase erase.phantom
def applyOp (a : Option Target) (s : S) : Except E S :=
  match a with
  | none => .ok s
  | some b => step b s

-- spec: fn.erase erase.phantom
theorem silent (ok : (ElideGraph.stage p).check ds = .ok out) (s : S)
    (a : Source) (t : Except E S) : applyOp step (emit ds a) s = t ↔ Act p ds step s a t := by
  constructor
  · rintro rfl
    generalize eq : emit ds a = v
    cases (emitted ..).mp eq with
    | ghost h => exact .ghost h
    | payload h => exact .payload h
    | erased h => exact .erased ((justified p ds ok _).mp ((found ..).mpr h))
    | runtime h l => exact .runtime h l
    | effect => exact .effect
    | instruction => exact .instruction
  · intro h
    cases h with
    | ghost h => rw [(emitted ..).mpr (.ghost h)]; rfl
    | payload h => rw [(emitted ..).mpr (.payload h)]; rfl
    | erased h => rw [(removed ds ok ..).mpr h]; rfl
    | runtime h l => rw [(emitted ..).mpr (.runtime h l)]; rfl
    | effect | instruction => rfl

-- spec: fn.erase erase.phantom
theorem first (s : S) (a : Source) (xs : List Source) :
    run step (compile ds (a::xs)) s =
      (applyOp step (emit ds a) s >>= run step (compile ds xs)) := by
  cases h : emit ds a <;> simp [compile,h,applyOp,run]; rfl

-- spec: fn.erase erase.phantom
theorem result (ok : (ElideGraph.stage p).check ds = .ok out)
    (xs : List Source) (s : S) (t : Except E S) :
    run step (compile ds xs) s = t ↔ Runs p ds step xs s t := by
  constructor
  · rintro rfl
    induction xs generalizing s with
    | nil => exact .nil
    | cons a xs ih =>
      rw [first]
      cases eq : applyOp step (emit ds a) s with
      | error e => exact .stop ((silent p ds step ok ..).mp eq)
      | ok t => exact .next ((silent p ds step ok ..).mp eq) (ih t)
  · intro h
    induction h with
    | nil => rfl
    | stop a => rw [first,(silent p ds step ok ..).mpr a]; rfl
    | next a _ ih => rw [first,(silent p ds step ok ..).mpr a]; exact ih

-- spec: fn.erase erase.phantom
theorem preserved (ok : (ElideGraph.stage p).check ds = .ok out)
    (lowering : (ElideCode.stage ds).check xs = .ok ys) (s : S) (t : Except E S) :
    run step ys s = t ↔ Runs p ds step xs s t := by
  rw [← (compiled ..).mpr ((ElideCode.stage ds).accepts _ _ |>.mp lowering)]
  exact result p ds step ok ..

end Reference.Validity.ElideRun
