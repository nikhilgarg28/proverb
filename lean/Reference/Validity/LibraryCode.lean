import Reference.Validity.LibraryUse

/-! The boundary between a checked comparison and its component calls.
A call can return an observation that determines all subsequent work,
including early exit. Inputs and outputs are already at the concrete
interface of this instance. Layout and const arguments are fixed here. -/
namespace Reference.Validity.LibraryCode
open TupleCatalog LibraryUse

variable {X Y R S E I J K : Type}

-- spec: gen.std.tuple-impl gen.compile
inductive Body (J X Y R : Type) where
  | done (result : R)
  | call (target : J) (arg : X) (next : Y → Body J X Y R)

-- spec: gen.std.tuple-impl gen.compile
def specialize (resolve : J → K) : Body J X Y R → Body K X Y R
  | .done r => .done r
  | .call slot x next => .call (resolve slot) x fun y => specialize resolve (next y)

-- spec: gen.std.tuple-impl gen.compile
abbrev Invoke (X Y S E : Type) := Nat → X → S → Except E (Y × S)

-- spec: gen.std.tuple-impl gen.compile
def run (invoke : Invoke X Y S E) (targets : J → Nat) : Body J X Y R → S → Except E (R × S)
  | .done result, state => .ok (result,state)
  | .call slot arg next, state =>
    match invoke (targets slot) arg state with
    | .error e => .error e
    | .ok (answer,s) => run invoke targets (next answer) s

-- spec: gen.std.tuple-impl gen.compile
theorem dispatch (invoke : Invoke X Y S E) (targets : J → Nat) (code : Body J X Y R) (s : S) :
    run invoke id (specialize targets code) s = run invoke targets code s := by
  induction code generalizing s with
  | done => rfl
  | call slot arg next ih =>
    simp only [specialize,run,id_eq]
    cases invoke (targets slot) arg s with
    | error => rfl
    | ok pair => exact ih _ _

-- spec: gen.std.tuple-impl gen.compile
inductive Mode where
  | dictionary | specialized

-- spec: gen.std.tuple-impl gen.compile
structure Interface where
  symbol : Nat
  abi : Nat
  signature : Nat
  proofDependencies : List Nat

-- spec: gen.std.tuple-impl gen.compile
structure Template (I X Y R : Type) where
  interface : Interface
  code : ∀ n, I → Body (Fin n) X Y R

-- spec: gen.std.tuple-impl gen.compile
inductive Implementation (I X Y R : Type) where
  | shared {n : Nat} (table : Fin n → Nat) (body : I → Body (Fin n) X Y R)
  | specialized (body : I → Body Nat X Y R)

-- spec: gen.std.tuple-impl gen.compile
structure Function (I X Y R : Type) where
  key : Key
  request : Query
  interface : Interface
  implementation : Implementation I X Y R

-- spec: gen.std.tuple-impl gen.compile
def Dictionary (q : Query) (table : Fin q.key.components → Nat) :=
  ∀ i, q.dict i = some (bound q.key,table i)

-- spec: gen.std.tuple-impl gen.compile
theorem populated (q : Query) (ok : Meets q) (i : Fin q.key.components) :
    (q.dict i).isSome = true := by
  obtain ⟨id,eq⟩ := ok i
  rw [eq]; rfl

-- spec: gen.std.tuple-impl gen.compile
def table (q : Query) (ok : Meets q) (i : Fin q.key.components) :=
  ((q.dict i).get (populated q ok i)).2

-- spec: gen.std.tuple-impl gen.compile
theorem exact_table (q : Query) (ok : Meets q) (t : Fin q.key.components → Nat) :
    table q ok = t ↔ Dictionary q t := by
  have key (i : Fin q.key.components) : q.dict i = some (bound q.key,table q ok i) := by
    obtain ⟨id,eq⟩ := ok i
    have h := Option.some.inj ((Option.some_get (populated q ok i)).trans eq)
    rw [eq,table,h]
  constructor
  · rintro rfl; exact key
  · exact fun d => funext fun i =>
      congrArg Prod.snd (Option.some.inj ((key i).symm.trans (d i)))

variable (inst : Instance (Template I X Y R)) (ok : Meets inst.request)

-- spec: gen.std.tuple-impl gen.compile
def lower (inst : Instance (Template I X Y R)) (ok : Meets inst.request) (mode : Mode) :
    Function I X Y R :=
  let calls := table inst.request ok
  let code := inst.entry.2.code inst.request.key.components
  ⟨inst.entry.1,inst.request,inst.entry.2.interface,match mode with
    | .dictionary => .shared calls code
    | .specialized => .specialized (fun i => specialize calls (code i))⟩

-- spec: gen.std.tuple-impl gen.compile
def invokeAt (invoke : Invoke X Y S E) (f : Function I X Y R) (i : I) (s : S) :=
  match f.implementation with
  | .shared calls body => run invoke calls (body i) s
  | .specialized body => run invoke id (body i) s

-- spec: gen.std.tuple-impl gen.compile
theorem same (invoke : Invoke X Y S E) (input : I) (state : S) :
    invokeAt invoke (lower inst ok .specialized) input state =
      invokeAt invoke (lower inst ok .dictionary) input state :=
  dispatch invoke (table inst.request ok) (inst.entry.2.code _ input) state

-- spec: gen.std.tuple-impl gen.compile
theorem retained (mode : Mode) :
    let f := lower inst ok mode
    f.key = inst.entry.1 ∧ f.request = inst.request ∧ f.interface = inst.entry.2.interface :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.LibraryCode
