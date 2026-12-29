import Reference.Validity.Traversal
import Reference.Validity.EmptyLayout

/-! An atom is a resolved type class at a use, including bounds and already checked components. Classify a runtime nominal declaration after collecting the fields across its variants. A runtime tag is a further observable part. Whether a given enum has such a tag is a separate layout question. -/
namespace Reference.Validity.ElideClass
-- spec: types.class.phantom
inductive Part where
  | unit | logical | proof | marked (typeId : Nat) | runtime (typeId : Nat)
  deriving DecidableEq

-- spec: types.class.phantom
inductive Phantom : Part → Prop where
  | unit : Phantom .unit
  | logical : Phantom .logical
  | proof : Phantom .proof
  | marked : Phantom (.marked n)

-- spec: types.class.phantom
def ghost : Part → Bool
  | .runtime _ => false
  | _ => true

-- spec: types.class.phantom
theorem classified (p : Part) : ghost p = true ↔ Phantom p := by
  cases p <;> constructor <;> intro h <;> first | rfl | constructor | cases h

-- spec: types.class.phantom
structure Decl where
  id : Nat
  request : Bool
  tag : Bool
  fields : List Part

-- spec: types.class.phantom
inductive Valid : Decl → Part → Prop where
  | ordinary : Valid ⟨n,false,t,fs⟩ (.runtime n)
  | derive : (∀ f ∈ fs, Phantom f) → Valid ⟨n,true,false,fs⟩ (.marked n)

-- spec: types.class.phantom
def check (x : Decl) : Except Unit Part :=
  if !x.request then .ok (.runtime x.id)
  else if !x.tag && x.fields.all ghost then .ok (.marked x.id)
  else .error ()

-- spec: types.class.phantom
theorem checked (x : Decl) (p : Part) : check x = .ok p ↔ Valid x p := by
  constructor
  · rcases x with ⟨n,_|_,t,fs⟩
    · rintro (h : Except.ok _ = _); cases h; exact .ordinary
    · cases t with
      | true => intro h; cases h
      | false =>
        intro yes
        change (if fs.all ghost then Except.ok (Part.marked n) else Except.error ()) = Except.ok p at yes
        obtain ⟨h,eq⟩ := guard_success.mp yes
        cases eq
        exact .derive (fun f m => (classified f).mp (List.all_eq_true.mp h f m))
  · intro h
    cases h with
    | ordinary => rfl
    | @derive fs n all =>
      have ok : fs.all ghost = true :=
        List.all_eq_true.mpr fun f m => (classified f).mpr (all f m)
      change (if fs.all ghost then Except.ok (Part.marked n) else Except.error ()) = _
      rw [ite_eq_left ok]

-- spec: types.class.phantom
def stage := Stage.ofDecision check Valid checked

-- spec: types.class.phantom
theorem explicit (d : Decl) (p : Part) (ok : stage.check d = .ok p) :
    Phantom p ↔ d.request = true := by
  cases (stage.accepts ..).mp ok with
  | ordinary => exact by constructor <;> intro h <;> cases h
  | derive => exact ⟨fun _ => rfl,fun _ => .marked⟩

-- spec: types.class.phantom
theorem badField (h : f ∈ fs) (bad : ¬ Phantom f) :
    stage.check ⟨n,true,t,fs⟩ = .error () := by
  rw [Stage.errors]
  rintro ⟨p,ok⟩
  cases ok with | derive all => exact bad (all f h)

-- spec: types.class.phantom erase.phantom
theorem tag (fs : List Part) : stage.check ⟨n,true,true,fs⟩ = .error () := rfl

-- spec: types.class.phantom erase.phantom
theorem observable (encode : Bool → R) (test : R → Bool)
    (same : encode false = encode true) (reads : ∀ x, test (encode x) = x) : False := by
  have h := reads false
  rw [same,reads] at h
  cases h

-- spec: types.class.phantom erase.phantom mach.value.size
theorem packed (ok : Valid d (.marked n)) (layout : Part → Option RecordLayout.Field)
    (zero : ∀ p, Phantom p → ∀ f, layout p = some f → f.bytes = 0) :
    EmptyLayout.aggregate (d.fields.map layout) = EmptyLayout.empty := by
  rw [EmptyLayout.exactly,EmptyLayout.aggregate_zero]
  cases ok with
  | derive all =>
    intro f mem
    obtain ⟨p,m,eq⟩ := List.mem_map.mp mem
    exact zero p (all p m) f eq

end Reference.Validity.ElideClass
