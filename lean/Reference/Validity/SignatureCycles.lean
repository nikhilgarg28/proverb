import Reference.Validity.SignatureOrder

/-! Select one offending occurrence. There can be several, but the
existence of an order is independent of the diagnostic priority.
The check returns its original input, not a chosen checking order. -/
namespace Reference.Validity.SignatureCycles
open SignatureOrder ProofInputs

-- spec: logic.unfold.signature logic.unfold.application
def Closes (ds : List Link) : Link → Prop
  | .read .. => False
  | .opens a _ k => Path ds (.logical k) a

-- spec: logic.unfold.signature logic.unfold.application
def closes (ds : List Link) : Link → Bool
  | .read .. => false
  | .opens a _ k => reaches ds (.logical k) a

-- spec: logic.unfold.signature logic.unfold.application
theorem closes_iff (ds : List Link) (e : Link) : closes ds e = true ↔ Closes ds e := by
  cases e <;> simp [closes,Closes,reached]

-- spec: logic.unfold.signature
def First (ds : List Link) (e : Link) :=
  Closes ds e ∧ ∃ before after, ds = before ++ e :: after ∧ ∀ x ∈ before, ¬ Closes ds x

-- spec: logic.unfold.signature
theorem clear (ds : List Link) :
    ds.find? (closes ds) = none ↔ ∃ r, Order ds r := by
  simp only [List.find?_eq_none,closes_iff,feasible]
  constructor
  · rintro none site ⟨a,k,mem,p⟩
    exact none _ mem p
  · intro none e mem
    cases e with
    | read => exact id
    | opens a loc k => exact fun hit => none loc ⟨a,k,mem,hit⟩

-- spec: logic.unfold.signature
theorem first (ds : List Link) (e : Link) :
    ds.find? (closes ds) = some e ↔ First ds e := by
  simp only [First,List.find?_eq_some_iff_append,Bool.not_eq_true',
    ← Bool.not_eq_true,closes_iff]

-- spec: logic.unfold.signature
def inspect (ds : List Link) : Except Link (List Link) :=
  match ds.find? (closes ds) with
  | some e => .error e
  | none => .ok ds

-- spec: logic.unfold.signature
theorem accepted (ds out : List Link) :
    inspect ds = .ok out ↔ (∃ r, Order ds r) ∧ ds = out := by
  rw [← clear,inspect]
  cases ds.find? (closes ds) <;> simp

-- spec: logic.unfold.signature
theorem rejected (ds : List Link) (e : Link) :
    inspect ds = .error e ↔ First ds e := by
  rw [← first,inspect]
  cases ds.find? (closes ds) <;> simp

-- spec: logic.unfold.signature
def stage : Stage (List Link) (List Link) Link :=
  ⟨fun ds out => (∃ r, Order ds r) ∧ ds = out,First,inspect,accepted,rejected⟩

-- spec: logic.unfold.signature logic.unfold.application
theorem located (ds : List Link) (e : Link) (fail : inspect ds = .error e) :
    ∃ a loc k, e = .opens a loc k ∧ e ∈ ds ∧ Path ds (.logical k) a ∧ ¬ ∃ r, Order ds r := by
  obtain ⟨cl,before,after,eq,_⟩ := (rejected ..).mp fail
  have mem : e ∈ ds := eq ▸ List.mem_append_right _ (.head _)
  cases e with
  | read => exact False.elim cl
  | opens a loc k => exact ⟨a,loc,k,rfl,mem,cl,obstructs ds loc ⟨a,k,mem,cl⟩⟩

-- spec: logic.unfold.signature logic.unfold.application
theorem self (ds : List Link) (k loc : Nat)
    (loop : Link.opens (.logical k) loc k ∈ ds) : ¬ ∃ r, Order ds r :=
  obstructs ds loc ⟨_,_,loop,.refl⟩

-- spec: logic.unfold.signature
theorem ordinary (ds : List Link) (calls : ∀ e ∈ ds, ∃ log b k, e = .read log b k) :
    inspect ds = .ok ds := by
  have clear : ds.find? (closes ds) = none := by
    apply List.find?_eq_none.mpr
    intro e mem
    obtain ⟨_,_,_,rfl⟩ := calls e mem
    exact Bool.false_ne_true
  rw [inspect,clear]

end Reference.Validity.SignatureCycles
