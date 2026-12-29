import Reference.Validity.CallTree

/-! A measure reads an ordered list of argument positions. The same
function is applied to the caller and the actual callee. Evidence is
universal over invocations satisfying the facts at each call site. -/
namespace Reference.Validity.CallMeasure
open StructuralCalls Smaller CallTree Reference.Validity.Equivalence

-- spec: logic.fn.total logic.fn.total.prop
inductive Expression (V : Type) where
  | natural (eval : List V → Nat)
  | integer (eval : List V → Int)

-- spec: logic.fn.total logic.fn.total.prop
structure Measure (n : Nat) (V : Type) where
  reads : List (Fin n)
  expr : Expression V

variable {X V : Type} {n : Nat}

-- spec: logic.fn.total.prop
def Data : Parameter → Prop
  | .proof _ => False
  | _ => True

-- spec: logic.fn.total.prop
def allowed : Parameter → Bool
  | .proof _ => false
  | _ => true

-- spec: logic.fn.total.prop
def Independent (h : Header n) (m : Measure n V) :=
  ∀ i ∈ m.reads, Data (h.parameters i)

-- spec: logic.fn.total.prop
theorem independent (h : Header n) (m : Measure n V) :
    m.reads.all (fun i => allowed (h.parameters i)) = true ↔ Independent h m := by
  apply List.all_eq_true.trans
  have each (p : Parameter) : allowed p = true ↔ Data p := by cases p <;> simp [allowed,Data]
  simp only [Independent,each]

-- spec: logic.fn.total logic.fn.total.prop
def value (m : Measure n V) (arg : X → Fin n → V) (x : X) : Int :=
  match m.expr with
  | .natural f => f (m.reads.map (arg x))
  | .integer f => f (m.reads.map (arg x))

-- spec: logic.fn.total.prop
theorem ignores_proofs (h : Header n) (m : Measure n V) (ok : Independent h m)
    (arg : X → Fin n → V) (x y : X)
    (agree : ∀ i, Data (h.parameters i) → arg x i = arg y i) :
    value m arg x = value m arg y := by
  have eq : m.reads.map (arg x) = m.reads.map (arg y) :=
    List.map_congr_left (fun i mem => agree i (ok i mem))
  simp only [value,eq]

-- spec: logic.fn.total logic.fn.total.prop
def Drops (m : Measure n V) (arg : X → Fin n → V) (run : Invokes X) (site : Nat) :=
  ∀ x y, run site x y → value m arg y < value m arg x

-- spec: logic.fn.total logic.fn.total.prop
def Nonnegative (m : Measure n V) (arg : X → Fin n → V) (run : Invokes X) (site : Nat) :=
  ∀ x y, run site x y → 0 ≤ value m arg y

-- spec: logic.fn.total logic.fn.total.prop
structure Evidence (m : Measure n V) (arg : X → Fin n → V) (run : Invokes X) where
  drop : ∀ site, Body (Drops m arg run site)
  floor : ∀ site, Body (Nonnegative m arg run site)

-- spec: logic.fn.total logic.fn.total.prop
def signed : Expression V → Bool
  | .integer _ => true
  | .natural _ => false

-- spec: logic.fn.total logic.fn.total.prop
def present {P : Prop} : Body P → Bool
  | .proved _ => true
  | _ => false

-- spec: logic.fn.total logic.fn.total.prop
theorem present_iff {P : Prop} (e : Body P) : present e = true ↔ Supplies e := by
  cases e <;> constructor <;> intro h <;> first | constructor | cases h

variable {m : Measure n V} {arg : X → Fin n → V} {run : Invokes X}

-- spec: logic.fn.total logic.fn.total.prop
def Checked (ev : Evidence m arg run) (cs : List (Call n)) :=
  ∀ c ∈ cs, Supplies (ev.drop c.site) ∧ (signed m.expr = true → Supplies (ev.floor c.site))

-- spec: logic.fn.total logic.fn.total.prop
def check (ev : Evidence m arg run) (cs : List (Call n)) :=
  cs.all fun c => present (ev.drop c.site) && (!signed m.expr || present (ev.floor c.site))

-- spec: logic.fn.total logic.fn.total.prop
theorem checked (ev : Evidence m arg run) (cs : List (Call n)) :
    check ev cs = true ↔ Checked ev cs := by
  cases eq : signed m.expr <;> simp [check,Checked,List.all_eq_true,present_iff,eq]

-- spec: logic.fn.total logic.fn.total.prop
theorem lower (ev : Evidence m arg run) (cs : List (Call n)) (ok : Checked ev cs)
    (c : Call n) (mem : c ∈ cs) (x y : X) (step : run c.site x y) :
    0 ≤ value m arg y ∧ value m arg y < value m arg x := by
  obtain ⟨smaller,floor⟩ := ok c mem
  constructor
  · cases eq : m.expr with
    | natural f =>
      simp only [value,eq]
      exact Int.natCast_nonneg _
    | integer f =>
      have supplied := floor (by rw [eq]; rfl)
      cases eq' : ev.floor c.site with
      | proved h => exact h x y step
      | _ => rw [eq'] at supplied; cases supplied
  · cases eq' : ev.drop c.site with
    | proved h => exact h x y step
    | _ => rw [eq'] at smaller; cases smaller

-- spec: logic.fn.total logic.fn.total.prop
theorem founded (ev : Evidence m arg run) (cs : List (Call n)) (ok : Checked ev cs) :
    WellFounded (Next cs run) := by
  apply Subrelation.wf _ (InvImage.wf (fun x => (value m arg x).toNat) Nat.lt_wfRel.wf)
  rintro y x ⟨c,mem,step⟩
  obtain ⟨pos,lt⟩ := lower ev cs ok c mem x y step
  have xp := Int.le_trans pos (Int.le_of_lt lt)
  apply Int.ofNat_lt.mp
  rw [Int.toNat_of_nonneg pos,Int.toNat_of_nonneg xp]
  exact lt

end Reference.Validity.CallMeasure
