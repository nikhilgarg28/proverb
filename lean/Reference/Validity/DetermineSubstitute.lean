import Reference.Validity.DetermineChoice

/-! Specialization traverses every occurrence, including occurrences
which supplied no candidates. Keep the resolved parameter identity with
its replacement to make agreement across positions observable. -/
namespace Reference.Validity.DetermineSubstitute
open DetermineTree DetermineInputs DetermineAgreement

variable (proof : Holes) (c : Call)

-- spec: fn.contract.determined fn.contract.determined.gives
inductive Applies : Term Key → Input → Prop where
  | fixed : Applies (.fixed i) (.fixed i)
  | ref : Applies (.ref r) (.ref r)
  | generic : Chosen proof c p v → Applies (.generic p) (.generic (p,v))
  | app : Applies a x → Applies b y → Applies (.app a b) (.app x y)
  | hidden : Applies a x → Applies (.hidden k a) (.hidden k x)

-- spec: fn.contract.determined fn.contract.determined.gives
def fill : Term Key → Except Unit Input
  | .fixed i => .ok (.fixed i)
  | .ref r => .ok (.ref r)
  | .generic p => (fun v => Term.generic (p,v)) <$> choose proof c p
  | .app a b => do return .app (← fill a) (← fill b)
  | .hidden k a => Term.hidden k <$> fill a

-- spec: fn.contract.determined fn.contract.determined.gives
theorem filled (t : Term Key) (x : Input) :
    fill proof c t = .ok x ↔ Applies proof c t x := by
  constructor
  · induction t generalizing x with
    | fixed | ref => intro e; cases e; constructor
    | generic =>
      rw [fill,map_ok]
      rintro ⟨v,h,rfl⟩; exact .generic ((chosen ..).mp h)
    | app a b l r =>
      rw [fill,bind_ok]
      rintro ⟨y,h,eq⟩
      rw [bind_ok] at eq
      obtain ⟨_,j,last⟩ := eq
      cases last; exact .app (l _ h) (r _ j)
    | hidden k a ih =>
      rw [fill,map_ok]; rintro ⟨_,e,rfl⟩; exact .hidden (ih _ e)
  · intro h
    induction h with
    | fixed | ref => rfl
    | generic h => rw [fill,(chosen ..).mpr h]; rfl
    | app _ _ l r => rw [fill,l,r]; rfl
    | hidden _ h => rw [fill,h]; rfl

-- spec: fn.contract.determined fn.contract.determined.gives
def stage := Stage.ofDecision (fill proof c) (Applies proof c) (filled proof c)

variable {proof c} {a : Term Key} {x y : Input}

-- spec: fn.contract.determined fn.contract.determined.gives
theorem shape (h : Applies proof c a x) : map Prod.fst x = a := by
  induction h <;> simp_all only [map]

-- spec: fn.contract.determined fn.contract.determined.gives
theorem references (h : Applies proof c a x) : refs x = refs a := by
  rw [← names Prod.fst x,shape h]

-- spec: fn.contract.determined fn.contract.determined.gives
theorem bound (h : Applies proof c a x) :
    ∀ pair ∈ params x, Chosen proof c pair.1 pair.2 := by
  induction h with
  | generic h =>
    intro p m; cases List.mem_singleton.mp m; exact h
  | app _ _ l r => exact List.forall_mem_append.mpr ⟨l,r⟩
  | hidden _ ih => exact ih
  | fixed | ref => simp [params]

-- spec: fn.contract.determined fn.contract.determined.gives
theorem exists_iff (proof : Holes) (c : Call) (t : Term Key) :
    (∃ x, Applies proof c t x) ↔ ∀ p ∈ params t, ∃ v, Chosen proof c p v := by
  constructor
  · rintro ⟨x,h⟩ p m
    rw [← shape h, positions] at m
    obtain ⟨⟨_,v⟩,inside,rfl⟩ := List.mem_map.mp m
    exact ⟨v,bound h _ inside⟩
  · induction t with
    | fixed => exact fun _ => ⟨_,.fixed⟩
    | ref => exact fun _ => ⟨_,.ref⟩
    | generic p =>
      intro all; obtain ⟨_,h⟩ := all p (.head _)
      exact ⟨_,.generic h⟩
    | app a b l r =>
      rw [params,List.forall_mem_append]
      rintro ⟨x,y⟩
      obtain ⟨_,h⟩ := l x
      obtain ⟨_,k⟩ := r y
      exact ⟨_,.app h k⟩
    | hidden _ _ ih =>
      intro all; obtain ⟨_,h⟩ := ih all
      exact ⟨_,.hidden h⟩

-- spec: fn.contract.determined fn.contract.determined.gives
theorem unique {other : Holes} (h : Applies proof c a x)
    (k : Applies other c a y) : x = y := by
  induction h generalizing y with
  | fixed | ref => cases k; rfl
  | generic h =>
    cases k with
    | generic j => cases same h j; rfl
  | app _ _ l r =>
    cases k with
    | app i j => rw [l i,r j]
  | hidden _ ih =>
    cases k with
    | hidden h => rw [ih h]

end Reference.Validity.DetermineSubstitute
