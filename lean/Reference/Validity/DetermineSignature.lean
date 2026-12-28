import Reference.Validity.DetermineSubstitute

/-! The instantiated blocks are an ordered pair. Exactly the parameters
mentioned in either block must have a consistent reading. A different
proof of an index equality cannot change either output. -/
namespace Reference.Validity.DetermineSignature
open DetermineInputs DetermineAgreement DetermineTree DetermineSubstitute

-- spec: fn.contract.determined fn.contract.determined.gives
structure Output where
  needs : List Input
  gives : List Input

variable (proof : Holes) (c : Call)

-- spec: fn.contract.determined fn.contract.determined.gives
def Valid (out : Output) :=
  Each (Applies proof c) (c.needs.map DetermineInputs.shape) out.needs ∧
  Each (Applies proof c) c.gives out.gives

-- spec: fn.contract.determined fn.contract.determined.gives
def run : Except Unit Output := do
  let a ← (c.needs.map DetermineInputs.shape).mapM (fill proof c)
  let b ← c.gives.mapM (fill proof c)
  return ⟨a,b⟩

-- spec: fn.contract.determined fn.contract.determined.gives
theorem ran (out : Output) : run proof c = .ok out ↔ Valid proof c out := by
  have rows (ts : List (Term Key)) (us : List Input) :
      ts.mapM (fill proof c) = .ok us ↔ Each (Applies proof c) ts us :=
    traverse _ _ _ (fun t _ => filled proof c t) _
  cases out
  simp only [run,bind_ok,rows,pure,Except.pure,Except.ok.injEq,Output.mk.injEq,Valid]
  constructor
  · rintro ⟨_,a,_,b,rfl,rfl⟩; exact ⟨a,b⟩
  · exact fun ⟨a,b⟩ => ⟨_,a,_,b,rfl,rfl⟩

-- spec: fn.contract.determined fn.contract.determined.gives
def stage := Stage.ofDecision (run proof) (Valid proof) (ran proof)

-- spec: fn.contract.determined fn.contract.determined.gives
theorem covers (ts : List (Term Key)) :
    (∃ us, Each (Applies proof c) ts us) ↔
      ∀ p ∈ ts.flatMap params, ∃ v, Chosen proof c p v := by
  induction ts with
  | nil => exact ⟨(fun _ _ m => nomatch m), fun _ => ⟨_,.nil⟩⟩
  | cons t ts ih =>
    rw [List.flatMap_cons,List.forall_mem_append,← exists_iff,← ih]
    constructor
    · rintro ⟨_,h⟩
      cases h with
      | cons a b => exact ⟨⟨_,a⟩,⟨_,b⟩⟩
    · rintro ⟨⟨_,a⟩,⟨_,b⟩⟩; exact ⟨_,.cons a b⟩

-- spec: fn.contract.determined fn.contract.determined.gives
theorem possible :
    (∃ out, Valid proof c out) ↔ ∀ p ∈ relevant c, ∃ v, Chosen proof c p v := by
  rw [relevant,List.flatMap_append,List.forall_mem_append,← covers,← covers]
  exact ⟨fun ⟨_,a,b⟩ => ⟨⟨_,a⟩,⟨_,b⟩⟩,fun ⟨⟨x,a⟩,⟨y,b⟩⟩ => ⟨⟨x,y⟩,a,b⟩⟩

-- spec: fn.contract.determined fn.contract.determined.gives
theorem missing {p : Key} (m : p ∈ relevant c) (e : Explicit c p)
    (h : c.written p = none) (xs : fromHash c p = []) (d : c.fallback p = none) :
    (stage proof).check c = .error () := by
  rw [Stage.errors]
  intro ok
  obtain ⟨v,hv⟩ := (possible proof c).mp ok p m
  exact (DetermineAgreement.stage proof c).exclusive hv
    ((Stage.errors ..).mp (DetermineChoice.absent proof e h xs d))

variable {proof c} {other : Holes} {ts : List (Term Key)} {xs ys : List Input}

-- spec: fn.contract.determined fn.contract.determined.gives
theorem fixed_rows (h : Each (Applies proof c) ts xs) (j : Each (Applies other c) ts ys) :
    xs = ys := by
  induction h generalizing ys with
  | nil => cases j; rfl
  | cons x _ ih =>
    cases j with
    | cons y z => rw [DetermineSubstitute.unique x y,ih z]

-- spec: fn.contract.determined fn.contract.determined.gives
theorem unique {a b : Output} (h : Valid proof c a) (k : Valid other c b) :
    a = b := by
  cases a; cases b
  rw [Output.mk.injEq]
  exact ⟨fixed_rows h.1 k.1,fixed_rows h.2 k.2⟩

-- spec: fn.contract.determined fn.contract.determined.gives
theorem used (h : Each (Applies proof c) ts xs) :
    ∀ pair ∈ xs.flatMap params, Chosen proof c pair.1 pair.2 := by
  induction h with
  | nil => exact fun _ m => nomatch m
  | cons x _ ih => exact List.forall_mem_append.mpr ⟨bound x,ih⟩

-- spec: fn.contract.determined fn.contract.determined.gives
theorem across_blocks {out : Output} (ok : Valid proof c out)
    (a : (p,v) ∈ out.needs.flatMap params)
    (b : (p,w) ∈ out.gives.flatMap params) : v = w :=
  same (used ok.1 _ a) (used ok.2 _ b)

end Reference.Validity.DetermineSignature
