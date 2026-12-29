import Reference.Validity.RestateTerm

/-! Compare the published bindings in lockstep. Use each preceding
position at its implementation spelling when checking a later opening.
Keep the expansion itself, never a local opening receipt, in the goal. -/
namespace Reference.Validity.RestateFields
open RestateAccess SignatureCall RestateTerm

-- spec: gen.trait.contract.restate gen.trait.contract
inductive Fits (c : Catalog) : Frame → List Binding → List Binding → Prop where
  | nil : Fits c f [] []
  | cons : x.position = y.position → Writes c f x.type y.type →
      Fits c (SignatureFields.next f y) xs ys → Fits c f (x :: xs) (y :: ys)

-- spec: gen.trait.contract.restate gen.trait.contract
def check (c : Catalog) (f : Frame) : List Binding → List Binding → Except Unit (List Binding)
  | [], [] => .ok []
  | x :: xs, y :: ys =>
    if x.position = y.position then
      RestateTerm.compare c f x.type y.type >>= fun e =>
        List.cons ⟨x.position,e⟩ <$> check c (SignatureFields.next f y) xs ys
    else .error ()
  | _, _ => .error ()

-- spec: gen.trait.contract.restate gen.trait.contract
theorem checked (c : Catalog) (f : Frame) (xs ys out : List Binding) :
    check c f xs ys = .ok out ↔ Fits c f xs ys ∧ ys = out := by
  constructor
  · induction xs generalizing f ys out with
    | nil =>
      cases ys with
      | nil => exact fun h => ⟨.nil,Except.ok.inj h⟩
      | cons => intro h; contradiction
    | cons x xs ih =>
      cases ys with
      | nil => intro h; contradiction
      | cons y ys =>
        simp only [check,guard_success,bind_ok,compared,map_ok]
        rintro ⟨eq,_,⟨v,rfl⟩,_,h,rfl⟩
        obtain ⟨tail,rfl⟩ := ih _ _ _ h
        exact ⟨.cons eq v tail,by rw [eq]⟩
  · rintro ⟨ok,rfl⟩
    induction ok with
    | nil => rfl
    | cons eq v _ ih =>
      rw [check,ite_eq_left eq,(compared ..).mpr ⟨v,rfl⟩,ih,eq]
      rfl

-- spec: gen.trait.contract.restate gen.trait.contract
def stage (c : Catalog) (f : Frame) (xs : List Binding) : Stage (List Binding) (List Binding) Unit :=
  Stage.ofDecision (check c f xs) (fun ys out => Fits c f xs ys ∧ ys = out) (checked c f xs)

-- spec: gen.trait.contract.restate gen.trait.contract
theorem exact (c : Catalog) (f : Frame) (xs : List Binding) :
    check c f xs xs = .ok xs := by
  apply (checked ..).mpr
  refine ⟨?_,rfl⟩
  induction xs generalizing f with
  | nil => exact .nil
  | cons x _ ih => exact .cons rfl ((generated ..).mp (unchanged c f x.type)) (ih _)

-- spec: gen.trait.contract.restate gen.trait.contract
theorem positions (c : Catalog) (f : Frame) (xs ys out : List Binding)
    (ok : check c f xs ys = .ok out) :
    xs.map Binding.position = out.map Binding.position ∧ out = ys := by
  obtain ⟨h,rfl⟩ := (checked ..).mp ok
  refine ⟨?_,rfl⟩
  clear ok
  induction h with
  | nil => rfl
  | cons atPos _ _ ih => simp only [List.map_cons,atPos,ih]

-- spec: gen.trait.contract.restate gen.trait.contract
theorem denied (c : Catalog) (f : Frame) (xs ys : List Binding) :
    check c f xs ys = .error () ↔ ¬ Fits c f xs ys := by
  have same := (checked c f xs ys ys).trans (and_iff_left rfl)
  cases h : check c f xs ys with
  | error e => cases e; simp [← same,h]
  | ok out =>
    have yes := ((checked ..).mp h).1
    simp [yes]

end Reference.Validity.RestateFields
