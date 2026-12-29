import Reference.Validity.ImplicitPack

/-! A plan lists obligation sites in declaration order. A plain site
documents an initialized field with no runtime work. A supplied whole
value counts as one call. Its fields become separate sites only when
already open. There is no constructor to abandon a linear value. -/
namespace Reference.Validity.FieldCleanup
open ScopeEnd FieldVisits ImplicitPack

variable {V : Type}

-- spec: values.open.owned values.drop.fields-out values.drop.call
inductive Site (V : Type) where
  | plain (value : V)
  | supplied (value : V)
  | own (value : V)

-- spec: values.open.owned values.drop.fields-out values.drop.call
inductive Plan : Tree V → List (Site V) → Prop where
  | moved : Plan .moved []
  | trivial : Plan (.whole .plain v) [.plain v]
  | supplied : Plan (.whole .supplied v) [.supplied v]
  | written : Plan (.whole .own v) [.own v]
  | close : (∀ k, p ≠ some (.linear,k)) → Built (.opened .own p b fs) v →
      Plan (.opened .own p b fs) [.own v]
  | fields {ps : List (Tree V × List (Site V))} :
      d ≠ .own → (∀ k, p ≠ some (.linear,k)) →
      (∀ q ∈ ps, Plan q.1 q.2) →
      Plan (.opened d p b (ps.map Prod.fst)) (ps.flatMap Prod.snd)

-- spec: values.open.owned values.drop.fields-out values.drop.call
def plan : Tree V → Option (List (Site V))
  | .moved => some []
  | .whole .linear _ => none
  | .whole .plain v => some [.plain v]
  | .whole .supplied v => some [.supplied v]
  | .whole .own v => some [.own v]
  | .opened d p b fs =>
    if free p then
      if d = .own then (pack (.opened d p b fs)).map (fun v => [.own v])
      else (gather (fs.map plan)).map List.flatten
    else none

-- spec: values.open.owned values.drop.fields-out values.drop.call
theorem planned (t : Tree V) (xs : List (Site V)) :
    plan t = some xs ↔ Plan t xs := by
  induction t using Tree.rec (motive_2 := fun fs =>
      ∀ f ∈ fs, ∀ ys, plan f = some ys ↔ Plan f ys) generalizing xs with
  | nil _ h => cases h
  | cons f fs hf hs a h =>
    rcases List.mem_cons.mp h with rfl | h
    · exact hf _
    · exact hs _ h _
  | moved =>
    rw [plan]
    exact ⟨fun h => Option.some.inj h ▸ Plan.moved, by intro h; cases h; rfl⟩
  | whole d v =>
    cases d <;> rw [plan] <;> constructor
    · rintro h; cases h; exact .trivial
    · intro h; cases h; rfl
    · rintro h; cases h; exact .supplied
    · intro h; cases h; rfl
    · rintro h; cases h; exact .written
    · intro h; cases h; rfl
    · intro h; cases h
    · intro h; cases h
  | opened d p b fs ih =>
    rw [plan]
    constructor
    · split
      · rename_i free
        have cleared := (no_ticket p).mp free
        split
        · rename_i own
          subst d
          rintro h
          obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
          exact .close cleared ((built ..).mp hv)
        · rename_i no
          rintro h
          obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨ps,rfl,rfl,hp⟩ := (mapped plan fs Plan ih ys).mp hy
          rw [← List.flatMap_def]
          exact .fields no cleared hp
      · intro h; cases h
    · intro h
      cases h with
      | close hp hv =>
        rw [ite_eq_left ((no_ticket _).mpr hp),ite_eq_left rfl,(built ..).mpr hv]
        rfl
      | fields hd hp hps =>
        have hg := (mapped plan _ Plan ih _).mpr ⟨_,rfl,rfl,hps⟩
        rw [ite_eq_left ((no_ticket _).mpr hp),ite_eq_right hd,hg,List.flatMap_def]
        rfl

-- spec: values.open.owned values.drop.fields-out
def prepare (t : Tree V) : Except Unit (List (Site V)) :=
  match plan t with
  | none => .error ()
  | some xs => .ok xs

-- spec: values.open.owned values.drop.fields-out
theorem prepared (t : Tree V) (xs : List (Site V)) :
    prepare t = .ok xs ↔ Plan t xs := by
  rw [← planned]
  unfold prepare
  cases plan t <;> simp

-- spec: values.open.owned values.drop.fields-out
def stage (V : Type) : Stage (Tree V) (List (Site V)) Unit :=
  Stage.ofDecision prepare Plan prepared

-- spec: values.open.owned values.open.close
theorem needs_whole {fs : List (Tree V)}
    (ok : Plan (.opened .own p b fs) xs) :
    ∃ v, xs = [.own v] ∧ Closes ⟨.drop,.opened .own p b fs⟩ (.drop,.whole .own v) := by
  cases ok with
  | close _ hv => exact ⟨_,rfl,_,hv,rfl⟩
  | fields impossible => exact False.elim (impossible rfl)

-- spec: values.open.owned values.open.close
theorem restored_drop {fs : List (Tree V)} (no : ∀ k, p ≠ some (.linear,k)) :
    (∃ xs, Plan (.opened .own p b fs) xs) ↔ ¬ Inside .moved (.opened .own p b fs) := by
  rw [← initialized]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨_,_,v,hv,_⟩ := needs_whole h
    exact ⟨v,hv⟩
  · rintro ⟨v,h⟩
    exact ⟨_,.close no h⟩

end Reference.Validity.FieldCleanup
