import Reference.Validity.JoinState

/-! Infer each local's state from all incoming edges. A listed place
must belong to a whole local. Open records and unavailable locals do
not contribute equalities about old fields to the new block. -/
namespace Reference.Validity.JoinRows
open VersionPath JoinState ArrivalShape JoinJump

variable {S : Type}

-- spec: core.check.join core.check.loop
abbrev Row := Nat × Option Shape

-- spec: core.check.join core.check.loop
def classify (site : Site) (es : List (Edge S)) (x : Local) :=
  Prod.mk x.home <$> resolve site x.policy (es.map (atHome x.home))

-- spec: core.check.join core.check.loop
def Class (site : Site) (es : List (Edge S)) (x : Local) (r : Row) :=
  x.home = r.1 ∧ JoinState.Result site x.policy (es.map (atHome x.home)) r.2

-- spec: core.check.join core.check.loop
theorem classified (site : Site) (es : List (Edge S)) (x : Local) (r : Row) :
    classify site es x = .ok r ↔ Class site es x r := by
  rw [classify,map_ok,Class]; simp only [resolved]
  constructor
  · rintro ⟨_,h,rfl⟩; exact ⟨rfl,h⟩
  · rintro ⟨eq,h⟩; exact ⟨_,h,by rw [eq]⟩

-- spec: core.check.join core.check.loop
def present (rs : List Row) (p : Place) :=
  rs.all fun r => decide (r.1 ≠ p.home) || decide (r.2 = some .whole)

-- spec: core.check.join core.check.loop
def Present (rs : List Row) (p : Place) :=
  ∀ r ∈ rs, r.1 = p.home → r.2 = some .whole

-- spec: core.check.join core.check.loop
theorem whole (rs : List Row) (p : Place) : present rs p = true ↔ Present rs p := by
  simp only [present,Present,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  constructor
  · exact fun h g => h.elim (fun n => (n g).elim) id
  · intro h; by_cases m : r.1 = p.home
    · exact .inr (h m)
    · exact .inl m

-- spec: core.check.join core.check.loop
def compatible (rs : List Row) (p : Place) :=
  rs.all fun r => decide (r.1 ≠ p.home) ||
    match r.2 with
    | none | some .whole => true
    | _ => false

-- spec: core.check.join core.check.loop
def Compatible (rs : List Row) (p : Place) :=
  ∀ r ∈ rs, r.1 = p.home → ∀ s, r.2 = some s → s = .whole

-- spec: core.check.join core.check.loop
theorem fits (rs : List Row) (p : Place) :
    compatible rs p = true ↔ Compatible rs p := by
  simp only [compatible,Compatible,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  apply forall_congr'; rintro ⟨n,_|(_|_|_)⟩ <;> apply forall_congr' <;> intro _ <;>
    by_cases h : n = p.home <;> simp [h]

-- spec: core.check.join core.check.loop
def infer (site : Site) (xs : List Local) (sig : Signature) (es : List (Edge S)) :
    Except Unit (List Row) := do
  let rs ← xs.mapM (classify site es)
  if sig.listed.all (compatible rs) then .ok rs else .error ()

-- spec: core.check.join core.check.loop
def Inferred (site : Site) (xs : List Local) (sig : Signature) (es : List (Edge S))
    (rs : List Row) :=
  Each (Class site es) xs rs ∧ ∀ p ∈ sig.listed, Compatible rs p

-- spec: core.check.join core.check.loop
theorem inferred (site : Site) (xs : List Local) (sig : Signature) (es : List (Edge S))
    (rs : List Row) :
    infer site xs sig es = .ok rs ↔ Inferred site xs sig es rs := by
  have each := traverse _ _ xs (fun x _ => classified site es x)
  simp only [infer,bind_ok,each,guard_success,List.all_eq_true,fits,Except.ok.injEq,Inferred]
  constructor
  · rintro ⟨_,a,b,rfl⟩; exact ⟨a,b⟩
  · rintro ⟨a,b⟩; exact ⟨_,a,b,rfl⟩

-- spec: core.check.join core.check.loop
def stage (site : Site) (xs : List Local) (sig : Signature) :
    Stage (List (Edge S)) (List Row) Unit :=
  Stage.ofDecision (infer site xs sig) (Inferred site xs sig) (inferred site xs sig)

-- spec: core.check.join core.check.loop
theorem no_content {S : Type} {p : Place} {es : List (Edge S)} (h : Inferred site xs sig es rs) (m : (p.home,some Shape.moved) ∈ rs) :
    p ∉ sig.listed :=
  fun g => Shape.noConfusion (h.2 p g _ m rfl _ rfl)

-- spec: core.check.join core.check.loop
theorem labeled {S : Type} {es : List (Edge S)} (h : Each (Class site es) xs rs) :
    rs.map Prod.fst = xs.map Local.home := by
  induction h with
  | nil => rfl
  | cons c _ ih => rw [List.map_cons,List.map_cons,c.1,ih]

-- spec: core.check.join core.check.loop
def scope (frame : Frame) (rs : List Row) : Frame :=
  {frame with fields := frame.fields.filter (present rs)}

-- spec: core.check.join core.check.loop
theorem remaining (f : Frame) (rs : List Row) (p : Place) :
    p ∈ (scope f rs).fields ↔ p ∈ f.fields ∧ Present rs p := by
  rw [scope,List.mem_filter,whole]

end Reference.Validity.JoinRows
