import Reference.Validity.BundleBorrow

/-! Once a direct call returns, its arguments are whole. A containing dependent record may still be open. The separate whole-use check reads the current fields after any intervening repairs. -/
namespace Reference.Validity.BundleEnd
open BundleShape BundleBorrow RestFrame RestLaw RestRelease
open LoanErase YieldBase TupleValues

variable (e : Env) (m : Loan) (t : Tree)

-- spec: values.place.tuple
def cut : Cut Value := ⟨frame e m t,[]⟩

-- spec: values.place.tuple
def lend (types : Types Value) (xs : LoanShape.Rows) (s : LoanShape.Source) :
    Stage (Request Value) (Store Value) Unit :=
  let p := BundleBorrow.stage e m xs
  Stage.ofDecision
    (fun req => (p.check s).mapError (fun _ => ()) >>= fun u =>
      ((RestRelease.stage types (cut e m u)).check req).mapError (fun _ => ()))
    (fun req vs => ∃ u, Lends e m xs s u ∧ Releases types (cut e m u) req vs)
    (by
      intro req vs
      simp only [← accepted,← released]
      unfold p
      cases (BundleBorrow.stage e m xs).check s with
      | error => simp [bind_ok,Except.mapError]
      | ok u =>
        simp [bind_ok,Except.mapError]
        cases (RestRelease.stage types (cut e m u)).check req <;> simp)

-- spec: values.place.tuple
theorem boundary (types : Types Value) (xs : LoanShape.Rows) (s : LoanShape.Source)
    (req : Request Value) (vs : Store Value) :
    (lend e m types xs s).check req = .ok vs ↔
      Lends e m xs s (original s) ∧ Releases types (cut e m (original s)) req vs := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨u,h,b⟩; rw [← h.2.2.2]; exact ⟨h,b⟩
  · exact fun h => ⟨_,h⟩

-- spec: values.place.tuple
theorem returned (endAt : Releases types (cut e m t) req vs)
    {i : Nat} (part : (leaves t)[i]? = some key) :
    ∃ v, vs[i]? = some ((e.binding key).home,v) ∧ (m = .shared → v = e.reads.atCall key) := by
  have pos : (frame e m t)[i]? = some
      (Part.mk (e.binding key).home (some m) (e.reads.atCall key)) := by
    rw [frame,List.getElem?_map,part]; rfl
  obtain ⟨v,h,r⟩ := location endAt.2.2.1.1 pos
  exact ⟨v,h,fun eq => r (by rw [eq]; intro bad; cases bad)⟩

-- spec: values.place.tuple
theorem writeback (endAt : Releases types (cut e .exclusive t) req vs) :
    req.endings = vs.map (fun p => (p.1,some p.2)) := by
  rw [← endAt.2.2.2]
  have ok : Fits (frame e .exclusive t) vs := endAt.2.2.1.1
  change receipts (frame e .exclusive t) vs = _
  clear endAt
  unfold frame at *
  generalize leaves t = ids at *
  induction ids generalizing vs with
  | nil => cases ok; rfl
  | cons i ids ih =>
    cases ok with
    | fixed n => exact (n rfl).elim
    | write yes h =>
      rw [List.map_cons,current yes,List.map_cons,ih h]

-- spec: values.place.tuple
def RestoredAll (ps : List (Parent Value)) (store : Store Value) :=
  ∀ p ∈ ps, Restored p store

-- spec: values.place.tuple
def resume (ps : List (Parent Value)) (verify : Stage (Store Value) Unit Unit)
    (checks : ∀ xs, verify.valid xs () ↔ RestoredAll ps xs) : Stage (Store Value) (Store Value) Unit :=
  Stage.ofDecision (fun xs => (verify.check xs).map (fun _ => xs))
    (fun xs ys => RestoredAll ps xs ∧ xs = ys)
    (by
      intro xs ys
      rw [← checks,← Stage.accepts]
      cases verify.check xs <;> simp [Except.map])

-- spec: values.place.tuple
theorem unavailable (ps : List (Parent Value)) (verify : Stage (Store Value) Unit Unit)
    (checks : ∀ xs, verify.valid xs () ↔ RestoredAll ps xs)
    (mem : p ∈ ps) (bad : ¬ Restored p store) :
    (resume ps verify checks).check store = .error () := by
  rw [Stage.errors]; rintro ⟨_,a,_⟩; exact bad (a p mem)

end Reference.Validity.BundleEnd
