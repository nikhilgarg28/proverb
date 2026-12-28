import Reference.Validity.MergedShape

/-! Every implicit loan in a scope built from declarations comes
from an actual path checked against all the written operands. The
invariant travels through arbitrarily many tuple and owner boundaries. -/
namespace Reference.Validity.MergedOrigin
open MergedScope MergedShape BorrowSearch BorrowSequence MergedSide

-- spec: perm.merged
def Sourced (e : Env) (b : Binding) :=
  ∃ h, e.id h.path = b.place ∧ available e b.need.kind h = true

-- spec: perm.merged
theorem scan_source (scan : Scans (shelf e s) before ns slots) (m : b ∈ used slots) :
    Sourced e b := by
  induction scan with
  | empty => cases m
  | later _ _ ih => exact ih m
  | found ok _ ih =>
    rcases List.mem_cons.mp m with rfl | tail
    · obtain ⟨⟨x,_,rfl,_,yes⟩,_⟩ := taken_part ok
      simp only [shelf,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
      obtain ⟨h,_,id,free⟩ := yes
      exact ⟨h,id,free⟩
    · exact ih tail

-- spec: perm.merged
def Traced (e : Env) (side : Side) :=
  ∀ ⦃ns bs⦄, side.solve.valid ns bs → ∀ b ∈ bs, Sourced e b

-- spec: perm.merged
def Ready (e : Env) (s : Scope) := ∀ ss ∈ s.owners, ∀ side ∈ ss, Traced e side

-- spec: perm.merged
theorem stacked (l : Ready e a) (r : Ready e b) : Ready e (overlay a b) := by
  intro ss m; exact (List.mem_append.mp m).elim (l ss) (r ss)

-- spec: perm.merged
theorem gathered (h : ∀ s ∈ xs, Ready e s) : Ready e (gather xs) := by
  intro ss m
  rw [MergedScope.collected] at m
  obtain ⟨s,ins,ok⟩ := List.mem_flatMap.mp m
  exact h s (List.mem_reverse.mp ins) ss ok

-- spec: perm.merged
theorem from_side (m : side ∈ sides (frame e s) i) (ok : Ready e s) : Traced e side := by
  unfold MergedSide.sides frame at m
  simp only at m
  cases h : s.owners[i]? with
  | none => rw [h] at m; cases m
  | some ss => rw [h] at m; exact ok ss (List.mem_of_getElem? h) side m

-- spec: perm.merged
theorem sourced (ready : Ready e s) (ok : MergedLookup.Valid (frame e s) ns bs)
    (m : b ∈ bs) : Sourced e b := by
  obtain ⟨ts,slots,scan,r,es,_⟩ := ok
  obtain ⟨_,mem,em⟩ := BorrowSafety.prior es m
  cases em with
  | outside => exact scan_source scan (BorrowSafety.outside r mem)
  | @inside owner need a x choice read =>
    obtain ⟨_,_,first⟩ := choice
    obtain ⟨⟨side,inList,hit⟩,_⟩ := received first
    have trace := from_side (List.mem_of_getElem? inList) ready
    obtain ⟨pre,y,post,eq,_,req,rfl⟩ := read
    apply trace hit
    rw [eq,← req]
    exact List.mem_append_right _ List.mem_cons_self

-- spec: perm.merged
theorem sealed_side (ok : Ready e s) : Traced e (sideOf e s) := by
  intro ns bs valid b mem
  have hit := (Stage.accepts ..).mpr valid
  cases h : s.owners with
  | nil =>
    have all := (plain _ _ h ..).mp hit
    apply scan_source all
    rw [retained]; exact mem
  | cons =>
    have ne : s.owners ≠ [] := by rw [h]; simp
    exact sourced ok ((nested _ _ ne ..).mp hit) mem

-- spec: perm.merged
def ReadyPiece (e : Env) (p : Piece) :=
  Ready e p.body ∧ ∀ s ∈ p.sides, Traced e s

-- spec: perm.merged
theorem single (ok : Ready e s) : ReadyPiece e (ordinary e s) := by
  refine ⟨ok,?_⟩
  intro x m; cases List.mem_singleton.mp m; exact sealed_side ok

-- spec: perm.merged
theorem formed (ok : Opens e k t f) (p : MergedPlace.Path) : ReadyPiece e (f p) := by
  induction ok generalizing p with
  | permission | nothing => apply single; intro _ m; cases m
  | tuple _ ih =>
    apply single; apply gathered
    intro s m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hx)
    rw [← eq]; exact (ih y hy _).1
  | shared _ _ _ l r => exact single (stacked (r _).1 (l _).1)
  | @exclusive a l b r _ _ _ left right =>
    have all : ∀ side ∈ (l (MergedPlace.child p .left)).sides ++
        (r (MergedPlace.child p .right)).sides, Traced e side := by
      intro side m
      exact (List.mem_append.mp m).elim ((left _).2 side) ((right _).2 side)
    refine ⟨?_,all⟩
    intro ss mem; cases List.mem_singleton.mp mem; exact all

-- spec: perm.merged perm.tuple.parts
theorem protected_call (ready : Ready e s) (hit : MergedLookup.solve (frame e s) ns = .ok bs)
    (m : b ∈ bs) :
    ∃ p, e.id p = b.place ∧ e.allowed b.need.kind p = true ∧
      ∀ a ∈ e.reserved, BorrowReserve.Free b.need.kind p a := by
  obtain ⟨h,eq,yes⟩ := sourced ready ((MergedLookup.solved ..).mp hit) m
  exact ⟨h.path,eq,((eligibility ..).mp yes).2⟩

end Reference.Validity.MergedOrigin
