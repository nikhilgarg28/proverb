import Reference.Validity.CaptureSearch

/-! Resolve all deferred requests together. In particular two entries
using one mutable Merged owner do not each get to choose a side. -/
namespace Reference.Validity.CaptureSolve
open BorrowParts BorrowSearch BorrowSource MergedSide MergedLookup
open CaptureSearch (World Chooses)

variable (w : World) (moves : Need → Bool)

-- spec: fn.capture.by-type fn.contract.find.choice perm.merged
def Valid (ns : List Need) (bs : List Binding) :=
  ∃ xs ts, Chooses w moves [] ns xs ∧ Align (Route (source w.frame)) xs ts ∧
    Align (Emits w.frame ts) ts bs ∧ bs.Pairwise (fun a b => Compatible b a)

-- spec: fn.capture.by-type fn.contract.find.choice perm.merged
def solve (ns : List Need) : Except Unit (List Binding) := do
  let xs ← CaptureSearch.choose w moves [] ns
  let ts ← xs.mapM (route (source w.frame))
  let bs ← ts.mapM (emit w.frame ts)
  if coherent bs then .ok bs else .error ()

-- spec: fn.capture.by-type fn.contract.find.choice perm.merged
theorem solved (ns : List Need) (bs : List Binding) :
    solve w moves ns = .ok bs ↔ Valid w moves ns bs := by
  simp only [solve,bind_ok,CaptureSearch.chosen,aligned (routed _),
    aligned (emitted _ _),guard_success,compatible,Except.ok.injEq]
  constructor
  · rintro ⟨_,h,_,g,_,a,p,rfl⟩; exact ⟨_,_,h,g,a,p⟩
  · rintro ⟨_,_,h,g,a,p⟩; exact ⟨_,h,_,g,_,a,p,rfl⟩

-- spec: fn.capture.by-type fn.contract.find.choice
def stage := Stage.ofDecision (solve w moves) (Valid w moves) (solved w moves)

-- spec: fn.capture.by-type fn.contract.find.choice perm.merged
theorem borrowing (ns : List Need) (bs : List Binding) :
    Valid w (fun _ => false) ns bs ↔ MergedLookup.Valid w.frame ns bs := by
  simp only [Valid,CaptureSearch.ordinary,MergedLookup.Valid]
  constructor <;> rintro ⟨_,_,h,g⟩ <;> exact ⟨_,_,h,g⟩

-- spec: fn.capture.by-type fn.contract.find.choice perm.merged
theorem same_result (ns : List Need) :
    solve w (fun _ => false) ns = MergedLookup.solve w.frame ns := by
  have h (bs : List Binding) := (solved w (fun _ => false) ns bs).trans
    ((borrowing w ns bs).trans (MergedLookup.solved ..).symm)
  cases x : solve w (fun _ => false) ns with
  | ok bs => exact ((h bs).mp x).symm
  | error e =>
    cases y : MergedLookup.solve w.frame ns with
    | ok bs => cases x.symm.trans ((h bs).mpr y)
    | error => rfl

-- spec: fn.capture.by-type perm.tuple.parts
theorem ordered {w : World} {moves : Need → Bool} (h : Valid w moves ns bs) :
    bs.map Binding.need = ns := by
  obtain ⟨xs,ts,a,b,c,_⟩ := h
  have fst : xs.map Prod.fst = ts.map Prod.fst :=
    preserves (by intro _ _ r; cases r <;> rfl) b
  have snd : ts.map Prod.fst = bs.map Binding.need :=
    preserves (by intro _ _ r; cases r <;> rfl) c
  exact snd.symm.trans (fst.symm.trans (CaptureSearch.ordered _ _ a))

-- spec: fn.capture.by-type perm.tuple.parts perm.merged
theorem exclusive {w : World} {moves : Need → Bool} (h : Valid w moves ns bs)
    (a : x ∈ bs) (b : y ∈ bs) (distinct : x.need ≠ y.need) (same : x.place = y.place)
    (write : x.need.kind = .exclusive) :
    x.need.entry = y.need.entry ∧ Opposite x.need.path y.need.path := by
  obtain ⟨_,_,_,_,_,p⟩ := h
  rcases BorrowSafety.reuse p a b distinct same with shared | exception
  · cases write.symm.trans shared.1
  · exact exception

end Reference.Validity.CaptureSolve
