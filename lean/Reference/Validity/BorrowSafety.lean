import Reference.Validity.BorrowPaths

/-! Check the exception on the final argument list. Even two
different projections of one mutable owner overlap when they come
from different sides. Same-side slots have ordinary identities. -/
namespace Reference.Validity.BorrowSafety
open BorrowParts BorrowSearch BorrowSequence BorrowSource BorrowDispatch BorrowCall BorrowPaths

-- spec: perm.merged perm.tuple.parts
def Clash : Site → Site → Prop
  | .ordinary p,.ordinary q => p = q
  | .projection m i p,.projection n j q => m = n ∧ (i ≠ j ∨ p = q)
  | _,_ => False

-- spec: perm.merged perm.tuple.parts
def Reusable (a b : Need) :=
  (a.kind = .shared ∧ b.kind = .shared) ∨
    (a.entry = b.entry ∧ Opposite a.path b.path)

-- spec: perm.merged perm.tuple.parts
theorem reverse (h : Opposite p q) : Opposite q p := by
  induction h with
  | split ne => exact .split (Ne.symm ne)
  | descend _ ih => exact .descend ih

-- spec: perm.merged perm.tuple.parts
theorem reuse {bs : List Binding} (ok : bs.Pairwise (fun a b => Compatible b a))
    (hx : x ∈ bs) (hy : y ∈ bs) (ne : x.need ≠ y.need) (same : x.place = y.place) :
    Reusable x.need y.need := by
  induction ok with
  | nil => cases hx
  | cons first _ ih =>
    rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
    · cases ne (congrArg _ (hx.trans hy.symm))
    · subst x
      rcases first _ hy with no | both | yes
      · exact False.elim (no same.symm)
      · exact .inl ⟨both.2,both.1⟩
      · exact .inr ⟨yes.1.symm,reverse yes.2⟩
    · subst y
      exact (first _ hx).resolve_left (fun no => no same)
    · exact ih hx hy

-- spec: perm.merged perm.tuple.parts
theorem prior {P : A → B → Prop} (ok : Align P as bs) (mem : b ∈ bs) :
    ∃ a ∈ as, P a b := by
  induction ok with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨_,m,r⟩ := ih tail
      exact ⟨_,List.mem_cons_of_mem _ m,r⟩

-- spec: perm.merged perm.tuple.parts
theorem outside (ok : Align (Route c) slots ts) (h : (n,Origin.outside p) ∈ ts) :
    Binding.mk n p ∈ used slots := by
  induction ok with
  | nil => cases h
  | cons step _ ih =>
    cases step with
    | ordinary =>
      rcases List.mem_cons.mp h with e | tail
      · cases e; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih tail)
    | owner =>
      rcases List.mem_cons.mp h with e | tail
      · cases e
      · exact ih tail

-- spec: perm.merged perm.tuple.parts
def Originates (c : Context) (ts : List Ticket) (slots : List Slot) (n : Need) : Site → Prop
  | .ordinary p => Binding.mk n p ∈ used slots
  | .projection m i p =>
    (n,Origin.inside m) ∈ ts ∧ ∃ bs, Chosen c ts m n (i,bs) ∧ Binding.mk n p ∈ bs

-- spec: perm.merged perm.tuple.parts
theorem originates (r : Align (Route c) slots ts) (ok : Align (Emits c ts) ts xs)
    (mem : x ∈ xs) : Originates c ts slots x.1 x.2 := by
  obtain ⟨t,m,e⟩ := prior ok mem
  cases e with
  | outside => exact outside r m
  | @inside owner need a _ h read =>
    obtain ⟨pre,b,post,bs,_,eq,rfl⟩ := read
    refine ⟨m,_,h,?_⟩
    rw [bs,← eq]
    exact List.mem_append_right _ List.mem_cons_self

-- spec: perm.merged perm.tuple.parts
theorem safe (scan : Scans c.ordinary [] ns slots) (r : Align (Route c) slots ts)
    (ok : Align (Emits c ts) ts xs) (d : Distinct (xs.map Prod.fst)) :
    xs.Pairwise (fun x y => Clash x.2 y.2 → Reusable x.1 y.1) := by
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp d)
  intro x y hx hy paths conflict
  have diff : x.1 ≠ y.1 := by
    intro eq
    rw [eq] at paths
    exact paths.elim (fun h => h rfl) (fun h => different_paths h rfl)
  have a := originates r ok hx
  have b := originates r ok hy
  rcases x with ⟨x,p|⟨m,i,p⟩⟩ <;> rcases y with ⟨y,q|⟨n,j,q⟩⟩
  · exact reuse (coexist scan) a b diff conflict
  · cases conflict
  · cases conflict
  · obtain ⟨eq,clash⟩ := conflict
    subst n
    obtain ⟨mx,bs,ax,px⟩ := a
    obtain ⟨my,cs,ay,py⟩ := b
    by_cases h : BorrowGroup.bundle (BorrowGroup.demands ts m) x =
        BorrowGroup.bundle (BorrowGroup.demands ts m) y
    · have same : choose c ts m x = choose c ts m y := by rw [choose,choose,h]
      rw [(chosen ..).mpr ax,(chosen ..).mpr ay] at same
      cases Except.ok.inj same
      obtain ⟨_,_,first⟩ := ax
      exact reuse (received first).2.2 px py diff (clash.resolve_left (fun ne => ne rfl))
    · obtain ⟨same,_,_,arms⟩ := BorrowGroup.only_sides
        ((BorrowGroup.assigned ..).mpr mx) ((BorrowGroup.assigned ..).mpr my) h
      exact .inr ⟨same,(paths.resolve_left (fun ne => ne same)).resolve_left
        (fun apart => arms (disjoint_arm apart))⟩

-- spec: perm.merged perm.tuple.parts
theorem exclusive_call (ok : (call c).check (block i entries) = .ok xs) :
    xs.Pairwise (fun x y => Clash x.2 y.2 → Reusable x.1 y.1) := by
  obtain ⟨_,⟨_,scan,r⟩,e⟩ := (checked ..).mp ok
  apply safe scan r e
  rw [in_order ok]
  exact (block_order ..).1

end Reference.Validity.BorrowSafety
