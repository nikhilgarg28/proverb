import Reference.Validity.MergedScope

/-! Build the body scope from a normalized entry. Tuple components
introduce their own permissions. Only consecutive Merged edges
contribute multiple alternatives to a single owner. -/
namespace Reference.Validity.MergedShape
open MergedScope PermissionType
open MergedPlace (Path child)
open UnitOperand (Borrow)

-- spec: perm.merged
inductive Opens (e : Env) (k : Borrow) : Ty → (Path → Piece) → Prop where
  | permission : Opens e k (.atom (.permission n)) (fun p => ordinary e ⟨[⟨p,k,n⟩],[]⟩)
  | nothing : Opens e k (.atom (.emptyNeed n)) (fun _ => ordinary e empty)
  | tuple {children : List (Ty × (Path → Piece))} :
    (∀ x ∈ children, Opens e k x.1 x.2) →
    Opens e k (.tuple (children.map Prod.fst)) (fun p =>
      ordinary e (gather (((children.map Prod.snd).zipIdx 0).map
        (fun x => (x.1 (p ++ [.slot x.2])).body))))
  | shared : k = .shared → Opens e k a l → Opens e k b r →
    Opens e k (.merged a b) (fun p =>
      ordinary e (overlay (r (child p .right)).body (l (child p .left)).body))
  | exclusive : k = .exclusive → Opens e k a l → Opens e k b r →
    Opens e k (.merged a b) (fun p =>
      let ss := (l (child p .left)).sides ++ (r (child p .right)).sides
      ⟨⟨[],[ss]⟩,ss⟩)

-- spec: perm.merged
theorem opened (e : Env) (k : Borrow) (t : Ty) : Opens e k t (project e k t) := by
  induction t using Shape.rec (motive_2 := fun ts => ∀ t ∈ ts, Opens e k t (project e k t)) with
  | nil _ h => cases h
  | cons _ _ head tail t m =>
    rcases List.mem_cons.mp m with rfl | h
    · exact head
    · exact tail t h
  | atom x => cases x <;> rw [project] <;> constructor
  | tuple ts ih =>
    let children := ts.map (fun x => (x,project e k x))
    have all : ∀ x ∈ children, Opens e k x.1 x.2 := by
      intro x m
      obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
      exact ih t h
    rw [project]
    simpa [children,Function.comp_def,indexed] using Opens.tuple all
  | merged a b l r =>
    rw [project]
    cases k
    · exact .shared rfl l r
    · exact .exclusive rfl l r

-- spec: perm.merged
theorem projected (e : Env) (k : Borrow) (t : Ty) (f : Path → Piece) :
    project e k t = f ↔ Opens e k t f := by
  constructor
  · rintro rfl; exact opened e k t
  · intro h; induction h with
    | permission | nothing => rw [project]
    | tuple _ ih =>
      rw [project,List.map_map]
      have eq := List.map_congr_left (fun x m => ih x m)
      simp only [indexed]
      rw [show (List.map (project e k ∘ Prod.fst) _) = _ from eq]
    | shared h _ _ l r | exclusive h _ _ l r => rw [project,l,r,h]; rfl

-- spec: perm.merged
def stage (e : Env) (k : Borrow) : Stage Ty (Path → Piece) Unit :=
  Stage.ofDecision (fun t => Except.ok (ε := Unit) (project e k t)) (Opens e k)
    (fun t f => by rw [Except.ok.injEq,projected])

-- spec: perm.merged perm.lookup.normalize
def pipeline (d : Definitions) (facts : MergedKind.Facts) (e : Env)
    (ch : MergedUse.Channel) (k : Borrow) :=
  (MergedUse.pipeline d facts (.borrow ch k)).thenDo (stage e k)

-- spec: perm.merged perm.lookup.normalize
theorem scope (d : Definitions) (facts : MergedKind.Facts) (e : Env)
    (ch : MergedUse.Channel) (k : Borrow) (q : Request) (f : Path → Piece) :
    (pipeline d facts e ch k).check q = .ok f ↔
      ∃ t, Resolves d q t ∧ MergedKind.Permitted facts t ∧ Opens e k t f := by
  rw [Stage.accepts]
  change (∃ t, (MergedUse.pipeline d facts (.borrow ch k)).valid q t ∧ Opens e k t f) ↔ _
  simp only [← Stage.accepts,MergedUse.specialized]
  constructor
  · rintro ⟨t,⟨r,h,_⟩,ok⟩; exact ⟨t,r,h,ok⟩
  · rintro ⟨t,r,h,ok⟩; exact ⟨t,⟨r,h,.inl .borrow⟩,ok⟩

-- spec: perm.merged
def ReadOnly (s : Scope) := s.owners = [] ∧ ∀ x ∈ s.recent, x.mode = .shared

-- spec: perm.merged
theorem collected_reads (xs : List Scope) (ok : ∀ x ∈ xs, ReadOnly x) :
    ReadOnly (gather xs) := by
  rw [collected]
  constructor
  · apply List.flatMap_eq_nil_iff.mpr
    intro s m; exact (ok s (List.mem_reverse.mp m)).1
  · intro h m
    obtain ⟨s,ins,p⟩ := List.mem_flatMap.mp m
    exact (ok s (List.mem_reverse.mp ins)).2 h p

-- spec: perm.merged
theorem read_only (h : Opens e .shared t f) (p : Path) : ReadOnly (f p).body := by
  generalize eq : UnitOperand.Borrow.shared = k at h
  induction h generalizing p with
  | permission => simp [ordinary,ReadOnly,eq]
  | nothing => simp [ordinary,empty,ReadOnly]
  | exclusive k => cases eq.trans k
  | shared _ _ _ l r =>
    obtain ⟨a,b⟩ := l (child p .left)
    obtain ⟨c,d⟩ := r (child p .right)
    simp only [ordinary,overlay,ReadOnly,a,c,List.nil_append,true_and]
    intro x m; exact (List.mem_append.mp m).elim (d x) (b x)
  | tuple _ ih =>
    apply collected_reads
    intro s m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    have m' : x.1 ∈ _ := List.fst_mem_of_mem_zipIdx hx
    obtain ⟨y,hy,eq'⟩ := List.mem_map.mp m'
    rw [← eq']
    exact ih y hy _

-- spec: perm.merged
theorem no_write (h : Opens e .shared t f) (p : Path) (x : PermissionChoice.Candidate) :
    (shelf e (f p).body).available .exclusive x = false := by
  have ok := read_only h p
  simp only [shelf,List.any_eq_false]
  intro y m; simp [available,ok.2 y m]

end Reference.Validity.MergedShape
