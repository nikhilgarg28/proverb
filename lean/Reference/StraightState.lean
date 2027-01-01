import Reference.StraightHeap
import Reference.StraightFields

/-! The active frame owns one block per local. Suspended callers can
own other blocks, so accounting ranges over the entire heap. -/
namespace Reference.Straight
open Proverb.CoreSpec Kernel Owned Shared.Sample

variable {K : Logic Term SortOf} {D : Decls Term SortOf}
  {S : State Term SortOf} {m : Machine} {x : String} {T : CTy Term SortOf}

def parts (K : Logic Term SortOf) (t : Term) (fs : List (String × CTy Term SortOf)) :=
  fs.map fun e => (e.1,K.substTy (K.siblings t fs) e.2,
    (Content.whole (K.part t (.field e.1)) : Content Term SortOf))

structure Contents (K : Logic Term SortOf) (D : Decls Term SortOf)
    (T : CTy Term SortOf) (c : Content Term SortOf) (v : Stored) : Prop where
  read : Readable K D T c v
  shape : match c, v with
    | .moved, .empty | .moved, .gone .. => True
    | .opened .., .building .. | .opened .., .node _ _ none _ => True
    | .whole _, .scalar _ | .whole _, .node _ _ none _ => True
    | _, _ => False
  discard : Discardable D T c → v.ids = []
  /-- A whole product stores a node and keeps its debt when opened.
  This also covers a record with a destructor but no fields. -/
  product : ∀ t fs, c = .whole t → D.fieldsOf T = some fs →
    (∃ name id vs, v = .node name id none vs) ∧
    (Discardable D T (.opened (parts K t fs) (D.linear T)) → v.ids = [])

/-- During evaluation an operand can temporarily own identities outside the heap. -/
def Accounted (m : Machine) (pending : List Identity := []) : Prop :=
  ((storedIds m.heap ++ pending).map Identity.serial ++ dropped m).Perm (List.range m.nextId)

structure Related (K : Logic Term SortOf) (D : Decls Term SortOf)
    (S : State Term SortOf) (m : Machine) (pending : List Identity := []) : Prop where
  loans : m.frame.loans = []
  opened : m.frame.opened = []
  payloads : S.payloads = []
  unique : (m.heap.map Prod.fst).Nodup
  fresh : ∀ b ∈ m.heap.map Prod.fst, b < m.nextBlock
  account : Accounted m pending
  names : (S.locals.map Prod.fst).Nodup
  localOk : ∀ x l, (x,l) ∈ S.locals → ∃ b t v,
    m.frame.locals.lookup x = some b ∧ m.types.lookup b = some t ∧
    Input.ty l.ty = .ok t ∧ m.heap.lookup b = some v ∧ Contents K D l.ty l.content v
  back : ∀ x b, (x,b) ∈ m.frame.locals → x ∈ S.locals.map Prod.fst ∧ m.frame.locals.lookup x = some b
  own : ∀ x y b, (x,b) ∈ m.frame.locals → (y,b) ∈ m.frame.locals → x = y

theorem member {ι α} [BEq ι] [LawfulBEq ι] {xs : List (ι × α)} {k a}
    (h : xs.lookup k = some a) : (k,a) ∈ xs := by
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
  simp [eq]

theorem Related.initial {k : Body} (locals : S.locals = []) (payloads : S.payloads = []) :
    Related K D S {pc := .exec k} := by
  exact ⟨rfl,rfl,payloads,.nil,by simp,List.Perm.refl [],by simp [locals],by simp [locals],by simp,by simp⟩

theorem Related.bound (r : Related K D S m) (x b) (h : (x,b) ∈ m.frame.locals) :
    b < m.nextBlock := by
  obtain ⟨mem,addr⟩ := r.back _ _ h
  obtain ⟨l,found⟩ : ∃ l, (x,l) ∈ S.locals := by simpa using mem
  obtain ⟨_,_,_,loc,_,_,heap,_⟩ := r.localOk _ _ found
  rw [addr] at loc
  cases loc
  exact r.fresh _ (List.mem_map_of_mem (member heap))

theorem Related.reads {pending} (r : Related K D S m pending) : ReadsState K D S m := by
  refine ⟨r.loans,fun x l h => ?_⟩
  obtain ⟨b,t,v,a,_,_,heap,c⟩ := r.localOk x l (member h)
  exact ⟨b,v,a,heap,c.read⟩

theorem Related.var (r : Related K D S m) {P : Program} {t : Ty} {k : Body}
    (pc : m.pc = .exec (.var x t k)) (fresh : S.fresh x) (ty : Input.ty T = .ok t) :
    ∃ n, Step P m n ∧ n.pc = .exec k ∧
      Related K D (S.addLocal x {ty := T,content := .moved}) n ∧ n.trace = m.trace := by
  have newName : x ∉ S.locals.map Prod.fst := by
    simp [State.fresh,State.names] at fresh
    simpa using fresh.1
  have newBlock : m.nextBlock ∉ m.heap.map Prod.fst := fun h =>
    Nat.lt_irrefl _ (r.fresh _ h)
  refine ⟨{m.alloc x t .empty with pc := .exec k},?_,rfl,
    ⟨r.loans,r.opened,r.payloads,List.nodup_cons.mpr ⟨newBlock,r.unique⟩,?_,r.account,?_,?_,?_,?_⟩,rfl⟩
  · cases m; cases pc; rfl
  · simp only [Machine.alloc,List.map_cons,List.mem_cons]
    intro b h
    rcases h with rfl | h
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (r.fresh _ h)
  · simp only [State.addLocal,List.map_append,List.map_cons,List.map_nil,List.nodup_append]
    exact ⟨r.names,by simp,fun a ha b hb => by
      cases List.mem_singleton.mp hb
      exact fun eq => newName (eq ▸ ha)⟩
  · intro y l allMem
    rcases List.mem_append.mp allMem with mem | mem
    · obtain ⟨b,u,v,addr,decl,proj,heap,c⟩ := r.localOk _ _ mem
      have ne : y ≠ x := by rintro rfl; exact newName (List.mem_map_of_mem (f := Prod.fst) mem)
      have lt := r.fresh b (List.mem_map_of_mem (member heap))
      exact ⟨b,u,v,by simp [Machine.alloc,List.lookup,beq_eq_false_iff_ne.mpr ne,addr],
        by simp [Machine.alloc,List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt lt),decl],proj,
        by simp [Machine.alloc,List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt lt),heap],c⟩
    · cases List.mem_singleton.mp mem
      exact ⟨m.nextBlock,t,.empty,by simp [Machine.alloc],by simp [Machine.alloc],ty,
        by simp [Machine.alloc],⟨.moved rfl,trivial,(fun _ => rfl),by intros; contradiction⟩⟩
  · simp only [Machine.alloc,State.addLocal,List.mem_cons,List.map_append,List.mem_append]
    intro y b h
    rcases h with h | h
    · cases h; simp
    obtain ⟨mem,addr⟩ := r.back _ _ h
    have ne : y ≠ x := by rintro rfl; contradiction
    exact ⟨.inl mem,by simp [List.lookup,beq_eq_false_iff_ne.mpr ne,addr]⟩
  · simp only [Machine.alloc,List.mem_cons]
    intro y z b a c
    rcases a with a | a <;> rcases c with c | c
    · cases a; cases c; rfl
    · cases a; exact absurd (r.bound _ _ c) (Nat.lt_irrefl _)
    · cases c; exact absurd (r.bound _ _ a) (Nat.lt_irrefl _)
    exact r.own _ _ _ a c

private theorem keep {ι α} [BEq ι] [LawfulBEq ι] {xs : List (ι × α)} {k a}
    (p : ι × α → Bool) (h : xs.lookup k = some a) (yes : p (k,a) = true) :
    (xs.filter p).lookup k = some a := by
  induction xs with
  | nil => contradiction
  | cons e xs ih =>
    obtain ⟨i,u⟩ := e
    by_cases eq : k = i
    · subst i
      simp at h
      subst u
      simp [List.filter,yes]
    have ne := beq_eq_false_iff_ne.mpr eq
    simp [List.lookup,ne] at h
    cases hp : p (i,u) <;> simp [List.filter,hp,List.lookup,ne,ih h]

private theorem freeIds {heap : List (Nat × Stored)} {b v}
    (unique : (heap.map Prod.fst).Nodup) (h : heap.lookup b = some v) (empty : v.ids = []) :
    storedIds (heap.filter (·.1 != b)) = storedIds heap := by
  induction heap with
  | nil => contradiction
  | cons e heap ih =>
    obtain ⟨a,u⟩ := e
    simp only [List.map_cons,List.nodup_cons] at unique
    by_cases eq : b = a
    · subst a
      simp at h
      subst u
      have same : heap.filter (·.1 != b) = heap := by
        apply List.filter_eq_self.mpr
        intro e mem
        exact bne_iff_ne.mpr (by intro eq; exact unique.1 (eq ▸ List.mem_map_of_mem (f := Prod.fst) mem))
      simp [List.filter,same,storedIds,empty]
    simp [List.lookup,beq_eq_false_iff_ne.mpr eq] at h
    simp [List.filter,bne_iff_ne.mpr (Ne.symm eq),storedIds,ih unique.2 h]

theorem execStep {P : Program} {body : Body} {n : Machine} {next : Control}
    (pc : m.pc = .exec body) (run : Runs m (exec P body) next n) :
    Step P m {n with pc := next} := by
  cases m
  cases pc
  exact run.bind (b := fun pc => do modify fun m => {m with pc}; pure none) (by rfl)

def release (m : Machine) (b : Nat) (k : Body) : Machine :=
  {m with heap := m.heap.filter (·.1 != b), types := m.types.filter (·.1 != b),
          frame := {m.frame with locals := m.frame.locals.filter (·.2 != b)}, pc := .exec k}

theorem Related.endE (r : Related K D S m) {P : Program} {l : Local Term SortOf} {k : Body}
    (pc : m.pc = .exec (.endE x k)) (found : S.lookup x = some l)
    (discard : Discardable D l.ty l.content) :
    ∃ n, Step P m n ∧ n.pc = .exec k ∧ Related K D (S.removeLocal x) n ∧ n.trace = m.trace := by
  obtain ⟨b,t,v,addr,_,_,heap,c⟩ := r.localOk _ _ (member found)
  have empty := c.discard discard
  have sub := (List.filter_sublist (p := fun e : Nat × Stored => e.1 != b)
    (l := m.heap)).map Prod.fst
  refine ⟨release m b k,?_,rfl,⟨r.loans,r.opened,r.payloads,r.unique.sublist sub,
    fun a h => r.fresh a (sub.subset h),?_,?_,?_,?_,?_⟩,rfl⟩
  · have free : m.free x = .ok {release m b k with pc := m.pc} := by
      simp [Machine.free,addr,heap,Stored.endAt,empty]; rfl
    apply execStep (n := {release m b k with pc := m.pc}) (next := .exec k) pc
    rw [exec]
    apply (show Runs m get m m from rfl).bind
    simp only [free,checked]
    rfl
  · unfold Accounted
    simp only [release,freeIds r.unique heap empty]
    exact r.account
  · exact r.names.sublist (List.filter_sublist.map Prod.fst)
  · intro y a mem
    obtain ⟨old,ne⟩ := List.mem_filter.mp mem
    obtain ⟨j,u,w,loc,decl,ty,val,ok⟩ := r.localOk y a old
    have diff : (j != b) = true := by
      apply bne_iff_ne.mpr
      rintro rfl
      exact (of_decide_eq_true ne) (r.own _ _ _ (member loc) (member addr))
    exact ⟨j,u,w,keep _ loc diff,keep _ decl diff,ty,keep _ val diff,ok⟩
  · intro y j mem
    obtain ⟨old,diff⟩ := List.mem_filter.mp mem
    obtain ⟨name,loc⟩ := r.back y j old
    have ne : y ≠ x := by
      rintro rfl
      rw [addr] at loc
      cases loc
      simp at diff
    obtain ⟨a,ha⟩ : ∃ a, (y,a) ∈ S.locals := by simpa using name
    exact ⟨List.mem_map.mpr ⟨(y,a),List.mem_filter.mpr ⟨ha,decide_eq_true ne⟩,rfl⟩,keep _ loc diff⟩
  · exact fun y z j a d => r.own y z j (List.mem_filter.mp a).1 (List.mem_filter.mp d).1

end Reference.Straight
