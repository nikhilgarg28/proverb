import Reference.StraightState

/-! Transfer ownership between an operand and a slot while keeping
unrelated locals and suspended callers in the heap. -/
namespace Reference.Straight
open Proverb.CoreSpec Kernel Owned Shared.Sample

private theorem byName {xs : List (String × α)} {x a}
    (unique : (xs.map Prod.fst).Nodup) (mem : (x,a) ∈ xs) : xs.lookup x = some a := by
  induction xs with
  | nil => contradiction
  | cons e xs ih =>
    obtain ⟨y,b⟩ := e
    simp only [List.map_cons,List.nodup_cons] at unique
    obtain ⟨absent,tail⟩ := unique
    rcases List.mem_cons.mp mem with eq | inside
    · cases eq; simp
    have ne : x ≠ y := by rintro rfl; exact absent (List.mem_map_of_mem (f := Prod.fst) inside)
    simp [List.lookup,beq_eq_false_iff_ne.mpr ne,ih tail inside]

private theorem updated {ι : Type} [BEq ι] [LawfulBEq ι] {xs : List (ι × Stored)}
    {i v} (found : xs.lookup i = some v) (j : ι) (w : Stored) :
    (updateEntry xs j w).lookup i = some (if i == j then w else v) := by
  induction xs with
  | nil => contradiction
  | cons e xs ih =>
    obtain ⟨k,u⟩ := e
    by_cases eq : i = k
    · subst k; simp at found; subst u; simp [updateEntry]
    have ne := beq_eq_false_iff_ne.mpr eq
    simp [List.lookup,ne] at found
    simpa [updateEntry,List.lookup,ne] using ih found

variable {K : Logic Term SortOf} {D : Decls Term SortOf} {m : Machine}
  {S : State Term SortOf} {x : String} {l : Local Term SortOf}
  {b : Nat} {w : Stored} {pending rest : List Identity}

theorem Related.installRoot (r : Related K D S m pending) {c : Content Term SortOf}
    (found : S.lookup x = some l) (addr : m.frame.locals.lookup x = some b)
    (new : Contents K D l.ty c w) (account : Accounted (install m b w) rest)
    (p : RPlace Term) : Related K D ((S.setContent x c).forget p) (install m b w) rest := by
  have keys : (install m b w).heap.map Prod.fst = m.heap.map Prod.fst := by
    simp [install,updateEntry,Function.comp_def]
  have names : (S.setContent x c).locals.map Prod.fst = S.locals.map Prod.fst := by
    simp only [State.setContent,List.map_map]
    apply List.map_congr_left
    intro e _
    simp; split <;> rfl
  refine ⟨r.loans,r.opened,by simp [State.forget,State.setContent,r.payloads],
    keys.symm ▸ r.unique,?_,account,?_,?_,?_,r.own⟩
  · intro a h; rw [keys] at h; exact r.fresh _ h
  · exact names.symm ▸ r.names
  · intro y a mem
    obtain ⟨⟨z,u⟩,old,eq⟩ := List.mem_map.mp mem
    obtain ⟨j,t,v,loc,decl,ty,heap,ok⟩ := r.localOk z u old
    by_cases same : z = x
    · subst z
      have eqL := byName r.names old
      change S.lookup x = some u at eqL
      rw [found] at eqL; cases eqL
      rw [addr] at loc; cases loc
      simp at eq; cases eq.1; cases eq.2
      exact ⟨b,t,w,addr,decl,ty,by simpa [install] using updated heap b w,new⟩
    · have ne : j ≠ b := by
        rintro rfl
        exact same (r.own _ _ _ (member loc) (member addr))
      simp [same] at eq; cases eq.1; cases eq.2
      exact ⟨j,t,v,loc,decl,ty,by simpa [install,ne] using updated heap b w,ok⟩
  · intro y a h
    obtain ⟨mem,loc⟩ := r.back y a h
    exact ⟨names.symm ▸ mem,loc⟩

theorem Related.transfer (r : Related K D S m pending) {s : Slot} {v : Stored}
    (loc : Located m s v) (balance : (w.ids ++ rest).Perm (v.ids ++ pending)) :
    Accounted (loc.replace w) rest := by
  obtain ⟨outside,old,new⟩ := loc.balance r.unique
  have h := (new w).append_right rest
  rw [List.append_assoc] at h
  have prev := old.append_right pending
  rw [List.append_assoc] at prev
  have eq := (h.trans (balance.append_left outside)).trans prev.symm
  exact ((eq.map Identity.serial).append_right (dropped m)).trans r.account

theorem Related.writeLocal {c : Content Term SortOf} {S' : State Term SortOf}
    (r : Related K D S m w.ids) (found : S.lookup x = some l)
    (empty : Discardable D l.ty l.content) (new : Contents K D l.ty c w)
    (write : Writes K D S ⟨.loc x,[]⟩ c S') (addr : m.frame.locals.lookup x = some b) :
    ∃ n, Runs m (Owned.write ⟨b,[]⟩ w) () n ∧ Related K D S' n ∧ n.trace = m.trace := by
  have here := write.here (by simp [State.payloadUnder,r.payloads]) (by simp)
  obtain ⟨y,u,c1,eq,old,repl,rfl⟩ := here
  cases eq
  rw [found] at old
  cases old
  have same : c1 = c := by
    generalize l.content = content at repl
    change Replace K D l.ty content [] c c1 at repl
    cases repl; rfl
  subst c1
  obtain ⟨_,_,v,loc,_,_,heap,ok⟩ := r.localOk _ _ (member found)
  rw [addr] at loc
  cases loc
  let atRoot : Located m ⟨b,[]⟩ v := ⟨v,heap,Focus.here v⟩
  have noIds := ok.discard empty
  have account := r.transfer (w := w) (rest := []) atRoot (by simp [noIds])
  exact ⟨_,atRoot.write w r.loans noIds,r.installRoot found addr new account _,rfl⟩

theorem Related.moveLocal {S' : State Term SortOf} {T t}
    (r : Related K D S m pending) (ok : OperandOk K D S (.move (.loc x)) T t S') :
    ∃ v n, Runs m (operand (.move (.loc x))) v n ∧ Contents K D T (.whole t) v ∧
      Related K D S' n (v.ids ++ pending) ∧ n.frame = m.frame ∧ n.trace = m.trace := by
  cases ok with
  | move place _ _ _ _ _ write =>
    obtain ⟨rfl,a,found⟩ := place.loc_inv
    obtain ⟨b,_,v,addr,_,_,heap,ok⟩ := r.localOk _ _ (member found)
    have here := write.here (by simp [State.payloadUnder,r.payloads]) (by simp)
    obtain ⟨y,u,c1,eq,old,repl,rfl⟩ := here
    cases eq
    rw [found] at old
    cases old
    cases repl
    let loc : Located m ⟨b,[]⟩ v := ⟨v,heap,Focus.here v⟩
    let gone := Stored.gone v.ids .moved
    have vacant : Contents K D T .moved gone := ⟨.moved rfl,trivial,(fun _ => rfl),by intros; contradiction⟩
    have acc := r.transfer (w := gone) (rest := v.ids ++ pending) loc (.refl _)
    have live : v.whole ⟨b,[]⟩ false = .ok () := by
      have h : Readable K D T (.whole t) v := ok.read
      cases h with
      | whole live _ _ _ _ => exact live _ _
    exact ⟨v,_,loc.move (Runs.localSlot r.loans addr) r.loans live,ok,
      r.installRoot found addr vacant acc _,rfl,rfl⟩

theorem Related.clearLocal {S' : State Term SortOf} {P : Program} {k : Body}
    (r : Related K D S m) (pc : m.pc = .exec (.clear (.loc x) k))
    (found : S.lookup x = some l) (discard : Discardable D l.ty l.content)
    (write : Writes K D S ⟨.loc x,[]⟩ .moved S') :
    ∃ n, Step P m n ∧ n.pc = .exec k ∧ Related K D S' n ∧ n.trace = m.trace := by
  obtain ⟨b,_,_,addr,_⟩ := r.localOk _ _ (member found)
  have vacant : Contents K D l.ty .moved .empty := ⟨.moved rfl,trivial,(fun _ => rfl),by intros; contradiction⟩
  obtain ⟨n,run,next,trace⟩ := Related.writeLocal r found discard vacant write addr
  refine ⟨{n with pc := .exec k},?_,rfl,?_,trace⟩
  · apply execStep (n := n) pc
    rw [exec]
    apply (Runs.localSlot r.loans addr).bind
    exact run.bind (by rfl)
  · cases next; constructor <;> assumption

/-- The address is selected before operand evaluation. The write uses
the post-operand heap, which may already have lost a moved source. -/
theorem Related.assignUse {S₁ S₂ : State Term SortOf} {P : Program} {k : Body}
    {o : Operand KTm KTy} {t : Term} {mid : Machine}
    (r : Related K D S m) (pc : m.pc = .exec (.assign (.loc x) (.use o) k))
    (eval : Runs m (operand o) w mid) (same : mid.frame = m.frame)
    (unchanged : mid.trace = m.trace) (after : Related K D S₁ mid w.ids)
    (found : S₁.lookup x = some l) (empty : l.content = .moved)
    (valueOk : Contents K D l.ty (.whole t) w)
    (write : Writes K D S₁ ⟨.loc x,[]⟩ (.whole t) S₂) :
    ∃ n, Step P m n ∧ n.pc = .exec k ∧ Related K D S₂ n ∧ n.trace = m.trace := by
  obtain ⟨b,_,_,addr,_⟩ := after.localOk _ _ (member found)
  obtain ⟨n,store,next,trace⟩ :=
    after.writeLocal found (by rw [empty]; exact .moved) valueOk write addr
  rw [same] at addr
  refine ⟨{n with pc := .exec k},?_,rfl,?_,trace.trans unchanged⟩
  · apply execStep (n := n) pc
    rw [exec]
    apply (Runs.localSlot r.loans addr).bind
    rw [Owned.value]
    apply eval.bind
    exact store.bind (by rfl)
    all_goals intros; contradiction
  · cases next; constructor <;> assumption

end Reference.Straight
