import Reference.StraightWrite

/-! Opening vacant storage creates a field for each name in the layout.
None of those fields carries an identity until initialization. -/
namespace Reference.Straight
open Proverb.CoreSpec Kernel Owned Shared.Sample

abbrev Fields := List (String × CTy Term SortOf)
def vacant (fs : Fields) := fs.map fun e => (e.1,e.2,(.moved : Content Term SortOf))
def holes (names : List String) := names.map fun f => (f,Stored.empty)

theorem holes_ids (names : List String) : fieldIds (holes names) = [] := by
  induction names with
  | nil => rfl
  | cons f ns ih => change fieldIds (holes ns) = []; exact ih

private theorem hole {names : List String} {f : String} (mem : f ∈ names) :
    (holes names).lookup f = some .empty := by
  induction names with
  | nil => contradiction
  | cons k ns ih =>
    by_cases h : f = k
    · subst k; simp [holes]
    simp [holes,List.lookup,beq_eq_false_iff_ne.mpr h] at *
    exact ih (mem.resolve_left h)

variable {K : Logic Term SortOf} {D : Decls Term SortOf} {T : CTy Term SortOf}
  {fs : Fields} {m : Machine} {x : String} {P : Program}

theorem Contents.vacant (unique : (fs.map Prod.fst).Nodup) (t : Ty) :
    Contents K D T (.opened (Straight.vacant fs) false) (.building t (holes (fs.map Prod.fst))) := by
  refine ⟨.opened (fun _ => .empty) ?_ ?_,trivial,(fun _ => holes_ids _),by intros; contradiction⟩
  · intro f u c h
    obtain ⟨⟨g,v⟩,mem,eq⟩ := List.mem_map.mp (member h)
    cases eq
    exact Focus.field (.building t) (by simpa [holes,Function.comp_def] using unique)
      (hole (List.mem_map_of_mem (f := Prod.fst) mem)) (Focus.here _)
  · intro f u c h
    obtain ⟨⟨g,v⟩,_,eq⟩ := List.mem_map.mp (member h)
    cases eq
    exact .moved rfl

theorem Located.inspect {s v} (loc : Located m s v) (unique : (m.heap.map Prod.fst).Nodup) :
    Runs m (change s (alter s false (fun u => .ok (u,u)) s.path)) v m := by
  have same : install m s.block loc.root = m := by
    simp [install,(splitEntry unique loc.found).1]
  have h := loc.focus.alter_ok s false (fun u => .ok (u,u)) (a := v) (x := v) rfl
  rw [loc.focus.back] at h
  have run := Runs.change (s := s) (op := alter s false (fun u => .ok (u,u)) s.path) loc.found h
  rw [same] at run
  exact run

theorem unpackStep {s n k q} (pc : m.pc = .exec (.unpack q k))
    (address : Runs m (slot q) s m) (openSlot : Runs m (unpackAt P s) () n)
    (loans : n.frame.loans = []) : Step P m {n with pc := .exec k} := by
  apply execStep (n := n) pc
  rw [exec]
  apply address.bind
  apply openSlot.bind
  apply (show Runs n get n n from rfl).bind
  simp only [loans]
  rfl

theorem Related.unpackNew {S S' : State Term SortOf} {k : Body} {a : Access}
    (r : Related K D S m) (pc : m.pc = .exec (.unpack (.loc x) k))
    (found : S.lookup x = some {ty := T,access := a,content := .moved})
    (unique : (fs.map Prod.fst).Nodup)
    (layout : ∀ t, Input.ty T = .ok t → ∃ us, layoutFields P t = some us ∧
      us.map Prod.fst = fs.map Prod.fst)
    (write : Writes K D S ⟨.loc x,[]⟩ (.opened (vacant fs) false) S') :
    ∃ n, Step P m n ∧ n.pc = .exec k ∧ Related K D S' n ∧ n.trace = m.trace := by
  obtain ⟨b,t,v,addr,decl,proj,heap,old⟩ := r.localOk _ _ (member found)
  obtain ⟨us,fields,names⟩ := layout t proj
  let s : Slot := ⟨b,[]⟩
  let loc : Located m s v := ⟨v,heap,Focus.here v⟩
  have ty : Runs m (placeType P s) t m := by
    unfold placeType
    apply (show Runs m get m m from rfl).bind
    simp only [s,decl]
    rfl
  have init := Contents.vacant (K := K) (D := D) (T := T) unique t
  have debt : (Stored.building t (holes (fs.map Prod.fst))).ids = [] := holes_ids _
  have before : Related K D S m (Stored.building t (holes (fs.map Prod.fst))).ids := debt.symm ▸ r
  obtain ⟨n,put,next,trace⟩ := before.writeLocal found .moved init write addr
  refine ⟨{n with pc := .exec k},unpackStep pc (Runs.localSlot r.loans addr) ?_ next.loans,
    rfl,?_,trace⟩
  · unfold unpackAt
    apply (loc.inspect r.unique).bind
    have shape := old.shape
    have same : us.map (fun e => (e.1,Stored.empty)) = holes (fs.map Prod.fst) := by
      rw [← names]; simp [holes,Function.comp_def]
    cases v <;> try contradiction
    all_goals
      apply ty.bind
      simp only [fields,same]
      exact put
  · cases next; constructor <;> assumption

private theorem findStruct (g : String × Shared.Record → StructDecl)
    (names : ∀ e, (g e).name = e.1) {rs : Records} {d} (h : rs.lookup x = some d) :
    (rs.map g).find? (·.name == x) = some (g (x,d)) := by
  induction rs with
  | nil => contradiction
  | cons e rs ih =>
    obtain ⟨y,u⟩ := e
    by_cases eq : x = y
    · subst y; simp at h; subst u; simp [names]
    simp [List.lookup,beq_eq_false_iff_ne.mpr eq] at h
    simp [names,beq_eq_false_iff_ne.mpr (Ne.symm eq),ih h]

private theorem distinctFields {rs : Records} (ok : RecordsOk rs) {d}
    (h : (x,d) ∈ rs) : (d.fields.map Prod.fst).Nodup := by
  induction rs with
  | nil => contradiction
  | cons e rs ih =>
    obtain ⟨n,r⟩ := e
    obtain ⟨prev,_,_,_,unique,_⟩ := ok
    rcases List.mem_cons.mp h with eq | mem
    · cases eq; exact unique
    exact ih prev mem

theorem RecordsOk.layout {rs : Records} {routines : List Routine} (env : Lean.Environment)
    (ok : RecordsOk rs) {u : Shared.Ty} (data : DataTy rs u)
    (decl : (Shared.declarations K (world rs routines)).fieldsOf u.core = some fs) :
    (fs.map Prod.fst).Nodup ∧ ∀ t, Input.ty u.core = .ok t →
      ∃ us, layoutFields (runtime env rs routines) t = some us ∧ us.map Prod.fst = fs.map Prod.fst := by
  cases u <;> simp only [DataTy] at data <;> try contradiction
  case record n =>
    cases found : rs.lookup n with
    | none => simp [Decls.fieldsOf,Shared.declarations,Shared.World.fields,Shared.Ty.core,world,found] at decl
    | some d =>
      simp [Decls.fieldsOf,Shared.declarations,Shared.World.fields,Shared.Ty.core,world,found] at decl
      subst fs
      refine ⟨by simpa [Function.comp_def] using distinctFields ok (member found),?_⟩
      intro t proj
      change Except.ok (CTy.named n [] [] []) = Except.ok t at proj
      cases proj
      let g : String × Shared.Record → StructDecl := fun (name,r) =>
        { name, fields := r.fields.map fun (f,v) => (f,v.core)
          linear := (world rs routines).linearNames.contains name, copy := r.copy
          drop := if r.drop then some ("$method." ++ name) else none }
      have eq : (runtime env rs routines).structs = rs.map g := rfl
      rw [layoutFields,eq,findStruct g (by intro e; rfl) found]
      exact ⟨_,rfl,by simp [g,Function.comp_def]⟩
  all_goals
    simp [Decls.fieldsOf,Shared.declarations,Shared.World.fields,Shared.Ty.core] at decl
    subst fs
    refine ⟨.nil,?_⟩
    intro t proj
    change Except.ok (CTy.tuple [] []) = Except.ok t at proj
    cases proj
    exact ⟨[],rfl,rfl⟩

/-- The actual runtime projection supplies the layout and distinct
field names for the local case of core.check.unpack on vacant storage. -/
theorem unpackNewLocal {rs : Records} {routines : List Routine} (env : Lean.Environment)
    {S S' : State Term SortOf} {u : Shared.Ty} {k : Body} {rp}
    (ok : RecordsOk rs) (data : DataTy rs u)
    (r : Related K (Shared.declarations K (world rs routines)) S m)
    (pc : m.pc = .exec (.unpack (.loc x) k))
    (place : PlaceOk K (Shared.declarations K (world rs routines)) S (.loc x) rp u.core .moved)
    (decl : (Shared.declarations K (world rs routines)).fieldsOf u.core = some fs)
    (write : Writes K (Shared.declarations K (world rs routines)) S rp (.opened (vacant fs) false) S') :
    ∃ n, Step (runtime env rs routines) m n ∧ n.pc = .exec k ∧
      Related K (Shared.declarations K (world rs routines)) S' n ∧ n.trace = m.trace := by
  obtain ⟨rfl,_,found⟩ := place.loc_inv
  obtain ⟨unique,layout⟩ := ok.layout env data decl
  exact r.unpackNew pc found unique layout write

private theorem partLookup {t f U c} (h : (parts K t fs).lookup f = some (U,c)) :
    ∃ V, fs.lookup f = some V ∧ U = K.substTy (K.siblings t fs) V ∧
      c = .whole (K.part t (.field f)) := by
  let project := fun e : String × CTy Term SortOf =>
    (e.1,K.substTy (K.siblings t fs) e.2,(Content.whole (K.part t (.field e.1)) : Content Term SortOf))
  suffices ∀ xs : Fields, (xs.map project).lookup f = some (U,c) →
      ∃ V, xs.lookup f = some V ∧ U = K.substTy (K.siblings t fs) V ∧
        c = .whole (K.part t (.field f)) from this fs h
  intro xs
  induction xs with
  | nil => intro hg; contradiction
  | cons e xs ih =>
    obtain ⟨g,v⟩ := e
    by_cases eq : f = g
    · subst g; simp [project]; intros; grind
    simp only [List.map_cons,List.lookup,project,beq_eq_false_iff_ne.mpr eq]
    exact ih

theorem Readable.unpack {v t} (read : Readable K D T (.whole t) v)
    (decl : D.fieldsOf T = some fs) :
    Readable K D T (.opened (parts K t fs) (D.linear T)) v := by
  cases read with
  | whole live plain child focus fields =>
    refine .opened child ?_ ?_
    · intro f U c h
      obtain ⟨V,found,rfl,rfl⟩ := partLookup h
      exact focus fs decl f V found
    · intro f U c h
      obtain ⟨V,found,rfl,rfl⟩ := partLookup h
      exact fields fs decl f V found

theorem Related.unpackWhole {S S' : State Term SortOf} {k : Body} {t : Term} {rp}
    (r : Related K D S m) (pc : m.pc = .exec (.unpack (.loc x) k))
    (place : PlaceOk K D S (.loc x) rp T (.whole t)) (decl : D.fieldsOf T = some fs)
    (write : Writes K D S rp (.opened (parts K t fs) (D.linear T)) S') :
    ∃ n, Step P m n ∧ n.pc = .exec k ∧ Related K D S' n ∧ n.trace = m.trace := by
  obtain ⟨rfl,a,found⟩ := place.loc_inv
  obtain ⟨b,_,v,addr,_,_,heap,old⟩ := r.localOk _ _ (member found)
  obtain ⟨⟨name,id,vs,rfl⟩,discard⟩ := old.product t fs rfl decl
  have here := write.here (by simp [State.payloadUnder,r.payloads]) (by simp)
  obtain ⟨_,_,_,eq,orig,change,rfl⟩ := here
  cases eq
  rw [found] at orig; cases orig; cases change
  let loc : Located m ⟨b,[]⟩ (.node name id none vs) := ⟨_,heap,Focus.here _⟩
  have run : Runs m (unpackAt P ⟨b,[]⟩) () m := by
    unfold unpackAt
    exact (loc.inspect r.unique).bind (by rfl)
  have same : install m b (.node name id none vs) = m := by
    simp [install,(splitEntry r.unique heap).1]
  have new : Contents K D T (.opened (parts K t fs) (D.linear T)) (.node name id none vs) :=
    ⟨old.read.unpack decl,trivial,discard,by intros; contradiction⟩
  have next := r.installRoot found addr new (rest := []) (by rw [same]; exact r.account) ⟨.loc x,[]⟩
  rw [same] at next
  refine ⟨_,unpackStep pc (Runs.localSlot r.loans addr) run r.loans,rfl,?_,rfl⟩
  cases next; constructor <;> assumption

end Reference.Straight
