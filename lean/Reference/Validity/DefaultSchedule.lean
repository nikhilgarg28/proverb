import Reference.Validity.DefaultBody
import Reference.Validity.SignatureJobs

/-! Declaration keys identify defaults before implementation dispatch.
Inheritance can cause many references to a key. The schedule removes
every occurrence on the first successful check. A rejection terminates
the schedule. The ordinary body judgment is a parameter. -/
namespace Reference.Validity.DefaultSchedule
open DefaultBody ProofInputs SignatureOrder SignatureSchedule SignatureJobs
variable {A E : Type}

-- spec: logic.unfold.defaults
def job (decl : Nat → Declaration) (i : Item) : Job :=
  match i with
  | .logical k | .signature k | .runtime k => prepare (decl k)

-- spec: logic.unfold.defaults
def start (ids : List Nat) : Batch A :=
  ⟨ids.map Item.logical,fun _ => none⟩

-- spec: logic.unfold.defaults
theorem requested (ids : List Nat) (i : Item) :
    i ∈ (start (A := A) ids).todo ↔ ∃ k ∈ ids, i = .logical k := by
  simp only [start,List.mem_map,eq_comm]

-- spec: logic.unfold.defaults logic.unfold.signature
inductive Trace (apply : Item → Batch A → Change (Batch A) E) :
    Except E (Batch A) → List Item → Except E (Batch A) → Prop where
  | stop : Trace apply s [] s
  | next : (apply i s).next = some t → Trace apply t is u →
      Trace apply (.ok s) (i :: is) u

-- spec: logic.unfold.defaults logic.unfold.signature
theorem recorded (apply : Item → Batch A → Change (Batch A) E) (s t : Except E (Batch A)) :
    Steps (Fires apply) s t ↔ ∃ is, Trace apply s is t := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨[],.stop⟩
    | @next s t u h _ ih =>
      cases s with
      | error => exact False.elim h
      | ok b =>
        obtain ⟨i,fired⟩ := h
        obtain ⟨is,tail⟩ := ih
        exact ⟨_,.next fired tail⟩
  · rintro ⟨_,trace⟩
    induction trace with
    | stop => exact .refl
    | next h _ ih => exact .next ⟨_,h⟩ ih

-- spec: logic.unfold.defaults logic.unfold.signature
def pending : Except E (Batch A) → List Item
  | .ok s => s.todo
  | .error _ => []

-- spec: logic.unfold.defaults logic.unfold.signature
theorem once (ds : List Link) (run : Item → Except E A) (s t : Except E (Batch A))
    (is : List Item) (h : Trace (fire ds run) s is t) :
    is.Nodup ∧ (∀ i ∈ is, i ∈ pending s) ∧
    (∀ b, t = .ok b → ∀ i ∈ pending s, i ∈ is ∨ i ∈ b.todo) := by
  induction h with
  | stop => exact ⟨.nil,by simp,by intro b eq; subst_vars; exact fun i mem => .inr mem⟩
  | @next i s u is t step tail ih =>
    rw [fire] at step
    split at step
    · next yes =>
      have mem := ((ready ..).mp yes).1
      cases h : run i <;> rw [h] at step
      · cases step
        cases tail
        exact ⟨by simp,by simpa [pending] using mem,by intro b eq; contradiction⟩
      · cases step
        have rest (j : Item) (jm : j ∈ is) : j ∈ s.todo ∧ j ≠ i := by
          simpa only [pending,save,List.mem_filter,decide_eq_true_eq] using ih.2.1 _ jm
        refine ⟨List.nodup_cons.mpr ⟨fun m => (rest _ m).2 rfl,ih.1⟩,?_,?_⟩
        · intro j jm
          rcases List.mem_cons.mp jm with rfl|hm
          · exact mem
          · exact (rest j hm).1
        · intro b eq j jm
          by_cases same : j = i
          · exact .inl (List.mem_cons.mpr (.inl same))
          exact (ih.2.2 b eq j (List.mem_filter.mpr ⟨jm,decide_eq_true same⟩)).imp_left
            (List.mem_cons_of_mem _)
    · contradiction

-- spec: logic.unfold.defaults
theorem checked (ds : List Link) (ordered : ∃ r, Order ds r) (p : Stage Job A E)
    (decl : Nat → Declaration) (ids : List Nat) (out : Batch A)
    (steps : Steps (Fires (fire ds (runAt p (job decl)))) (.ok (start ids)) (.ok out))
    (done : out.todo = []) :
    ∃ is, Trace (fire ds (runAt p (job decl))) (.ok (start ids)) is (.ok out) ∧ is.Nodup ∧
      ∀ k, (.logical k ∈ is ↔ k ∈ ids) ∧
        (k ∈ ids → ∃ a, out.saved (.logical k) = some a ∧ p.valid (prepare (decl k)) a) := by
  obtain ⟨is,h⟩ := (recorded ..).mp steps
  obtain ⟨nd,subset,complete⟩ := once _ _ _ _ _ h
  refine ⟨is,h,nd,fun k => ⟨⟨fun mem => ?_,fun mem => ?_⟩,fun mem => ?_⟩⟩
  · simpa [pending,start] using subset _ mem
  · exact (complete out rfl _ (List.mem_map_of_mem mem)).resolve_right (by simp [done])
  · exact (complete_table _ ordered p (job decl) _ _ steps done).1 _ (List.mem_map_of_mem mem)

-- spec: logic.unfold.defaults
theorem failed_job (ds : List Link) (ordered : ∃ r, Order ds r) (p : Stage Job A E)
    (decl : Nat → Declaration) (ids : List Nat) (i : Item) (e : E)
    (steps : Steps (Fires (fire ds (runAt p (job decl)))) (.ok (start ids)) (.error (i,e))) :
    ∃ k ∈ ids, i = .logical k ∧ p.rejects (prepare (decl k)) e := by
  obtain ⟨mem,bad⟩ := justified _ ordered p (job decl) _ _ _ steps
  obtain ⟨k,h,rfl⟩ := (requested (A := A) ..).mp mem
  exact ⟨k,h,rfl,bad⟩

-- spec: logic.unfold.defaults logic.unfold.signature
theorem finishes (ds : List Link) (ordered : ∃ r, Order ds r) (p : Stage Job A E)
    (decl : Nat → Declaration) (ids : List Nat) :
    let run := runAt p (job decl)
    ∃ t, Steps (Fires (fire ds run)) (.ok (start ids)) t ∧
      (rules ds ordered run).Final t (meaning run (start ids)) :=
  SignatureJobs.finishes _ ordered _ _

-- spec: logic.unfold.defaults logic.unfold.signature
theorem agree (ds : List Link) (ordered : ∃ r, Order ds r) (p : Stage Job A E)
    (decl : Nat → Declaration) (ids : List Nat) (u v : Except (Item × E) (Batch A))
    (x y : Option (Table A)) :
    let run := runAt p (job decl)
    Steps (Fires (fire ds run)) (.ok (start ids)) u →
    Steps (Fires (fire ds run)) (.ok (start ids)) v →
    (rules ds ordered run).Final u x → (rules ds ordered run).Final v y → x = y :=
  SignatureJobs.agree ds ordered _ _ _ _ _ _

end Reference.Validity.DefaultSchedule
