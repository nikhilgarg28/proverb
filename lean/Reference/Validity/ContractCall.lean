import Reference.Validity.ContractFrame

/-! Pass the specialized, aligned rows through operand preparation and
the ordinary proof and permission judgments. Execution sees that full
frame until the callee returns. A translation that erases all operands
still has to get past this decision. -/
namespace Reference.Validity.ContractCall
open ContractList ContractColumns ContractRequest ContractFrame UnitOperand

-- spec: fn.contract.unit
inductive Source where
  | written
  | generated

variable {P V S O E : Type} (c : Context P V)

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
def prepare : Stage (List Row) (Frame P V) (Sum Unit Unit) :=
  ContractRequest.stage.thenDo (ContractFrame.stage c)

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
theorem prepared (xs : List Row) (f : Frame P V) :
    (prepare c).check xs = .ok f ↔ Requests 0 xs f.entries ∧ Ready c f.entries f := by
  rw [Stage.accepts]
  change (∃ ts, Requests 0 xs ts ∧ Ready c ts f) ↔ _
  constructor
  · rintro ⟨ts,r,h⟩
    rw [h.1]
    exact ⟨r,h⟩
  · exact fun h => ⟨_,h⟩

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
def stage (s : Source) (decl : Signature Kind) (target : Dispatch) :
    Stage (Args Actual) (Frame P V) (Sum Unit (Sum Unit Unit)) :=
  match s with
  | .written | .generated => ContractColumns.pipeline decl target (prepare c)

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
def Valid (decl : Signature Kind) (args : Args Actual) (f : Frame P V) :=
  ∃ xs, Binds decl args xs ∧ Requests 0 xs f.entries ∧ Ready c f.entries f

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
theorem called (s : Source) (decl : Signature Kind) (target : Dispatch)
    (args : Args Actual) (f : Frame P V) :
    (stage c s decl target).check args = .ok f ↔ Valid c decl args f := by
  have link : ∀ xs, (prepare c).valid xs f ↔ Requests 0 xs f.entries ∧ Ready c f.entries f :=
    fun xs => ((prepare c).accepts xs f).symm.trans (prepared ..)
  cases s <;> rw [stage,applied] <;> simp only [Valid,link]

-- spec: fn.contract.unit
theorem generated (decl : Signature Kind) (target : Dispatch) (args : Args Actual) :
    (stage c .written decl target).check args = (stage c .generated decl target).check args := rfl

-- spec: fn.contract.explicit.named fn.contract.unit
theorem same_frame {d : Signature Kind} {args : Args Actual}
    (x : Valid c d args f) (y : Valid c d args g) : f = g :=
  Except.ok.inj (((called c .written d .direct args f).mpr x).symm.trans
    ((called c .generated d .direct args g).mpr y))

-- spec: fn.contract.explicit.named fn.contract.unit
theorem no_position_lost {d : Signature Kind} {args : Args Actual}
    (h : Valid c d args f) : f.entries.length = d.length := by
  obtain ⟨xs,b,r,_⟩ := h
  have eq := ContractList.length b.2
  simp only [List.length_map] at eq
  exact (positions r).symm.trans eq

-- spec: fn.contract.unit
theorem separate {d : Signature Kind} {args : Args Actual}
    (h : Valid c d args f) (a b : Nat) (ne : a ≠ b)
    (x : f.entries[a]? = some (.ready u)) (y : f.entries[b]? = some (.ready v))
    (one : localIndex u = some n) (two : localIndex v = some m) : n ≠ m := by
  obtain ⟨_,_,r,_⟩ := h
  exact distinct r a b ne x y one two

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
def specialize (fix : Stage S (List Row) E) := fix.thenDo (prepare c)

-- spec: fn.contract.explicit.named fn.contract.discharge fn.contract.unit
theorem fixed_before (fix : Stage S (List Row) E) (i : S) (f : Frame P V) :
    (specialize c fix).check i = .ok f ↔
      ∃ xs, fix.valid i xs ∧ Requests 0 xs f.entries ∧ Ready c f.entries f := by
  rw [Stage.accepts]
  change (∃ xs, fix.valid i xs ∧ (prepare c).valid xs f) ↔ _
  simp only [← (prepare c).accepts,prepared]

-- spec: fn.contract.unit
def through (s : Source) (d : Signature Kind) (target : Dispatch)
    (callee : Stage (Frame P V) O E) := (stage c s d target).thenDo callee

-- spec: fn.contract.unit
theorem through_call (s : Source) (d : Signature Kind) (target : Dispatch)
    (callee : Stage (Frame P V) O E) (args : Args Actual) (out : O) :
    (through c s d target callee).check args = .ok out ↔
      ∃ f, Valid c d args f ∧ callee.valid f out := by
  rw [Stage.accepts]
  change (∃ f, (stage c s d target).valid args f ∧ callee.valid f out) ↔ _
  simp only [← (stage c s d target).accepts,called]

-- spec: fn.contract.unit
def erase : Stage (Frame P V) Unit Unit :=
  Stage.ofDecision (fun _ => Except.ok (ε := Unit) ()) (fun _ o => o = ()) (by intro _ o; cases o; simp)

-- spec: fn.contract.unit
theorem before_erasure (s : Source) (d : Signature Kind) (target : Dispatch)
    (args : Args Actual) :
    (through c s d target erase).check args = .ok () ↔ ∃ f, Valid c d args f := by
  rw [through_call]
  exact ⟨fun ⟨f,h,_⟩ => ⟨f,h⟩,fun ⟨f,h⟩ => ⟨f,h,rfl⟩⟩

-- spec: fn.contract.unit
theorem prior_error (s : Source) (d : Signature Kind) (target : Dispatch)
    (callee : Stage (Frame P V) O E) (args : Args Actual)
    (h : (stage c s d target).check args = .error e) :
    (through c s d target callee).check args = .error (.inl e) := by
  simp only [through,Stage.thenDo,h]

end Reference.Validity.ContractCall
