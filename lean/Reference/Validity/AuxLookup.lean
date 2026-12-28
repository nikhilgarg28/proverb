import Reference.Validity.AuxSignature
import Reference.Validity.MergedLookup
import Reference.Validity.BorrowPaths
import Reference.Validity.Traversal

/-! Resolve the three trailing arguments together in the call context at entry. The ordinary receiver and preceding arguments have already reserved their places. Local positions zero, one and two number just the trailing arguments. -/
namespace Reference.Validity.AuxLookup
open AliasKeys BorrowParts BorrowSearch BorrowPaths MergedSide AuxSignature

-- spec: ops.using.needs
structure Demand where
  shared : PermissionType.Ty
  write : PermissionType.Ty
  held : PermissionType.Ty

-- spec: ops.using.needs
def demand (e : Env) (t : Types) : Demand :=
  ⟨e.types t.needs,e.types t.needsMut,e.types t.holds⟩

-- spec: ops.using.needs
def arguments (d : Demand) : List Need :=
  block 0 [(.shared,d.shared),(.exclusive,d.write),(.exclusive,d.held)]

-- spec: ops.using.needs
theorem positions (d : Demand) :
    arguments d = requests 0 .shared d.shared ++ requests 1 .exclusive d.write ++
      requests 2 .exclusive d.held := by
  simp [arguments,block,List.append_assoc]

-- spec: ops.using.needs
theorem classified (h : n ∈ arguments d) :
    (n.entry = 0 ∧ n.kind = .shared) ∨
    (n.entry = 1 ∧ n.kind = .exclusive) ∨ (n.entry = 2 ∧ n.kind = .exclusive) := by
  rw [positions] at h
  rcases List.mem_append.mp h with m | m
  · rcases List.mem_append.mp m with a | b
    · exact .inl ((one_entry ..).2 _ a)
    · exact .inr (.inl ((one_entry ..).2 _ b))
  · exact .inr (.inr ((one_entry ..).2 _ m))

-- spec: ops.using.needs
structure Input where
  kind : Component
  decl : Decl
  signature : Signature
  context : Frame

-- spec: ops.using.needs
structure Selection where
  kind : Component
  types : Types
  loans : List Binding

-- spec: ops.using.needs
def Selected (e : Env) (i : Input) (o : Selection) :=
  o.kind = i.kind ∧ Valid e i.kind (i.decl,i.signature) o.types ∧
  MergedLookup.Valid i.context (arguments (demand e o.types)) o.loans

-- spec: ops.using.needs
def select (e : Env) (i : Input) : Except Unit Selection := do
  let t ← inspect e i.kind (i.decl,i.signature)
  let bs ← MergedLookup.solve i.context (arguments (demand e t))
  return ⟨i.kind,t,bs⟩

-- spec: ops.using.needs
theorem selected (e : Env) (i : Input) (o : Selection) :
    select e i = .ok o ↔ Selected e i o := by
  simp only [select,bind_ok,inspected,MergedLookup.solved,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨t,h,bs,found,rfl⟩
    exact ⟨rfl,h,found⟩
  · rintro ⟨eq,h,found⟩
    exact ⟨_,h,_,found,by rw [← eq]⟩

-- spec: ops.using.needs
def stage (e : Env) := Stage.ofDecision (select e) (Selected e) (selected e)

-- spec: ops.using.needs
theorem delivers (h : Selected e i o) :
    o.loans.map Binding.need = arguments (demand e o.types) ∧
      o.loans.Pairwise (fun x y => Compatible y x) :=
  ⟨MergedLookup.in_order h.2.2,MergedLookup.safe h.2.2⟩

-- spec: ops.using.needs
theorem holds (h : Selected e i o) (m : b ∈ o.loans) (pos : b.need.entry = 2) :
    b.need.kind = .exclusive := by
  have part := List.mem_map_of_mem (f := Binding.need) m
  rw [(delivers h).1] at part
  rcases classified part with x|x|x <;> simp [pos] at x
  exact x

-- spec: ops.using.needs
theorem unavailable {i : Input} (h : Valid e i.kind (i.decl,i.signature) t)
    (no : ¬ ∃ bs, MergedLookup.Valid i.context (arguments (demand e t)) bs) :
    (stage e).check i = .error () := by
  rw [Stage.errors]
  rintro ⟨o,_,valid,loan⟩
  have eq := (AuxSignature.stage e i.kind).unique h valid
  exact no ⟨_,eq.symm ▸ loan⟩

end Reference.Validity.AuxLookup
