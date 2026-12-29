import Reference.Validity.AllocatorSurface

/-! The projection here is restricted to the allocator entries. The
operation may have independent requirements, in particular Heap. -/
namespace Reference.Validity.AllocatorUse
open AllocatorNeeds ModePair BorrowParts ModeInvocation PermissionParts
open BorrowSearch (Binding)
open PermissionType (Ty)
open BorrowPaths (Header block)

-- spec: mem.alloc.needs
inductive Consumer where
  | request | release | vec | box

-- spec: mem.alloc.needs
inductive Requires (t : Ty) (m : Pair) : Consumer → List Header → Prop where
  | request : Requires t m .request [(.exclusive,t),(.shared,m.read),(.exclusive,m.write)]
  | release : Requires t m .release [(.exclusive,t),(.shared,m.read),(.exclusive,m.write)]
  | vec : Requires t m .vec [(.exclusive,t),(.shared,m.read),(.exclusive,m.write)]
  | box : Requires t m .box [(.exclusive,t),(.shared,m.read),(.exclusive,m.write)]

-- spec: mem.alloc.needs
theorem uniform (t : Ty) (m : Pair) (op : Consumer) (hs : List Header) :
    client t m = hs ↔ Requires t m op hs := by
  constructor
  · rintro rfl; cases op <;> constructor
  · intro h; cases h <;> rfl

-- spec: mem.alloc.needs
def invoke (c : MergedSide.Frame) (t : Ty) (m : Pair) := call c (client t m)

-- spec: mem.alloc.needs
def ValidUse (c : MergedSide.Frame) (t : Ty) (m : Pair) (bs : List Binding) :=
  MergedLookup.Valid c (requests 0 .exclusive t ++ requests 1 .shared m.read ++
    requests 2 .exclusive m.write) bs

-- spec: mem.alloc.needs gen.trait.perm.modes
theorem invoked (c : MergedSide.Frame) (t : Ty) (m : Pair) (bs : List Binding) :
    invoke c t m = .ok bs ↔ ValidUse c t m bs := by
  rw [invoke,called]
  simp only [ValidUse,ModeInvocation.Valid,client,headers,block,List.append_nil,List.append_assoc]

-- spec: mem.alloc.needs
def stage (c : MergedSide.Frame) (t : Ty) :=
  Stage.ofDecision (invoke c t) (ValidUse c t) (invoked c t)

-- spec: mem.alloc.needs
def pipeline (f : MergedKind.Facts) (c : MergedSide.Frame) (t : Ty) :=
  (AllocatorNeeds.stage f).thenDo (stage c t)

-- spec: mem.alloc.needs
theorem forwarded (keys : List Nat) (f : MergedKind.Facts) (c : MergedSide.Frame)
    (t : Ty) (a : Provider) (bs : List Binding) :
    (pipeline f c t).check (keys.foldr Provider.arena a) = .ok bs ↔
      ∃ m, Needs f a m ∧ ∀ op, ∃ hs, Requires t m op hs ∧ ModeInvocation.Valid c hs bs := by
  rw [Stage.accepts]
  change (∃ m, Needs f (keys.foldr Provider.arena a) m ∧ ValidUse c t m bs) ↔ _
  simp only [← AllocatorNeeds.projected,owned,← invoked,invoke,called,← uniform]
  exact ⟨by rintro ⟨m,p,h⟩; exact ⟨m,p,fun _ => ⟨_,rfl,h⟩⟩,by
    rintro ⟨m,p,h⟩; obtain ⟨hs,rfl,v⟩ := h .box; exact ⟨m,p,v⟩⟩

-- spec: mem.alloc.needs
theorem missing (h : Needs f a m) (fail : ¬ ∃ bs, ValidUse c t m bs) :
    (pipeline f c t).check a = .error (.inr ()) := by
  rw [Stage.errors]; exact ⟨m,h,fail⟩

-- spec: mem.alloc.needs mem.containers.drop
def container (a : Ty) (allocator element : Pair) :=
  ModeAdapter.combine ⟨allocator.read,.tuple [a,allocator.write]⟩ element

-- spec: mem.alloc.needs mem.containers.drop
theorem projection (t : Ty) (m x : Pair) :
    (container t m x).read = .tuple [m.read,x.read] ∧
    (container t m x).write = .merged (.tuple [t,m.write]) x.write := ⟨rfl,rfl⟩

-- spec: mem.alloc.needs mem.containers.drop perm.merged
theorem all_slots (ok : call c (headers (container t m x)) = .ok bs) :
    bs.map (fun b => b.need.key) =
      (parts m.read ++ parts x.read) ++ ((parts t ++ parts m.write) ++ parts x.write) := by
  rw [keys ((called ..).mp ok),(projection t m x).1,(projection t m x).2]
  simp [parts]

end Reference.Validity.AllocatorUse
