import Reference.Validity.ClosureMentions

/-! Keys of resolved entry types contribute to the closure independently
of keys of its captures. Any escaping value containing that closure has
to transport those keys, even if it never invokes the closure. -/
namespace Reference.Validity.ClosureEscape
open ClosureMentions

-- spec: fn.closure.needs.about
def entries (xs : List Node) := xs.foldr Node.both .closed

-- spec: fn.closure.needs.about
theorem mentions (n : Name) (xs : List Node) :
    n ∈ names (entries xs) ↔ ∃ x ∈ xs, n ∈ names x := by
  induction xs with
  | nil => simp [entries,names]
  | cons a xs ih =>
    change n ∈ names (.both a (entries xs)) ↔ _
    simp [names,ih]

-- spec: fn.closure.needs.about
def includeKeys (s : Scope) (captures : List Nat) (xs : List Node) :=
  (scan s (entries xs)).map (captures ++ ·)

-- spec: fn.closure.needs.about
def Includes (s : Scope) (captures : List Nat) (xs : List Node) (ks : List Nat) :=
  ∃ extra, Admits s (entries xs) extra ∧ ks = captures ++ extra

-- spec: fn.closure.needs.about
theorem included (s : Scope) (captures : List Nat) (xs : List Node) (ks : List Nat) :
    includeKeys s captures xs = .ok ks ↔ Includes s captures xs ks := by
  simp only [includeKeys,Includes,← scanned]
  cases scan s (entries xs) <;> simp [Except.map,eq_comm]

-- spec: fn.closure.needs.about
def stage (s : Scope) (captures : List Nat) :=
  Stage.ofDecision (includeKeys s captures) (Includes s captures) (included s captures)

-- spec: fn.closure.needs.about ops.using.key fn.closure.generics
theorem carries (ok : Includes s cs xs ks) (k : Nat) :
    k ∈ ks ↔ k ∈ cs ∨ ∃ x ∈ xs, Name.key k ∈ names x := by
  obtain ⟨_,a,rfl⟩ := ok
  rw [List.mem_append,exactly a,mentions]

-- spec: fn.closure.needs.about ops.using.key
def Fits (live ks : List Nat) := ∀ k ∈ ks, k ∈ live

-- spec: fn.closure.needs.about ops.using.key
def move (live ks : List Nat) : Except Unit (List Nat) :=
  if ks.all (present live) then .ok ks else .error ()

-- spec: fn.closure.needs.about ops.using.key
theorem moved (live ks out : List Nat) :
    move live ks = .ok out ↔ Fits live ks ∧ ks = out := by
  rw [move,Fits]
  split <;> rename_i h <;> simp only [List.all_eq_true,present_iff] at h
  · rw [Except.ok.injEq]; exact ⟨fun e => ⟨h,e⟩,And.right⟩
  · exact iff_of_false (by intro e; cases e) (fun p => h p.1)

-- spec: fn.closure.needs.about ops.using.key
def boundary (live : List Nat) :=
  Stage.ofDecision (move live) (fun ks out => Fits live ks ∧ ks = out) (moved live)

-- spec: fn.closure.needs.about
def pipeline (s : Scope) (cs live : List Nat) := (stage s cs).thenDo (boundary live)

-- spec: fn.closure.needs.about ops.using.key
theorem crosses (s : Scope) (cs live : List Nat) (xs : List Node) (ks : List Nat) :
    (pipeline s cs live).check xs = .ok ks ↔
      Includes s cs xs ks ∧ Fits live cs ∧ ∀ x ∈ xs, ∀ k, Name.key k ∈ names x → k ∈ live := by
  rw [Stage.accepts]
  change (∃ ys, Includes s cs xs ys ∧ Fits live ys ∧ ys = ks) ↔ _
  constructor
  · rintro ⟨ys,h,f,rfl⟩
    exact ⟨h,fun k m => f _ ((carries h k).mpr (.inl m)),
      fun x m k n => f _ ((carries h k).mpr (.inr ⟨x,m,n⟩))⟩
  · rintro ⟨h,cap,all⟩
    refine ⟨ks,h,?_,rfl⟩
    intro k m
    rcases (carries h k).mp m with z | ⟨x,t,n⟩
    · exact cap _ z
    · exact all _ t _ n

-- spec: fn.closure.needs.about ops.using.key
theorem trapped (ok : Includes s cs xs ks) (mem : x ∈ xs)
    (key : Name.key k ∈ names x) (gone : k ∉ live) :
    (pipeline s cs live).check xs = .error (.inr ()) := by
  rw [Stage.errors]
  exact ⟨ks,ok,fun ⟨_,fit,_⟩ => gone (fit k ((carries ok k).mpr (.inr ⟨_,mem,key⟩)))⟩

-- spec: fn.closure.needs.about ops.using.key
theorem transitive (h : Fits middle ks) (placed : ∀ k ∈ middle, k ∈ outer) :
    Fits outer ks := fun k m => placed _ (h k m)

end Reference.Validity.ClosureEscape
