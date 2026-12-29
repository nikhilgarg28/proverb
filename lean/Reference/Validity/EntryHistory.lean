import Reference.Validity.EntryIssue

/-! Each batch occupies a new position in a proof-only history. Position and kind distinguish two grants even when the entire C call repeats. No counter occurs in the ABI or in a root value. -/
namespace Reference.Validity.EntryHistory
open RootKind RootDuplicate EntryRoute EntryIssue EntryRequirements

-- spec: fn.entry.roots trust.abi.definition
structure Stamp where
  call : Nat
  kind : Kind

-- spec: fn.entry.roots trust.abi.definition
abbrev Log := List Store

-- spec: fn.entry.roots trust.abi.definition
def Issued (l : Log) (a : Stamp) :=
  ∃ s, l[a.call]? = some s ∧ Token.root a.kind ∈ s

-- spec: fn.entry.roots trust.abi.definition
def stamp (l : Log) (k : Kind) : Stamp := ⟨l.length,k⟩

-- spec: fn.entry.roots trust.abi.definition
def Step (rights : Nat → Item → Prop) (l m : Log) :=
  ∃ home r t s, Admitted (rights l.length) home r t s ∧ m = l ++ [s]

-- spec: fn.entry.roots trust.abi.definition
theorem fresh (l : Log) (k : Kind) : ¬ Issued l (stamp l k) := by
  rintro ⟨s,a,_⟩
  simp [stamp] at a

-- spec: fn.entry.roots trust.abi.definition
theorem advance (path : Steps (Step rights) l m) :
    l.length ≤ m.length ∧ ∀ a, Issued l a → Issued m a := by
  induction path with
  | refl => exact ⟨Nat.le_refl _,fun _ => id⟩
  | next step _ ih =>
    obtain ⟨_,_,_,_,_,rfl⟩ := step
    constructor
    · exact Nat.le_trans (by simp) ih.1
    · rintro a ⟨s,h,k⟩
      have bound := (List.getElem?_eq_some_iff.mp h).1
      exact ih.2 _ ⟨s,by rw [List.getElem?_append_left bound,h],k⟩

-- spec: fn.entry.roots trust.abi.definition
theorem different (l : Log) (s : Store) (path : Steps (Step rights) (l ++ [s]) m) (k j : Kind) :
    stamp l k ≠ stamp m j := by
  have h := (advance path).1
  simp only [List.length_append,List.length_cons,List.length_nil] at h
  exact fun eq => Nat.ne_of_lt h (congrArg Stamp.call eq)

-- spec: fn.entry.roots trust.abi.definition perm.root
theorem issue_step {rights : Nat → Item → Prop} (l : Log) (ok : Admitted (rights l.length) home r t s) (k : Kind) :
    Step rights l (l ++ [s]) ∧ ¬ Issued l (stamp l k) ∧
    (Issued (l ++ [s]) (stamp l k) ↔
      EntryRequirements.Item.root .take k ∈ (header t).needs) := by
  refine ⟨⟨_,_,_,_,ok,rfl⟩,fresh l k,?_⟩
  rw [← (exactly_once ok.2).2]
  simp [Issued,stamp]

-- spec: fn.entry.roots trust.abi.definition perm.root
theorem repeat_call {rights : Nat → Item → Prop} (l : Log) (a : Admitted (rights l.length) home r t s)
    (later : Steps (Step rights) (l ++ [s]) m) (b : Admitted (rights m.length) home' r' t u)
    (listed : EntryRequirements.Item.root .take k ∈ (header t).needs) :
    s = u ∧ stamp l k ≠ stamp m k ∧ Issued (m ++ [u]) (stamp l k) ∧
      Issued (m ++ [u]) (stamp m k) := by
  have old := (advance later).2 _ ((issue_step l a k).2.2.mpr listed)
  have new := issue_step m b k
  exact ⟨(exact_grant a.2).1.trans (exact_grant b.2).1.symm,different l s later k k,
    (advance (.next new.1 .refl)).2 _ old,new.2.2.mpr listed⟩

-- spec: fn.entry.roots
inductive Simulated where
  | net | fs | clock | random | env

/-- Resolve the five identities in the host root table. Caller loans are
outside this batch, including Stdio and the ordinary launcher roots. -/
-- spec: fn.entry.roots
def simulation (idOf : Simulated → Nat) : List Kind :=
  [.additional (idOf .net),.additional (idOf .fs),.additional (idOf .clock),
   .additional (idOf .random),.additional (idOf .env)]

-- spec: fn.entry.roots perm.root
theorem simulated (idOf : Simulated → Nat) (k : Kind)
    (ok : RootGrant.Valid home (simulation idOf) r s) :
    Token.root k ∈ s ↔ ∃ a, k = .additional (idOf a) := by
  rw [ok.2.2]
  simp only [List.mem_map,Token.root.injEq,exists_eq_right]
  constructor
  · simp only [simulation,List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e|e|e)
    · exact ⟨.net,e⟩
    · exact ⟨.fs,e⟩
    · exact ⟨.clock,e⟩
    · exact ⟨.random,e⟩
    · exact ⟨.env,e⟩
  · rintro ⟨a,rfl⟩
    cases a <;> simp [simulation]

end Reference.Validity.EntryHistory
