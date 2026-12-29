import Reference.Validity.PeriodContract
import Reference.Validity.AliasAccess

/-! An entered scope reserves both the original place and the name of the hold. The input lists each attempted use, including further holds and entries, with younger reservations at that point. For entry and release the program supplies its ordinary checked calls. -/
namespace Reference.Validity.PeriodGuard
open AliasGuard AliasBind YieldBase SepPair

-- spec: ops.using.exclusive core.check.enter.exclusive
structure Attempt where
  younger : List Use
  query : Query

-- spec: ops.using.exclusive core.check.enter.exclusive
def internal (b : Binding) : Use := ⟨⟨b.key,[]⟩,mode b.mode⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
def live (b : Binding) (prior : List Use) := internal b :: active b prior

variable (solver : SepHoles.Solver) (b : Binding) (prior : List Use)

-- spec: ops.using.exclusive core.check.enter.exclusive
def Legal (q : Attempt) := Available solver (q.younger ++ live b prior) q.query

-- spec: ops.using.exclusive core.check.enter.exclusive
def admit (q : Attempt) := (AliasGuard.stage solver (q.younger ++ live b prior)).check q.query

-- spec: ops.using.exclusive core.check.enter.exclusive
def scan (xs : List Attempt) : Except Unit (List Attempt) := do
  let _ ← xs.mapM (admit solver b prior)
  return xs

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem scanned (xs ys : List Attempt) :
    scan solver b prior xs = .ok ys ↔
    (∀ q ∈ xs, Legal solver b prior q) ∧ xs = ys := by
  have pass : ∀ zs : List Attempt, (∃ us, zs.mapM (admit solver b prior) = .ok us) ↔
      ∀ q ∈ zs, Legal solver b prior q := by
    intro zs
    induction zs with
    | nil => exact ⟨fun _ _ m => (by cases m),fun _ => ⟨[],rfl⟩⟩
    | cons q qs ih =>
      rw [List.forall_mem_cons,← ih]
      have ok : admit solver b prior q = .ok () ↔ Legal solver b prior q := Stage.accepts ..
      constructor
      · rintro ⟨us,h⟩
        rw [List.mapM_cons,bind_ok] at h
        obtain ⟨⟨⟩,h₁,h₂⟩ := h
        obtain ⟨vs,e,_⟩ := (bind_ok ..).mp h₂
        exact ⟨ok.mp h₁,vs,e⟩
      · rintro ⟨p,us,h⟩
        exact ⟨() :: us,by rw [List.mapM_cons,bind_ok]; exact ⟨(),ok.mpr p,(bind_ok ..).mpr ⟨us,h,rfl⟩⟩⟩
  rw [scan,bind_ok,← pass]
  exact ⟨fun ⟨us,h,e⟩ => ⟨⟨us,h⟩,Except.ok.inj e⟩,fun ⟨⟨us,h⟩,eq⟩ => ⟨us,h,congrArg Except.ok eq⟩⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
def stage := Stage.ofDecision (scan solver b prior)
  (fun xs ys => (∀ q ∈ xs, Legal solver b prior q) ∧ xs = ys) (scanned solver b prior)

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem both :
    internal b ∈ live b prior ∧ reservation b ∈ live b prior :=
  ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩

-- spec: ops.using.exclusive core.check.enter.exclusive
theorem blocked (k : SepProof.Kernel) (recheck : SepHoles.Rechecks solver k)
    (sound : SepProof.Correct k v) (mem : Attempt.mk young (.current phase u) ∈ xs)
    (target : SepFootprint.Share v u.place b.actual ∨
        SepFootprint.Share v u.place ⟨b.key,[]⟩)
    (conflict : b.mode = .exclusive ∨ u.mode ≠ .read) :
    (stage solver b prior).check xs = .error () := by
  rw [Stage.errors]
  rintro ⟨_,all,_⟩
  have used := all _ mem
  change Available solver (young ++ live b prior) (.current phase u) at used
  cases used with
  | current h =>
    have bad : mode b.mode = .write ∨ u.mode ≠ .read :=
      conflict.imp (fun e => by rw [e]; rfl) id
    obtain ⟨held,a,meet,write⟩ : ∃ y ∈ live b prior, SepFootprint.Share v u.place y.place ∧
        (y.mode = .write ∨ u.mode ≠ .read) := by
      rcases target with ha|ha
      · exact ⟨reservation b,(both b prior).2,ha,bad⟩
      · exact ⟨internal b,(both b prior).1,ha,bad⟩
    have reads := permits _ _ k recheck sound h held (List.mem_append_right _ a) meet
    rcases write with e|e
    · cases e.symm.trans reads.2
    · exact e reads.1

end Reference.Validity.PeriodGuard
