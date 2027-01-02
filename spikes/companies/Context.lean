import Locks

namespace Companies.Order
noncomputable section
open Classical

/-- One Company per task in a common rank domain. The library keeps the
    matching Guard share inside the real mutex guard. -/
abbrev Held := Lock → Bool
inductive Role where
  | context (held : Held) (waiting : Option Lock)
  | guardShare (l : Lock)
open Role

def noneHeld : Held := fun _ => false
def mark (h : Held) (l : Lock) (v : Bool) : Held :=
  fun k => if k = l then v else h k

def guards (h : Held) : Stakes Role
  | guardShare k => if h k then 1 else 0
  | context .. => 0

def safe (rank : Lock → Nat) (h : Held) (w : Option Lock) :=
  ∀ l, w = some l → ∀ k, h k = true → rank k < rank l

def blank : Assets := fun _ => 0
def charter (rank : Lock → Nat) (p : Stakes Role) (a : Assets) :=
  ∃ h w, p = issue (context h w) + guards h ∧ safe rank h w ∧ a = blank

theorem start (rank : Lock → Nat) :
    charter rank (issue (context noneHeld none)) blank := by
  refine ⟨noneHeld,none,?_,by simp [safe],rfl⟩
  funext k; cases k <;> simp [guards,noneHeld]

/-- Looking at the context determines every guard in the rest of the world. -/
theorem inventory {rank : Lock → Nat} {h : Held} {w : Option Lock}
    {f : Stakes Role} {a : Assets} (ok : charter rank (issue (context h w) + f) a) :
    f = guards h ∧ safe rank h w ∧ a = blank := by
  obtain ⟨u,v,e,s,rfl⟩ := ok
  have same : context h w = context u v := by
    by_cases bad : context h w = context u v
    · exact bad
    have := congrFun e (context h w)
    simp [guards,issue,bad] at this
  cases same
  exact ⟨funext fun j => Nat.add_left_cancel (congrFun e j),s,rfl⟩

/-- Only the context changes while requesting. The rank condition is
    necessary even when the caller cannot inspect other guard shares. -/
theorem block (rank : Lock → Nat) (h : Held) (l : Lock) :
    Exchange (charter rank) (issue (context h none)) blank
      (issue (context h (some l))) blank ↔
      ∀ k, h k = true → rank k < rank l := by
  constructor
  · intro ex
    obtain ⟨_,ok,_⟩ := ex (guards h) blank ⟨h,none,rfl,by simp [safe],rfl⟩
    exact (inventory ok).2.1 l rfl
  · intro allowed f a ok
    obtain ⟨rfl,_,rfl⟩ := inventory ok
    exact ⟨blank,⟨h,some l,rfl, by simpa [safe] using allowed,rfl⟩,fun _ => Nat.zero_le 1,rfl⟩

theorem addGuard (h : Held) (l : Lock) (free : h l = false) :
    issue (guardShare l) + guards h = guards (mark h l true) := by
  funext k
  cases k with
  | context => simp [issue,guards]
  | guardShare j => by_cases e : j = l <;> simp [issue,guards,mark,e,free]

theorem acquired (rank : Lock → Nat) (h : Held) (l : Lock) (free : h l = false) :
    Exchange (charter rank) (issue (context h (some l))) blank
      (issue (context (mark h l true) none) + issue (guardShare l)) blank := by
  intro f a ok
  obtain ⟨rfl,_,rfl⟩ := inventory ok
  refine ⟨blank,⟨mark h l true,none,?_,by simp [safe],rfl⟩,fun _ => Nat.zero_le 1,rfl⟩
  rw [← addGuard h l free]
  funext j; simp [Nat.add_assoc]

theorem unlocked (rank : Lock → Nat) (h : Held) (l : Lock) (free : h l = false) :
    Exchange (charter rank) (issue (context (mark h l true) none) + issue (guardShare l)) blank
      (issue (context h none)) blank := by
  intro f a ok
  have regroup (p q : Stakes Role) : p + q + f = p + (q + f) := by
    funext j; simp [Nat.add_assoc]
  rw [regroup] at ok
  obtain ⟨e,_,rfl⟩ := inventory ok
  rw [← addGuard h l free] at e
  have eq : f = guards h := funext fun j => Nat.add_left_cancel (congrFun e j)
  exact ⟨blank,⟨h,none,by rw [eq],by simp [safe],rfl⟩,fun _ => Nat.zero_le 1,rfl⟩

theorem noReset (rank : Lock → Nat) (h : Held) (l : Lock) (held : h l = true) :
    ¬ Exchange (charter rank) (issue (context h none)) blank
      (issue (context noneHeld none)) blank := by
  intro ex
  obtain ⟨_,ok,_⟩ := ex (guards h) blank ⟨h,none,rfl,by simp [safe],rfl⟩
  have := congrFun (inventory ok).1 (guardShare l)
  simp [guards,held,noneHeld] at this

/-- Physical ownership and waiting states must match each task's record. -/
def recorded (b : Board) (t : Task) : Held := fun l => decide (b.owner l = some t)

theorem certifiedAcyclic (b : Board)
    (covered : ∀ t, ∃ f, charter b.rank
       (issue (context (recorded b t) (b.waiting t)) + f) blank) (l : Lock) :
    ¬ Path b l l := by
  apply noCycle _ l
  intro t target waiting k held
  obtain ⟨_,ok⟩ := covered t
  exact (inventory ok).2.1 target waiting k (by simp [recorded,held])

end
end Companies.Order
