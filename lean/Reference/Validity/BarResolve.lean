import Reference.Validity.BarSyntax

/-! At a resolved path, distinguish hiding names under prelude Any
from introducing ordinary callback parameters one at a time. A
binder group passes its complete name scope to every bound and to
the body. Bound satisfaction and body restrictions are subsequent
gen.any.type judgments. -/
namespace Reference.Validity.BarResolve
open BarSyntax

-- spec: syntax.any.type fn.closure.type
abbrev Param := Option Nat × Ty

-- spec: syntax.any.type fn.closure.type
structure Callback where
  params : List Param
  result : Option Ty

-- spec: syntax.any.type
abbrev Binder := Nat × List Bound

-- spec: syntax.any.type
structure Hidden where
  binders : List Binder
  body : Ty

-- spec: syntax.any.type
def within (h : Hidden) := h.binders.map Prod.fst

-- spec: syntax.any.type
def scopes (h : Hidden) :=
  (h.binders.map fun b => (within h,b.2), (within h,h.body))

-- spec: syntax.any.type
theorem simultaneous (h : Hidden) (n : Nat) :
    (n ∈ (scopes h).2.1 ↔ ∃ bs, (n,bs) ∈ h.binders) ∧
    ∀ p ∈ (scopes h).1, (n ∈ p.1 ↔ ∃ bs, (n,bs) ∈ h.binders) := by
  have visible : n ∈ within h ↔ ∃ bs, (n,bs) ∈ h.binders := by
    rw [within,List.mem_map]
    constructor
    · rintro ⟨⟨a,b⟩,m,rfl⟩; exact ⟨_,m⟩
    · rintro ⟨_,m⟩; exact ⟨_,m,rfl⟩
  refine ⟨visible,?_⟩
  intro p m; obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  exact visible

-- spec: syntax.any.type
def binder : Entry → Except Unit Binder
  | (some n,b :: bs) => .ok (n,b :: bs)
  | _ => .error ()

-- spec: syntax.any.type
inductive Binds : Entry → Binder → Prop where
  | named : Binds (some n,b :: bs) (n,b :: bs)

-- spec: syntax.any.type
theorem bound (x : Entry) (b : Binder) : binder x = .ok b ↔ Binds x b := by
  constructor
  · rcases x with ⟨_|_,_|_⟩ <;> intro h <;> cases h; exact .named
  · intro h; cases h; rfl

-- spec: syntax.any.type fn.closure.type
def param : Entry → Except Unit Param
  | (n,[⟨.plain,t,[]⟩]) => .ok (n,t)
  | _ => .error ()

-- spec: syntax.any.type fn.closure.type
inductive Ordinary : Entry → Param → Prop where
  | single : Ordinary (n,[⟨.plain,t,[]⟩]) (n,t)

-- spec: syntax.any.type fn.closure.type
theorem parameter (x : Entry) (p : Param) : param x = .ok p ↔ Ordinary x p := by
  constructor
  · rcases x with ⟨_,_|⟨⟨_|_|_,_,_|_⟩,_|_⟩⟩ <;> intro h <;> cases h; exact .single
  · intro h; cases h; rfl

-- spec: syntax.any.type
def hide : Header → Except Unit Hidden
  | ⟨e :: es,some r⟩ => ((e :: es).mapM binder).map (Hidden.mk · r)
  | _ => .error ()

-- spec: syntax.any.type
inductive Hides : Header → Hidden → Prop where
  | group : Each Binds (e :: es) bs → Hides ⟨e :: es,some r⟩ ⟨bs,r⟩

-- spec: syntax.any.type
theorem hidden (x : Header) (h : Hidden) : hide x = .ok h ↔ Hides x h := by
  constructor
  · rcases x with ⟨_|⟨e,es⟩,_|r⟩ <;> try (intro p; cases p; done)
    rw [hide]
    cases a : (e :: es).mapM binder <;> intro p <;> cases p
    exact .group ((traverse binder Binds _ (fun x _ => bound x) _).mp a)
  · intro p; cases p with
    | group a => rw [hide,(traverse binder Binds _ (fun x _ => bound x) _).mpr a]; rfl

-- spec: syntax.any.type fn.closure.type
def callback (x : Header) := (x.entries.mapM param).map (Callback.mk · x.result)

-- spec: syntax.any.type fn.closure.type syntax.type
def Declares (x : Header) (c : Callback) := Each Ordinary x.entries c.params ∧ c.result = x.result

-- spec: syntax.any.type fn.closure.type syntax.type
theorem declared (x : Header) (c : Callback) : callback x = .ok c ↔ Declares x c := by
  rcases c with ⟨ps,r⟩
  simp only [callback,Declares,← traverse param Ordinary _ (fun x _ => parameter x)]
  cases x.entries.mapM param <;> simp [Except.map,eq_comm]

-- spec: syntax.any.type fn.closure.type
def stage := Stage.ofDecision callback Declares declared

-- spec: syntax.any.type fn.closure.type syntax.type
def pipeline := BarSyntax.stage.thenDo stage

-- spec: syntax.any.type fn.closure.type syntax.type
theorem parsed (x : Bars) (c : Callback) : pipeline.check x = .ok c ↔
    ∃ h, Valid x h ∧ Declares h c := Stage.accepts ..

end Reference.Validity.BarResolve
