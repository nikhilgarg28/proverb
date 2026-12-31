import Proverb.CoreSpec.Rules
import Std.Data.String.ToNat

/-!
# Function pointers that bind lifetimes (`core.check.fn-address.lifetime`)

A pointer type `fn<k1, .., km>(M1 T1, .., Mn Tn) -> R` binds names, which each
call through the pointer chooses. `through_is_direct` says that such a call is
accepted only if the direct call of the function is, at the generic arguments
that the address gave and the call chose, and that it leaves the same state, with
the same type for the result. So the rule asks for no new trust in
what a call does.

Nothing here is about lifetimes as such: `&Alive<k>` is an ordinary parameter
of a function of the core.

The proof uses three conditions on names. A type of the function's signature names
none of its parameters; the bound names occur in nothing that the address gives; and
the names that a call gives to the positions occur in no pointer type.
Without the first and the third the rules for pointers without lifetimes were
unsound (`KernelLitmus.pointerNameCases`).

What substitution does is assumed (`SubstLaws`), as `Logic` states no laws. That
the call has the direct call's generic arguments (`Instantiates`) is a premise.
-/
namespace Proverb.CoreSpec

variable {Tm LT : Type} [DecidableEq Tm]
variable (K : Logic Tm LT) (D : Decls Tm LT)

/-- The two lists have the same length, and `R` holds of the elements in turn. -/
inductive All2 {A B : Type} (R : A → B → Prop) : List A → List B → Prop
  | nil : All2 R [] []
  | cons {a b as bs} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

theorem All2.append {A B : Type} {R : A → B → Prop} {as : List A} {bs : List B} {cs ds}
    (h : All2 R as bs) (g : All2 R cs ds) : All2 R (as ++ cs) (bs ++ ds) := by
  induction h with
  | nil => exact g
  | cons r _ ih => exact .cons r ih

theorem all2_mono {A B : Type} {R Q : A → B → Prop} (f : ∀ a b, R a b → Q a b) {as : List A}
    {bs : List B} (h : All2 R as bs) : All2 Q as bs := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (f _ _ r) ih

/-- `fn<k1: A1, ..>(M1 T1, ..) -> R`. -/
structure PtrType (Tm LT : Type) where
  binds : List (String × LT)
  modes : List Mode
  params : List (CTy Tm LT)
  ret : CTy Tm LT

def Inst.with_ (σ : Inst Tm LT) (ks : List (String × Tm)) : Inst Tm LT :=
  { σ with terms := ks ++ σ.terms }

/-- `σ` has nothing for the name `x`, and what it has names no `x`. -/
def Inst.avoids (σ : Inst Tm LT) (x : String) : Prop :=
  (∀ e ∈ σ.terms, e.1 ≠ x ∧ K.occursTm x e.2 = false) ∧
  (∀ e ∈ σ.types, e.1 ≠ x ∧ ¬ tyMentions K e.2 x)

structure SubstLaws : Prop where
  /-- What is put in for a name that the type doesn't mention changes nothing. -/
  skip : ∀ (σ : Inst Tm LT) x t T, ¬ tyMentions K T x → K.substTy (σ.bind x t) T = K.substTy σ T
  /-- Two substitutions, one after the other, are one. -/
  comp : ∀ (σ : Inst Tm LT) (ks : List (String × Tm)) T, (∀ e ∈ ks, σ.avoids K e.1) →
    K.substTy (Inst.with_ {} ks) (K.substTy σ T) = K.substTy (σ.with_ ks) T

/-- `T` names neither the parameter `x` nor `final x`. -/
def Nameless (T : CTy Tm LT) (x : String) : Prop :=
  ¬ tyMentions K T x ∧ ¬ tyMentions K T (finalName x)

/-- The address of a function with the signature `sig`, its other generic
parameters given by `σ`, has the type `P`. The bound names come last in `sig.generic`. -/
structure AddressOk (sig : FnSig Tm LT) (fixed : List (String × LT)) (σ : Inst Tm LT)
    (P : PtrType Tm LT) (R : CTy Tm LT) : Prop where
  generic : sig.generic = fixed ++ P.binds
  /-- The type of a lifetime names nothing. -/
  sorts : ∀ b ∈ P.binds, ∀ τ, K.subst τ b.2 = b.2
  apart : ∀ b ∈ P.binds, σ.avoids K b.1
  needs : sig.needs = []
  gives : sig.gives = []
  ret : sig.ret = .owned R
  free : ∀ x ∈ sig.params, Nameless K R x.1 ∧ ∀ q ∈ sig.params, Nameless K q.2.2 x.1
  modes : P.modes = sig.params.map (·.2.1)
  params : P.params = sig.params.map fun q => K.substTy σ q.2.2
  result : P.ret = K.substTy σ R
  /-- No program binds the name of a position, so none is in a type. -/
  positions : ∀ i : Nat, Nameless K P.ret (fieldName (toString i)) ∧
    ∀ T ∈ P.params, Nameless K T (fieldName (toString i))

/-- `call<ts> p(args)`: like `core.check.call-pointer`, with `ts` for the bound names. -/
structure ThroughOk (S : State Tm LT) (P : PtrType Tm LT) (ts : List Tm) (args : List (Arg Tm LT))
    (T : CTy Tm LT) (r : String) (S' : State Tm LT) : Prop where
  ok : ∃ σ σ' S2 S3 ws used held,
    IndicesOk K S.logic {} ts P.binds σ ∧
    ArgsOk K D S args (pointerParams P.modes P.params) σ S2 σ' ws used held ∧
    ApartAll K S.logic used [] ∧ WritesAll K D S2 ws S3 ∧ S3.fresh r ∧
    T = K.substTy σ P.ret ∧ S' = S3.addLogic [(r, K.snap T)]

/-! ## The generic arguments -/

omit [DecidableEq Tm] in
theorem indices_with {L : List (String × LT)} {σ σ' : Inst Tm LT} {ts : List Tm}
    {ps : List (String × LT)} (h : IndicesOk K L σ ts ps σ')
    (sorts : ∀ b ∈ ps, ∀ τ, K.subst τ b.2 = b.2) :
    ∃ ks : List (String × Tm), σ' = σ.with_ ks ∧ (∀ e ∈ ks, ∃ b ∈ ps, b.1 = e.1) ∧
      ∀ ρ, IndicesOk K L ρ ts ps (ρ.with_ ks) := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, fun ρ => .nil⟩
  | @cons σ σ' t ts y A ps ht _ ih =>
    obtain ⟨ks, rfl, names, all⟩ := ih fun b hb => sorts b (List.mem_cons_of_mem _ hb)
    refine ⟨ks ++ [(y, t)], by simp [Inst.with_, Inst.bind], ?_, fun ρ => ?_⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨b, hb, e⟩ := names e he
        exact ⟨b, List.mem_cons_of_mem _ hb, e⟩
      · simp only [List.mem_singleton] at he
        exact ⟨_, List.mem_cons_self .., by rw [he]⟩
    · have s := sorts (y, A) (List.mem_cons_self ..)
      have := all (ρ.bind y t)
      rw [show ρ.with_ (ks ++ [(y, t)]) = (ρ.bind y t).with_ ks by simp [Inst.with_, Inst.bind]]
      exact .cons (by rw [s ρ, ← s σ]; exact ht) this

/-! ## The arguments -/

/-- A use of a call through a pointer, and the same use of the direct call: the
way to a part starts with the parameter's name. -/
def SameUse (W : List (String × String)) (a b : Use Tm) : Prop :=
  a.place = b.place ∧ a.mode = b.mode ∧
    ((a.way = [] ∧ b.way = []) ∨ ∃ e ∈ W, ∃ w, a.way = e.1 :: w ∧ b.way = e.2 :: w)

omit [DecidableEq Tm] in
theorem apart_from {W : List (String × String)} {L : List (String × LT)}
    (fn : ∀ e ∈ W, ∀ f ∈ W, e.1 = f.1 → e.2 = f.2) (side : ∀ e ∈ W, otherSide e.1 = none)
    {a b : Use Tm} (ab : SameUse W a b) {us vs : List (Use Tm)}
    (h : All2 (SameUse W) us vs) {xs ys : List Tm} (p : ApartFrom K L a us xs ys) :
    ApartFrom K L b vs xs ys := by
  induction p generalizing vs with
  | nil => cases h; exact .nil
  | shared ha hb _ ih =>
    cases h with | cons c h => exact .shared (ab.2.1 ▸ ha) (c.2.1 ▸ hb) (ih h)
  | merged hm _ ih =>
    cases h with
    | cons c h =>
      refine .merged ?_ (ih h)
      rcases ab.2.2 with ⟨e, _⟩ | ⟨e, he, w, e1, e2⟩
      · rw [e] at hm; simp [waysMerged] at hm
      rcases c.2.2 with ⟨f, _⟩ | ⟨f, hf, v, f1, f2⟩
      · rw [f, e1] at hm; simp [waysMerged] at hm
      rw [e1, f1] at hm; rw [e2, f2]
      by_cases same : e.1 = f.1
      · simpa [waysMerged, same, fn e he f hf same] using hm
      · simp [waysMerged, same, side e he] at hm
  | disjoint hs _ ih =>
    cases h with | cons c h => exact .disjoint (ab.1 ▸ c.1 ▸ hs) (ih h)
  | proved hm hs hu _ ih =>
    cases h with
    | cons c h => exact .proved (by rw [← ab.2.1, ← c.2.1]; exact hm) (ab.1 ▸ c.1 ▸ hs) hu (ih h)

omit [DecidableEq Tm] in
theorem apart_all {W : List (String × String)} {L : List (String × LT)}
    (fn : ∀ e ∈ W, ∀ f ∈ W, e.1 = f.1 → e.2 = f.2) (side : ∀ e ∈ W, otherSide e.1 = none)
    {us vs : List (Use Tm)} (h : All2 (SameUse W) us vs) {xs : List Tm}
    (p : ApartAll K L us xs) : ApartAll K L vs xs := by
  induction p generalizing vs with
  | nil => cases h; exact .nil
  | cons a _ ih => cases h with | cons c h => exact .cons (apart_from K fn side c h a) (ih h)

omit [DecidableEq Tm] in
theorem same_plain (W : List (String × String)) (us : List (RPlace Tm × Mode)) :
    All2 (SameUse W) (us.map Use.plain) (us.map Use.plain) := by
  induction us with
  | nil => exact .nil
  | cons u us ih => exact .cons ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩ ih

omit [DecidableEq Tm] in
theorem same_shared (W : List (String × String)) (rps : List (RPlace Tm)) :
    All2 (SameUse W) (rps.map fun rp => Use.plain (rp, .shr)) (rps.map fun rp => Use.plain (rp, .shr)) := by
  simpa [Function.comp_def] using same_plain W (rps.map (·, Mode.shr))

omit [DecidableEq Tm] in
theorem same_ways {W : List (String × String)} {x y : String} (h : (x, y) ∈ W) (rps : List (RPlace Tm))
    (paths : List (List String)) :
    All2 (SameUse W) (rps.zipWith (fun rp p => (⟨rp, .mut, x :: p⟩ : Use Tm)) paths)
      (rps.zipWith (fun rp p => ⟨rp, .mut, y :: p⟩) paths) := by
  induction rps generalizing paths with
  | nil => exact .nil
  | cons rp rps ih =>
    cases paths with
    | nil => exact .nil
    | cons p ps => exact .cons ⟨rfl, rfl, .inr ⟨_, h, p, rfl, rfl⟩⟩ (ih ps)

/-- Under the two substitutions, the types `Q.1` and `Q.2` are what `f` says. -/
def Agree (f : CTy Tm LT × CTy Tm LT → CTy Tm LT) (Q : List (CTy Tm LT × CTy Tm LT)) (σ ρ : Inst Tm LT) : Prop :=
  ∀ e ∈ Q, K.substTy σ e.1 = f e ∧ K.substTy ρ e.2 = f e

omit [DecidableEq Tm] in
theorem Agree.eq {f} {Q : List (CTy Tm LT × CTy Tm LT)} {σ ρ : Inst Tm LT} (h : Agree K f Q σ ρ)
    {T U : CTy Tm LT} (m : (T, U) ∈ Q) : K.substTy σ T = K.substTy ρ U := (h _ m).1.trans (h _ m).2.symm

omit [DecidableEq Tm] in
theorem Agree.bind (laws : SubstLaws K) {f} {Q : List (CTy Tm LT × CTy Tm LT)} {σ ρ : Inst Tm LT}
    (h : Agree K f Q σ ρ) {x y : String} (hx : ∀ e ∈ Q, ¬ tyMentions K e.1 x)
    (hy : ∀ e ∈ Q, ¬ tyMentions K e.2 y) (t : Tm) : Agree K f Q (σ.bind x t) (ρ.bind y t) := by
  intro e he
  rw [laws.skip _ _ _ _ (hx e he), laws.skip _ _ _ _ (hy e he)]
  exact h e he

/-- The same arguments pass against parameters that differ in their names, and in
types that agree. -/
theorem args_same (laws : SubstLaws K) {f} {Q : List (CTy Tm LT × CTy Tm LT)} {W : List (String × String)}
    (left : ∀ e ∈ W, ∀ q ∈ Q, Nameless K q.1 e.1) (right : ∀ e ∈ W, ∀ q ∈ Q, Nameless K q.2 e.2)
    {S S2 : State Tm LT} {args ps σ σ' ws used held}
    (h : ArgsOk K D S args ps σ S2 σ' ws used held) {qs : List (String × Mode × CTy Tm LT)}
    (same : All2 (fun p q => (p.1, q.1) ∈ W ∧ p.2.1 = q.2.1 ∧ (p.2.2, q.2.2) ∈ Q) ps qs)
    {ρ : Inst Tm LT} (agree : Agree K f Q σ ρ) :
    ∃ ρ' used', ArgsOk K D S args qs ρ S2 ρ' ws used' held ∧
      All2 (SameUse W) used used' ∧ Agree K f Q σ' ρ' := by
  induction h generalizing qs ρ with
  | nil => cases same; exact ⟨ρ, [], .nil, .nil, agree⟩
  | @val _ _ _ _ _ _ _ t _ _ _ _ _ u _ _ ho hu hc _ ih =>
    obtain _ | @⟨_, ⟨y, m, V⟩, _, qs, ⟨hw, hm, hq⟩, same⟩ := same
    cases hm
    obtain ⟨ρ', used', h, hs, ha⟩ := ih same
      (agree.bind K laws (fun q hq => (left _ hw q hq).1) (fun q hq => (right _ hw q hq).1) t)
    exact ⟨ρ', _, .val ho hu (agree.eq K hq ▸ hc) h, (same_plain W u).append hs, ha⟩
  | @shr _ _ _ _ _ _ _ t _ _ _ _ _ _ _ hp hr hc _ ih =>
    obtain _ | @⟨_, ⟨y, m, V⟩, _, qs, ⟨hw, hm, hq⟩, same⟩ := same
    cases hm
    obtain ⟨ρ', used', h, hs, ha⟩ := ih same
      (agree.bind K laws (fun q hq => (left _ hw q hq).1) (fun q hq => (right _ hw q hq).1) t)
    exact ⟨ρ', _, .shr hp hr (agree.eq K hq ▸ hc) h, .cons ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩ hs, ha⟩
  | @«mut» _ _ _ _ _ _ _ t v l _ _ _ _ _ _ _ hp hr hc hl hf _ ih =>
    obtain _ | @⟨_, ⟨y, m, V⟩, _, qs, ⟨hw, hm, hq⟩, same⟩ := same
    cases hm
    obtain ⟨ρ', used', h, hs, ha⟩ := ih same
      ((agree.bind K laws (fun q hq => (left _ hw q hq).1) (fun q hq => (right _ hw q hq).1) t).bind K laws
        (fun q hq => (left _ hw q hq).2) (fun q hq => (right _ hw q hq).2) _)
    exact ⟨ρ', _, .mut hp hr (agree.eq K hq ▸ hc) hl hf h, .cons ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩ hs, ha⟩
  | @shrs _ _ _ rps _ _ _ _ _ _ _ _ _ _ _ hp hc _ ih =>
    obtain _ | @⟨_, ⟨y, m, V⟩, _, qs, ⟨hw, hm, hq⟩, same⟩ := same
    cases hm
    obtain ⟨ρ', used', h, hs, ha⟩ := ih same
      (agree.bind K laws (fun q hq => (left _ hw q hq).1) (fun q hq => (right _ hw q hq).1) _)
    exact ⟨ρ', _, .shrs hp (agree.eq K hq ▸ hc) h, (same_shared W rps).append hs, ha⟩
  | @group _ _ _ _ _ rps _ _ _ _ _ _ _ _ _ _ _ _ _ hp hg hk _ ih =>
    obtain _ | @⟨_, ⟨y, m, V⟩, _, qs, ⟨hw, hm, hq⟩, same⟩ := same
    cases hm
    obtain ⟨ρ', used', h, hs, ha⟩ := ih same
      (agree.bind K laws (fun q hq => (left _ hw q hq).1) (fun q hq => (right _ hw q hq).1) _)
    exact ⟨ρ', _, .group hp hg (agree.eq K hq ▸ hk) h, (same_shared W rps).append hs, ha⟩
  | @muts _ _ _ _ rps _ _ _ _ _ _ _ paths _ _ _ _ _ _ _ _ _ _ hp ht hc hl hf hT hP hF _ ih =>
    obtain _ | @⟨_, ⟨y, m, V⟩, _, qs, ⟨hw, hm, hq⟩, same⟩ := same
    cases hm
    obtain ⟨ρ', used', h, hs, ha⟩ := ih same
      ((agree.bind K laws (fun q hq => (left _ hw q hq).1) (fun q hq => (right _ hw q hq).1) _).bind K laws
        (fun q hq => (left _ hw q hq).2) (fun q hq => (right _ hw q hq).2) _)
    exact ⟨ρ', _, .muts hp ht (agree.eq K hq ▸ hc) hl hf hT hP hF h, (same_ways hw rps paths).append hs, ha⟩

/-! ## The call -/

theorem position_side (s : String) : otherSide (fieldName s) = none := by
  have h : ∀ t : String, t.toList.head? = some '%' → fieldName s ≠ t := by
    intro t ht e
    have := congrArg (fun x => x.toList.head?) e
    simp [fieldName, ht] at this
  have l := h leftSide (by decide)
  have r := h rightSide (by decide)
  simp [otherSide, l, r]

theorem positions_nodup (i n : Nat) :
    ((List.range' i n).map fun j => fieldName (toString j)).Nodup := by
  refine List.Pairwise.map _ (fun a b (ne : a ≠ b) h => ne ?_) (List.nodup_range' ..)
  have := congrArg String.toList h
  simp only [fieldName, String.toList_append, List.append_cancel_left_eq] at this
  exact Nat.repr_injective (String.toList_injective this)

theorem zip_fun {A B : Type} {as : List A} {bs : List B} (h : as.Nodup) :
    ∀ e ∈ as.zip bs, ∀ f ∈ as.zip bs, e.1 = f.1 → e.2 = f.2 := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      have ⟨no, nd⟩ := List.nodup_cons.1 h
      intro e he f hf eq
      rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 hf with rfl | hf
      · rfl
      · exact absurd (show a ∈ as from by have := (List.of_mem_zip hf).1; rwa [← eq] at this) no
      · exact absurd (show a ∈ as from by have := (List.of_mem_zip he).1; rwa [eq] at this) no
      · exact ih nd e he f hf eq

omit [DecidableEq Tm] in
theorem params_same (f : CTy Tm LT → CTy Tm LT) (ps : List (String × Mode × CTy Tm LT)) (i : Nat) :
    All2 (fun p q => (p.1, q.1) ∈ ((List.range' i ps.length).map fun j => fieldName (toString j)).zip (ps.map (·.1)) ∧
        p.2.1 = q.2.1 ∧ (p.2.2, q.2.2) ∈ ps.map fun q => (f q.2.2, q.2.2))
      (((ps.map (·.2.1)).zip (ps.map fun q => f q.2.2)).mapIdx fun j e => (fieldName (toString (i + j)), e.1, e.2)) ps := by
  induction ps generalizing i with
  | nil => exact .nil
  | cons p ps ih =>
    have := ih (i + 1)
    simp only [List.map_cons, List.zip_cons_cons, List.length_cons, List.range'_succ, List.mapIdx_cons]
    refine All2.cons ⟨by simp, rfl, by simp⟩ ?_
    refine all2_mono (R := fun p q => (p.1, q.1) ∈ ((List.range' (i + 1) ps.length).map fun j => fieldName (toString j)).zip (ps.map (·.1)) ∧
        p.2.1 = q.2.1 ∧ (p.2.2, q.2.2) ∈ ps.map fun q => (f q.2.2, q.2.2))
      (fun a b h => ⟨List.mem_cons_of_mem _ h.1, h.2.1, List.mem_cons_of_mem _ h.2.2⟩) ?_
    simpa only [Nat.add_assoc, Nat.add_comm 1] using this

/-- A call through a pointer that the rule accepts is accepted as the direct call
of the function, and leaves the same state, with the same type for the result. -/
theorem through_is_direct (laws : SubstLaws K)
    {S S' : State Tm LT} {g : String} {types : List (CTy Tm LT)} {given ts : List Tm} {es : List (Ev Tm LT)}
    {sig : FnSig Tm LT} {fixed : List (String × LT)} {σ0 : Inst Tm LT} {P : PtrType Tm LT}
    {R T : CTy Tm LT} {args : List (Arg Tm LT)} {r : String}
    (declared : D.sig (.fn g) es = some sig) (plain : sig.intrinsic = none)
    (enter : D.scopeEnter (.fn g) = false) (exit_ : D.scopeExit (.fn g) = false)
    (address : AddressOk K sig fixed σ0 P R)
    (generics : ∀ σ, IndicesOk K S.logic σ0 ts P.binds σ →
      Instantiates K D S.logic sig.typeParams sig.generic ⟨.fn g, types, given ++ ts, es⟩ σ ∧
        ClosedArgs K S sig ⟨.fn g, types, given ++ ts, es⟩)
    (call : ThroughOk K D S P ts args T r S') :
    RValOk K D S (.call ⟨.fn g, types, given ++ ts, es⟩ args [] [] []) T (K.var r) S' := by
  obtain ⟨σ, σ', S2, S3, ws, used, held, hi, ha, hu, hw, hr, rfl, rfl⟩ := call
  obtain ⟨ks, rfl, names, all⟩ := indices_with K hi address.sorts
  have avoid : ∀ e ∈ ks, σ0.avoids K e.1 := fun e he => by
    obtain ⟨b, hb, eq⟩ := names e he
    exact eq ▸ address.apart b hb
  let N := (List.range' 0 sig.params.length).map fun j => fieldName (toString j)
  let W := N.zip (sig.params.map (·.1))
  let Q := (R :: sig.params.map (·.2.2)).map fun U => (K.substTy σ0 U, U)
  have inN : ∀ e ∈ W, ∃ i : Nat, e.1 = fieldName (toString i) := fun e he => by
    obtain ⟨i, _, h⟩ := List.mem_map.1 (List.of_mem_zip he).1
    exact ⟨i, h.symm⟩
  have left : ∀ e ∈ W, ∀ q ∈ Q, Nameless K q.1 e.1 := fun e he q hq => by
    obtain ⟨i, h⟩ := inN e he
    obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hq
    rw [h]
    rcases List.mem_cons.1 hU with rfl | hU
    · exact address.result ▸ (address.positions i).1
    · refine (address.positions i).2 _ ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hU
      rw [address.params]; exact List.mem_map.2 ⟨p, hp, rfl⟩
  have right : ∀ e ∈ W, ∀ q ∈ Q, Nameless K q.2 e.2 := fun e he q hq => by
    obtain ⟨x, hx, h⟩ := List.mem_map.1 (List.of_mem_zip he).2
    obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hq
    rw [← h]
    rcases List.mem_cons.1 hU with rfl | hU
    · exact (address.free x hx).1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hU
      exact (address.free x hx).2 p hp
  have agree : Agree K (fun q => K.substTy (σ0.with_ ks) q.2) Q (Inst.with_ {} ks) (σ0.with_ ks) := fun q hq => by
    obtain ⟨U, _, rfl⟩ := List.mem_map.1 hq
    exact ⟨laws.comp σ0 ks U avoid, rfl⟩
  have same : All2 (fun p q => (p.1, q.1) ∈ W ∧ p.2.1 = q.2.1 ∧ (p.2.2, q.2.2) ∈ Q)
      (pointerParams P.modes P.params) sig.params := by
    have := params_same (K.substTy σ0) sig.params 0
    simp only [Nat.zero_add] at this
    rw [pointerParams, address.modes, address.params]
    refine all2_mono ?_ this
    intro a b h
    refine ⟨h.1, h.2.1, ?_⟩
    obtain ⟨p, hp, h⟩ := List.mem_map.1 h.2.2
    exact List.mem_map.2 ⟨p.2.2, List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩), h⟩
  obtain ⟨ρ', used', hd, hs, ha'⟩ := args_same K D laws left right ha same agree
  have fn : ∀ e ∈ W, ∀ f ∈ W, e.1 = f.1 → e.2 = f.2 := zip_fun (positions_nodup _ _)
  have side : ∀ e ∈ W, otherSide e.1 = none := fun e he => by
    obtain ⟨i, h⟩ := inN e he
    rw [h]; exact position_side _
  have mem : (P.ret, R) ∈ Q := by
    rw [address.result]; exact List.mem_map.2 ⟨R, List.mem_cons_self .., rfl⟩
  have result : K.substTy (Inst.with_ {} ks) P.ret = K.substTy ρ' R :=
    (agree.eq K mem).trans (ha' _ mem).2.symm
  obtain ⟨hinst, hclosed⟩ := generics _ (all σ0)
  have ty : K.resultTy sig ρ' R = K.snap (K.substTy ρ' R) := by simp [Logic.resultTy, plain]
  have passes : Passes K D S ⟨.fn g, types, given ++ ts, es⟩ args [] [] sig ρ' S2 ws held :=
    .intro declared hinst hclosed (by simp) (by simp [plain]) hd (address.needs ▸ .nil) (apart_all K fn side hs hu)
  have := RValOk.call (K := K) (D := D) (binds := []) passes enter exit_ address.ret hw
    (S3' := S3) (by simp only [address.gives, List.take_nil]; exact .nil) hr
    (by simp only [address.gives, List.drop_nil]; exact .nil)
  rw [result]
  simpa [ty] using this

end Proverb.CoreSpec
