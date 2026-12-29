import Reference.Validity.ArmParts

/-! Part plans for construction and elimination. A plan pairs a proof
term or a pattern slot with its exact target. A whole condition has one
target. The pattern slot for an underscore is none, so it keeps its
position and the fact but introduces no name. -/
namespace Reference.Validity.PartUse
open ArmParts

-- spec: logic.prop.build.parts logic.prop.match.parts
inductive Packet (α : Type) where
  | one (x : α)
  | many (x y : α) (rest : List α)
  deriving DecidableEq, Repr

-- spec: logic.prop.build.parts logic.prop.match.parts
inductive Help where
  | separate (count : Nat) | whole
  deriving DecidableEq, Repr

-- spec: logic.prop.build.parts logic.prop.match.parts
inductive Error where
  | P0293 (expected actual : Nat) (alternatives : List Help)
  deriving DecidableEq, Repr

variable {α : Type}

-- spec: logic.prop.build.parts logic.prop.match.parts
abbrev Plan (α : Type) := List (α × List Part)

-- spec: logic.prop.build.parts logic.prop.match.parts
def targets (ps : List Part) := ps.map fun p => [p]

-- spec: logic.prop.build.parts logic.prop.match.parts
def assign (ps : List Part) : Packet α → Except Error (Plan α)
  | .one x => .ok [(x,ps)]
  | .many x y xs =>
    if (x :: y :: xs).length = ps.length then .ok ((x :: y :: xs).zip (targets ps))
    else .error (.P0293 ps.length (x :: y :: xs).length [.separate ps.length,.whole])

-- spec: logic.prop.build.parts logic.prop.match.parts
def Aligned (ps : List Part) (input : Packet α) (out : Plan α) : Prop :=
  match input with
  | .one x => out = [(x,ps)]
  | .many x y xs => out.map Prod.fst = x :: y :: xs ∧ out.map Prod.snd = targets ps

-- spec: logic.prop.build.parts logic.prop.match.parts
def WrongCount (ps : List Part) (input : Packet α) (err : Error) : Prop :=
  match input with
  | .one _ => False
  | .many x y xs => (x :: y :: xs).length ≠ ps.length ∧
    err = .P0293 ps.length (x :: y :: xs).length [.separate ps.length,.whole]

-- spec: logic.prop.build.parts logic.prop.match.parts
theorem count (ps : List Part) (xs : List α) (out : Plan α)
    (a : out.map Prod.fst = xs) (b : out.map Prod.snd = targets ps) :
    xs.length = ps.length := by
  have l := congrArg List.length a
  have r := congrArg List.length b
  simp only [List.length_map,targets] at l r
  exact l.symm.trans r

-- spec: logic.prop.build.parts logic.prop.match.parts
theorem assigned (ps : List Part) (input : Packet α) (out : Plan α) :
    assign ps input = .ok out ↔ Aligned ps input out := by
  cases input with
  | one => simp [assign,Aligned,eq_comm]
  | many x y xs =>
    simp only [assign,Aligned]
    constructor
    · split
      · rename_i h
        rintro ⟨⟩
        exact ⟨List.map_fst_zip (by simpa [targets] using (Nat.le_of_eq h)),
               List.map_snd_zip (by simpa [targets] using (Nat.le_of_eq h.symm))⟩
      · intro h; contradiction
    · rintro ⟨a,b⟩
      rw [ite_eq_left (count _ _ _ a b),← List.zip_of_prod a b]

-- spec: logic.prop.build.parts logic.prop.match.parts
theorem wrong (ps : List Part) (input : Packet α) (e : Error) :
    assign ps input = .error e ↔ WrongCount ps input e := by
  cases input with
  | one => simp [assign,WrongCount]
  | many =>
    simp only [assign,WrongCount]
    split
    · rename_i h
      exact ⟨fun e => (nomatch e),fun he => (he.1 h).elim⟩
    · rename_i h
      exact ⟨fun he => ⟨h,(Except.error.inj he).symm⟩,fun he => congrArg _ he.2.symm⟩

-- spec: logic.prop.match.parts
abbrev Pattern := Packet (Option Nat)

-- spec: logic.prop.match.parts
def stage (ps : List Part) : Stage Pattern (Plan (Option Nat)) Error :=
  ⟨Aligned ps,WrongCount ps,assign ps,assigned ps,wrong ps⟩

-- spec: logic.prop.match.parts logic.fn.total.prop
theorem singleton (p : Part) (name : Option Nat) :
    assign [p] (.one name) = .ok [(name,[p])] := rfl

-- spec: logic.prop.match.parts logic.fn.total.prop
theorem combined (p q : Part) (ps : List Part) (name : Option Nat) (out : Plan (Option Nat))
    (ok : assign (p :: q :: ps) (.one name) = .ok out) (n : Nat) (t : Part) :
    (some n,[t]) ∉ out := by
  cases ok
  simp

-- spec: logic.prop.decl.parts logic.prop.match.parts logic.prop.build.parts
theorem same_order (ps : List Part) (x y : α) (xs : List α) (proofs : Plan α)
    (a b : Option Nat) (ns : List (Option Nat)) (names : Plan (Option Nat))
    (build : assign ps (.many x y xs) = .ok proofs)
    (take : assign ps (.many a b ns) = .ok names) :
    proofs.map Prod.snd = names.map Prod.snd ∧ (names.map Prod.snd).flatten = ps := by
  have l := ((assigned ..).mp build).2
  have r := ((assigned ..).mp take).2
  rw [l,r]
  exact ⟨rfl,by clear build take l r; induction ps <;> simp_all [targets]⟩

end Reference.Validity.PartUse
