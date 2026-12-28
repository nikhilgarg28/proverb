import Reference.Validity.StrategyOpen

/-! The matcher uses a curried application spine. Only actual source
subterms are visited by find. The intermediate spine of a conditional
is never visible as a function application. Tags 0 and 1 agree with the list match
and conditional in EquationCases. Unlisted syntax has a resolved key. -/
namespace Reference.Validity.StrategyEncoding
open StrategyTerm EquationPattern

-- spec: logic.strategy.steps logic.strategy.equation
def atom : Leaf → Atom
  | .ref i => .localId i
  | .number n => .number n
  | .name (.fn f) => .name f
  | .name (.constructor c) => .ctor c
  | .name (.type t) => .typeName t
  | .other k => .unlisted k

-- spec: logic.strategy.steps logic.strategy.equation
inductive Binary where
  | same | both | bind (b : Option Nat)

-- spec: logic.strategy.steps logic.strategy.equation
def tag : Binary → Nat
  | .same => 2
  | .both => 3
  | .bind none => 4
  | .bind (some x) => x + 5

-- spec: logic.strategy.steps logic.strategy.equation
def code : Fork → Nat
  | .ifThen => 1
  | .matchList => 0

-- spec: logic.strategy.steps logic.strategy.equation
def encode : Source → Expr
  | .leaf a => .leaf (atom a)
  | .pair .call f x => .app (encode f) (encode x)
  | .pair .same a b => .app (.app (.leaf (.form 2)) (encode a)) (encode b)
  | .pair .both a b => .app (.app (.leaf (.form 3)) (encode a)) (encode b)
  | .pair (.bind x) a b => .app (.app (.leaf (.form (tag (.bind x)))) (encode a)) (encode b)
  | .fork k c a b => .app (.app (.app (.leaf (.form (code k))) (encode c)) (encode a)) (encode b)

-- spec: logic.strategy.steps logic.strategy.equation
inductive Piece where
  | ready (t : Source)
  | binary (b : Binary)
  | left (b : Binary) (l : Source)
  | cond (k : Fork)
  | test (k : Fork) (c : Source)
  | yes (k : Fork) (c a : Source)
  | invalid

-- spec: logic.strategy.steps logic.strategy.equation
def start : Atom → Piece
  | .localId i => .ready (.leaf (.ref i))
  | .number n => .ready (.leaf (.number n))
  | .name f => .ready (.leaf (.name (.fn f)))
  | .ctor c => .ready (.leaf (.name (.constructor c)))
  | .typeName t => .ready (.leaf (.name (.type t)))
  | .unlisted k => .ready (.leaf (.other k))
  | .form 0 => .cond .matchList
  | .form 1 => .cond .ifThen
  | .form 2 => .binary .same
  | .form 3 => .binary .both
  | .form 4 => .binary (.bind none)
  | .form (k+5) => .binary (.bind (some k))

-- spec: logic.strategy.steps logic.strategy.equation
def push (x : Source) : Piece → Piece
  | .ready f => .ready (.pair .call f x)
  | .binary b => .left b x
  | .left .same l => .ready (.pair .same l x)
  | .left .both l => .ready (.pair .both l x)
  | .left (.bind b) l => .ready (.pair (.bind b) l x)
  | .cond k => .test k x
  | .test k c => .yes k c x
  | .yes k c a => .ready (.fork k c a x)
  | .invalid => .invalid

-- spec: logic.strategy.steps logic.strategy.equation
def parse : Expr → Piece
  | .leaf a => start a
  | .app f x => match parse x with
    | .ready t => push t (parse f)
    | _ => .invalid

-- spec: logic.strategy.steps logic.strategy.equation
theorem parsed (t : Source) : parse (encode t) = .ready t := by
  induction t with
  | leaf a => cases a with
    | name s => cases s <;> rfl
    | _ => rfl
  | pair op l r hl hr =>
    cases op with
    | bind b => cases b <;> simp [encode,parse,hl,hr,tag,start,push]
    | _ => simp [encode,parse,hl,hr,start,push]
  | fork k c a b hc ha hb => cases k <;> simp [encode,parse,hc,ha,hb,start,push,code]

-- spec: logic.strategy.steps logic.strategy.equation
def Represents (e : Expr) : Piece → Prop
  | .ready t => encode t = e
  | .binary b => .leaf (.form (tag b)) = e
  | .left b l => .app (.leaf (.form (tag b))) (encode l) = e
  | .cond k => .leaf (.form (code k)) = e
  | .test k c => .app (.leaf (.form (code k))) (encode c) = e
  | .yes k c a => .app (.app (.leaf (.form (code k))) (encode c)) (encode a) = e
  | .invalid => True

-- spec: logic.strategy.steps logic.strategy.equation
theorem pushed (f : Expr) (x : Source) (p : Piece) (h : Represents f p) :
    Represents (.app f (encode x)) (push x p) := by
  cases p with
  | invalid => trivial
  | left b => cases b <;> simp only [Represents] at h <;> subst f <;> rfl
  | _ => simp only [Represents] at h; subst f; rfl

-- spec: logic.strategy.steps logic.strategy.equation
theorem represents (e : Expr) : Represents e (parse e) := by
  induction e with
  | leaf a =>
    cases a with
    | form n =>
      match n with
      | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
    | _ => rfl
  | app f x hf hx =>
    rw [parse]
    cases h : parse x with
    | ready t =>
      rw [h] at hx
      change encode t = x at hx
      subst x
      exact pushed _ _ _ hf
    | _ => trivial

-- spec: logic.strategy.steps logic.strategy.equation
def readBack (e : Expr) : Option Source :=
  match parse e with
  | .ready t => some t
  | _ => none

-- spec: logic.strategy.steps logic.strategy.equation
theorem inverse (e : Expr) (t : Source) : readBack e = some t ↔ encode t = e := by
  constructor
  · have rep := represents e
    unfold readBack
    cases h : parse e with
    | ready u => rw [h] at rep; intro eq; cases eq; exact rep
    | _ => intro bad; contradiction
  · rintro rfl; simp [readBack,parsed]

-- spec: logic.strategy.steps logic.strategy.equation
def presentation : StrategyOpen.Presentation := ⟨encode,readBack,inverse⟩

-- spec: logic.strategy.steps logic.strategy.equation
theorem distinct (a b : Source) : encode a = encode b ↔ a = b := by
  constructor
  · intro h
    exact Piece.ready.inj ((parsed a).symm.trans ((congrArg parse h).trans (parsed b)))
  · rintro rfl; rfl

end Reference.Validity.StrategyEncoding
