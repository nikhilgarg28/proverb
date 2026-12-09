/-
Which values a list of patterns leaves unmatched (`ops.match.exhaustive`)
and which patterns match nothing the ones before them do not
(`ops.match.unreachable`): the reference model of the compiler's
`types/src/check/usefulness.rs`, by the same algorithm (Maranget's
usefulness, with the constructors of a column split so that each part is
wholly inside or wholly outside each pattern of the column).

A column's type is an opaque `T`; `shape` says what its values are.
-/

namespace Reference.Usefulness

/-- What a column's values are. -/
inductive Shape (T : Type) where
  /-- variants, each with the types of its fields; `bool` is `true`, `false` -/
  | variants (vs : List (List T))
  /-- one shape with fields: a tuple, a struct, a tuple struct -/
  | single (fs : List T)
  /-- integers or characters, as disjoint ranges of encoded values in order -/
  | ints (domain : List (Nat × Nat))
  /-- an array of `len` parts, or a slice -/
  | slice (elem : T) (len : Option Nat)
  /-- values compared only as literals, or not known here -/
  | opaque

inductive Ctor where
  | variant (i : Nat)
  | single
  /-- the values from `lo` to `hi`, both included -/
  | range (lo hi : Nat)
  /-- `len` parts; with `var`, `len` or more, the first `prefix` written first -/
  | slice (len : Nat) (var : Bool) (prefix_ : Nat)
  | lit (id : Nat)
  deriving BEq, Inhabited, Repr

inductive Pat where
  | wild
  | or (alts : List Pat)
  | ctor (c : Ctor) (args : List Pat)
  deriving Inhabited

inductive Witness where
  | wild
  | ctor (c : Ctor) (fields : List Witness)
  deriving Inhabited, BEq

partial def Witness.toPat : Witness → Pat
  | .wild => .wild
  | .ctor c fs => .ctor c (fs.map Witness.toPat)

/-- The rows with heads that are alternatives written out, one per alternative. -/
partial def expandRow (row : List Pat) : List (List Pat) :=
  match row with
  | .or alts :: rest => alts.flatMap (fun a => expandRow (a :: rest))
  | _ => [row]

def arity {T} : Shape T → Ctor → Nat
  | .variants vs, .variant i => (vs[i]?.map List.length).getD 0
  | .single fs, .single => fs.length
  | _, .slice len _ _ => len
  | _, _ => 0

def fields {T} [Inhabited T] : Shape T → Ctor → List T
  | .variants vs, .variant i => vs[i]?.getD []
  | .single fs, .single => fs
  | .slice elem _, .slice len _ _ => List.replicate len elem
  | _, _ => []

/-- Whether a head constructor matches every value of the split part `part`,
and if so the head's parts for those of `part`. -/
def covers (head : Ctor) (args : List Pat) (part : Ctor) : Option (List Pat) :=
  match head, part with
  | .range lo hi, .range a b => if lo ≤ a && b ≤ hi then some [] else none
  | .slice m false _, .slice k var _ => if !var && m == k then some args else none
  | .slice m true p, .slice k _ _ =>
    if m ≤ k then some (args.take p ++ List.replicate (k - m) .wild ++ args.drop p) else none
  | a, b => if a == b then some args else none

def headCtor : Pat → Option (Ctor × List Pat)
  | .ctor c args => some (c, args)
  | _ => none

/-- The constructors of a column split against the heads, all of them or
those inside `within`. -/
def split {T} (shape : Shape T) (heads : List (Ctor × List Pat)) (within : Option Ctor) : List Ctor :=
  let all := heads.map (·.1) ++ within.toList
  match shape with
  | .variants vs => match within with
    | some c => [c]
    | none => (List.range vs.length).map Ctor.variant
  | .single _ => [.single]
  | .opaque => match within with
    | some c => [c]
    | none => heads.map (·.1)
  | .ints domain =>
    let cuts := (all.flatMap fun c => match c with
      | .range lo hi => [lo, hi + 1]
      | _ => []).mergeSort (· ≤ ·) |>.eraseDups
    let (from_, to_) := match within with
      | some (.range lo hi) => (lo, hi)
      | _ => (0, 2 ^ 128 - 1)
    domain.flatMap fun (lo, hi) =>
      let lo := max lo from_
      let hi := min hi to_
      if lo > hi then [] else
        let inner := cuts.filter (fun c => c > lo && c ≤ hi)
        let starts := lo :: inner
        let ends := inner.map (· - 1) ++ [hi]
        (starts.zip ends).map fun (a, b) => Ctor.range a b
  | .slice _ (some n) => match within with
    | some (.slice len var _) => if len > n || (!var && len != n) then [] else [.slice n false n]
    | _ => [.slice n false n]
  | .slice _ none =>
    let maxVar := all.foldl (fun m c => match c with | .slice l true _ => max m l | _ => m) 0
    let maxFixed := all.foldl (fun m c => match c with
      | .slice l false _ => some (match m with | some k => max k l | none => l)
      | _ => m) (none : Option Nat)
    let big := max maxVar ((maxFixed.map (· + 1)).getD 0)
    let out := (List.range big).map (fun k => Ctor.slice k false k) ++ [Ctor.slice big true big]
    match within with
    | some (.slice len false _) => out.filter fun c => match c with
      | .slice k false _ => k == len
      | _ => false
    | some (.slice len true _) => out.filter fun c => match c with
      | .slice k _ _ => k ≥ len
      | _ => false
    | _ => out

section
variable {m : Type → Type} [Monad m] {T : Type} [Inhabited T]

mutual
/-- Whether `q` is useful after `rows`: a witness, one value per column. -/
partial def useful (shape : T → m (Shape T)) (rows : List (List Pat)) (q : List Pat)
    (tys : List T) : m (Option (List Witness)) := do
  match q with
  | [] => return if rows.isEmpty then some [] else none
  | .or alts :: rest =>
    for a in alts do
      if let some w ← useful shape rows (a :: rest) tys then return some w
    return none
  | head :: rest =>
    let rows := rows.flatMap expandRow
    let sh ← shape tys.head!
    let heads := rows.filterMap (fun r => r.head?.bind headCtor)
    match head with
    | .ctor c args =>
      for part in split sh heads (some c) do
        let some parts := covers c args part | continue
        if let some w ← specialized shape rows sh part (parts ++ rest) tys then return some w
      return none
    | _ =>
      let parts := split sh heads none
      let missing := parts.filter fun p => !heads.any (fun (c, a) => (covers c a p).isSome)
      let complete := missing.isEmpty && !(match sh with | .opaque => true | _ => false)
      if complete then
        for part in parts do
          let n := arity sh part
          if let some w ← specialized shape rows sh part (List.replicate n .wild ++ rest) tys then
            return some w
        return none
      let default := rows.filterMap fun r => match r with
        | .wild :: tl => some tl
        | _ => none
      let some w ← useful shape default rest tys.tail | return none
      let first := match missing.head? with
        | some c => if heads.isEmpty then Witness.wild
          else .ctor c (List.replicate (arity sh c) .wild)
        | none => .wild
      return some (first :: w)

partial def specialized (shape : T → m (Shape T)) (rows : List (List Pat)) (sh : Shape T)
    (part : Ctor) (q : List Pat) (tys : List T) : m (Option (List Witness)) := do
  let n := arity sh part
  let next := rows.filterMap fun r => match r with
    | .ctor c args :: tl => (covers c args part).map (· ++ tl)
    | _ :: tl => some (List.replicate n .wild ++ tl)
    | [] => none
  let some w ← useful shape next q (fields sh part ++ tys.tail) | return none
  return some (.ctor part (w.take n) :: w.drop n)
end
end

end Reference.Usefulness
