import Reference.Finish

namespace Reference.Shared
open Proverb.CoreSpec
variable {T L : Type} [DecidableEq T]

def path (x : String) : RPlace T := ⟨.loc x, []⟩

def moved (s : Flow T L) (x : String) : Bool :=
  match s.lookup x with
  | some {content := .moved, ..} => true
  | _ => false

def take (s : Flow T L) (x : String) := (s.setContent x .moved).forget (path x)

-- spec: values.drop
def clean (w : World) (s : Flow T L) (xs : List String) : Arrival T L :=
  xs.foldl (fun a x =>
    match a.after.lookup x with
    | some {ty := .named t [] [] [], access := .owned, content := .whole _, ..} =>
      if w.hasDrop (T := T) (L := L) (.named t [] [] []) then
        let next := take a.after x
        {a with after := next, cleanup := a.cleanup ++
          [.drop (path x) {target := glue t, before := a.after, after := next}]}
      else a
    | _ => a) (Arrival.mk s [] s)

def exits (w : World) (s : Flow T L) := (clean w s (s.locals.map Prod.fst).reverse).cleanup

def lost (s a b : Flow T L) :=
  (s.locals.map Prod.fst).filter fun x => moved a x || moved b x

def merge (s : Flow T L) (xs : List String) : Flow T L :=
  {s with locals := unlisted [] xs s}

def summary (h : Header) (s : Flow T L) (xs : List String) (a b : Arrival T L) : JoinSummary T L :=
  { incoming := [("true",a), ("false",b)]
    unavailable := xs
    moved := xs.filter (fun x => moved a.after x && moved b.after x)
    facts := h.needs.zipIdx.map fun (_,n) =>
      let x := "$h" ++ toString n
      (x,.before x)
    entry := merge s xs }

-- spec: values.open.join
-- The slice only inherits facts and joins unmodified or consumed locals.
-- A different write on either edge needs listed places, outside this rule.
inductive Join (K : Logic T L) (w : World) (h : Header) (s a b : Flow T L) : JoinSummary T L → Prop
  | agree {xs : List String} {l r : Arrival T L} :
    s.holds = [] → lost s a b = xs →
    clean w a xs.reverse = l → clean w b xs.reverse = r →
    unlisted [] xs l.after = (merge s xs).locals →
    unlisted [] xs r.after = (merge s xs).locals →
    Enters K (declarations K w) s [] [] xs (summary h s xs l r).moved [] (merge s xs) →
    Join K w h s a b (summary h s xs l r)

inductive Plan (T L : Type) where
  | done
  | fault (p : Problem)
  | ret (o : Operand T L) (exits : List (Cleanup T L))
  | bind (x : String) (ty : CTy T L) (o : Operand T L) (next : Plan T L)
  | call (c : Call T L) (o : Operand T L) (next : Plan T L)
  | result (c : Call T L) (o : Operand T L) (ty : CTy T L) (exits : List (Cleanup T L))
  | elements (c : Call T L) (base i j : String) (n : Nat) (next : Plan T L)
  | branch (c : String) (j : JoinSummary T L) (a b next : Plan T L)


-- spec: values.modes.bare values.place types.class.copy
inductive Read (K : Logic T L) (w : World) (s : Flow T L) :
    Atom → CTy T L → Operand T L → T → Flow T L → Prop
  | unit : Read K w s .unit (.tuple []) (.const .unit) (K.const .unit) s
  | num : Read K w s (.num n bits z) (.int bits z false) (.const (.int n bits z false))
      (K.const (.int n bits z false)) s
  | bool : Read K w s (.bool c) .bool (.const (.bool c)) (K.const (.bool c)) s
  | copy : s.lookup x = some ⟨v,m,.whole y⟩ → w.copies v = true →
      Read K w s (.localVar x) v (.copy (.loc x)) y s
  | move : s.lookup x = some ⟨v,.owned,.whole y⟩ → w.copies v = false →
      Read K w s (.localVar x) v (.move (.loc x)) y (take s x)
  | field : s.lookup x = some ⟨v,m,.whole y⟩ → (w.fields v).bind (·.lookup f) = some ty →
      w.copies ty = true →
      Read K w s (.field x f) ty (.copy (.field (.loc x) f)) (K.part y (.field f)) s

def unavailable (s : Flow T L) : Atom → Bool
  | .localVar x | .field x _ => moved s x
  | _ => false

-- spec: core.check.call.part
def writePair (K : Logic T L) (w : World) (s : Flow T L) (v : CTy T L) (old : T)
    (i j x : String) (callee : Header) : Flow T L :=
  let arr := (s.lookup x).map Local.ty |>.getD (.tuple [])
  let put := fun t k z => withPath K (declarations K w) arr t [.elem (K.indexModel 64 (K.var k))] (K.var z)
  let σ := callee.params.zip [(i,"$left"),(j,"$right")] |>.foldl
    (fun (acc : Inst T L) ((arg,_,_),z,name) =>
      let term := K.part old (.elem (K.indexModel 64 (K.var z)))
      (acc.bind arg term).bind (finalName arg) (K.var name)) {}
  let facts := (callee.sig K).gives.map fun (name,A) => (name,K.subst σ A)
  (s.setContent x (.whole (put (put old i "$left") j "$right"))).addLogic
    ([("$left",K.snap v),("$right",K.snap v)] ++ facts)

def arm (K : Logic T L) (s : Flow T L) (y : T) (tag : String) :=
  s.addLogic [("$arm", K.variantEq .bool y tag [])]

-- Source decisions are carried by the plan's operands, calls and edges.
-- spec: elab.decides values.local values.modes.call-site values.exclusive.elements values.open.join
inductive Source (K : Logic T L) (w : World) (h : Header) :
    Flow T L → Tree → Plan T L → Flow T L → Prop
  | done : Source K w h s .done .done s
  | ret : Read K w s o v op y t → Source K w h s (.ret o) (.ret op (exits w t)) t
  | bind {t : Flow T L} : Read K w s o v op y t →
      Source K w h (t.addLocal x {ty := v, content := .whole y}) k p u →
      Source K w h s (.bind x o k) (.bind x v op p) u
  | call : Read K w s (.localVar x) v op y t → Source K w h t k p u →
      Source K w h s (.call f x k) (.call {target := f, before := s, after := t} op p) u
  | result {callee : Header} :
      w.functions.lookup f = some callee → scalar callee.result = true →
      Read K w s (.localVar x) v op y t →
      Source K w h s (.ret (.applied f x))
        (.result {target := f, before := s, after := t} op callee.result.core (exits w t)) t
  | elements {s : Flow T L} : s.lookup x = some ⟨.array v (.lit n),.lent true,.whole y⟩ →
      w.functions.lookup f = some callee → (callee.sig K).gives.length = callee.finalEquals.length →
      writePair K w s v y i j x callee = t → Source K w h t k p u →
      Source K w h s (.elements f x i j k)
        (.elements {target := f, posts := (callee.sig K).gives.map Prod.fst, before := s, after := t} x i j n p) u
  | branch {s : Flow T L} {j : JoinSummary T L} :
      s.lookup c = some ⟨.bool,m,.whole y⟩ →
      Source K w h (arm K s y "true") l pl a → Source K w h (arm K s y "false") r pr b →
      Join K w h s a b j → Source K w h j.entry k p u →
      Source K w h s (.branch c l r k) (.branch c j pl pr p) u
  | badLet : unavailable s o = true →
      Source K w h s (.bind x o k) (.fault (.reject "values.open.join")) s
  | badReturn : unavailable s o = true →
      Source K w h s (.ret o) (.fault (.reject "values.open.join")) s
  | badCall : moved s x = true →
      Source K w h s (.call f x k) (.fault (.reject "values.modes.bare")) s
  -- spec: values.open.owned
  -- A tail move out of an owned Drop receiver leaves no intervening
  -- statement in which it could be made whole again.
  | openField {s : Flow T L} : s.lookup x = some ⟨v,.owned,.whole y⟩ →
      (w.fields v).bind (·.lookup f) = some ty → w.copies ty = false → w.hasDrop v = true →
      Source K w h s (.ret (.field x f)) (.fault (.reject "values.open.owned")) s

end Reference.Shared
