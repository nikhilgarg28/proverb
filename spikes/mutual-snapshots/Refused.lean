-- Groups that Lean's kernel refuses. Each has its reason.
structure Bx (T : Type) where v : T

-- different parameters
mutual
inductive E1 (A : Type) | lit (x : A) | s (x : Bx (S1 A Nat))
inductive S1 (A B : Type) | e (x : Bx (E1 A)) (b : B)
end

-- the other member at changed arguments
mutual
inductive E2 (A : Type) | lit (x : A) | s (x : Bx (S2 A))
inductive S2 (A : Type) | e (x : Bx (E2 (A × A)))
end

-- a member left of an arrow, though each type alone looks harmless
mutual
inductive E3 | s (x : Bx S3)
inductive S3 | f (g : E3 → Nat)
end

-- a proof field of one member about a value of the other
mutual
inductive E4 | lit (n : Nat) | s (x : Bx S4)
inductive S4 | e (x y : E4) (h : x = y)
end
