import Reference.Validity.CharterResults

/-! Proof and permission outputs of carry, followed by replay.
0 names the validity proposition, 1 is a different proposition.
The share identity includes its carrier, asset and stake. Returning
an unbound proof installs the fact in this block only. -/
namespace Reference.Validity.CharterReplay
open ContractList ContractColumns ContractOutputs CharterResults

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
def carry : Signature Output :=
  [(.exposed (some 1),.fact 0),(.exposed (some 2),.permission 3 (.atom (.permission 5)))]

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
def replay (args : Args Nat) (source : Source) : Except Unit Nat := do
  let dst ← ((ContractOutputs.pipeline carry .direct []).check args).mapError fun _ => ()
  CharterResults.check dst 0 source

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem available (args : Args Nat) (dst : List Local)
    (ok : (ContractOutputs.pipeline carry .direct []).check args = .ok dst) :
    replay args .implicitProof = .ok 0 ∧ Known dst 0 ∧
      ∃ n, (.permission 3 (.atom (.permission 5)),n) ∈ dst := by
  have bound := (returned ..).mp ok
  have learned := (CharterResults.learned ok 0).mpr (.inl (.head _))
  obtain ⟨xs,align,h⟩ := bound
  have held : Output.permission 3 (.atom (.permission 5)) ∈ xs.map Prod.fst := by
    rw [align.1]; exact .tail _ (.head _)
  obtain ⟨⟨q,n⟩,m,e⟩ := List.mem_map.mp held
  change q = _ at e
  subst q
  refine ⟨?_,learned,n,(present h _).mpr (.inl m)⟩
  rw [replay,ok]
  exact (checked dst 0 .implicitProof 0).mpr ⟨learned,rfl⟩

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem explicit : replay (.named [(1,7),(2,8)]) (.written 0) = .ok 0 := rfl

/- At the projection on learned facts a positional wildcard and
   a fresh proof binder leave the same proposition available. -/
-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem wildcard : replay (.positional [7,8]) .implicitProof = .ok 0 := rfl

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem sparse : replay (.named [(2,8)]) .implicitProof = .ok 0 := rfl

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem twice : replay (.named [(1,7),(2,8)]) (.written 0) = .ok 0 ∧
    replay (.named [(2,8)]) .implicitProof = .ok 0 := ⟨explicit,sparse⟩

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem wrong : replay (.named [(1,7),(2,8)]) (.written 1) = .error () := rfl

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem block (env : List Local) (absent : ¬ Known env 0) :
    let decl : Signature Output := [(.exposed (some 1),.fact 0)]
    (ContractOutputs.pipeline decl .direct env).check (.named []) =
      .ok ((.fact 0,none) :: env) ∧
    CharterResults.check ((.fact 0,none) :: env) 0 .implicitProof = .ok 0 ∧
    (CharterResults.stage env 0).check .implicitProof = .error () := by
  refine ⟨all_unnamed _ _ _,(checked ..).mpr ⟨⟨none,.head _⟩,rfl⟩,?_⟩
  rw [Stage.errors]
  exact fun ⟨_,h⟩ => absent h.1

end Reference.Validity.CharterReplay
