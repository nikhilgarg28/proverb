import Reference.Unfolding
open Reference.Unfolding

def main : IO Unit := do
  let modules : Array Module := #[⟨0,none⟩,⟨0,some 0⟩,⟨0,some 0⟩,
    ⟨1,none⟩,⟨0,some 1⟩,⟨1,some 0⟩]
  let request : Request := {
    modules,caller := ⟨1,some (.declaration 7)⟩,
    owner := ⟨0,some (.declaration 7)⟩,
    explicitBody := true,checkedPure := true,namedCall := true }
  let cases : List (String × Request × Bool) := [
    ("descendant implementation",request,true),
    ("same module",{request with caller := request.owner},true),
    ("grandchild",{request with caller := ⟨4,some (.declaration 7)⟩},true),
    ("sibling",{request with owner := ⟨2,some (.declaration 7)⟩},false),
    ("parent",{request with caller := request.owner,owner := request.caller},false),
    ("another unit",{request with caller := ⟨3,some (.declaration 7)⟩},false),
    ("malformed cross-unit parent",{request with caller := ⟨5,some (.declaration 7)⟩},false),
    ("unrelated receiver",{request with caller := ⟨1,some (.declaration 8)⟩},false),
    ("model and runtime carrier",{request with caller := ⟨1,some (.structuralModel 7)⟩},false),
    ("free caller cannot open member",{request with caller := ⟨1,none⟩},false),
    ("free helper in ancestor",{request with caller := ⟨1,none⟩,owner := ⟨0,none⟩},true),
    ("default has no body authority",{request with explicitBody := false},false),
    ("unfinished body",{request with checkedPure := false},false),
    ("indirect call",{request with namedCall := false},false),
    ("primitive identity is not a declaration",{request with caller := ⟨1,some (.primitive 7)⟩},false)]
  for (name,r,expected) in cases do
    unless permits r == expected do
      throw (IO.userError s!"{name}: incorrect body access")
  IO.println s!"{cases.length} logical unfolding access cases passed"
