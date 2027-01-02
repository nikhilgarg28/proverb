/-- Whether a value of the type has a cell in it (`cell.holds`), not behind a
pointer. -/
partial def holdsCell (P : Program) (T : Ty) : Bool :=
  match T with
  | .tuple ts .. => ts.any (holdsCell P)
  | .array u _ => holdsCell P u
  | .named .. =>
    (cellOf P T).isSome || ((fieldsOf P T).getD []).any (holdsCell P ·.2) ||
      ((variantsOf P T).getD []).any (·.2.any (holdsCell P))
  | _ => false

