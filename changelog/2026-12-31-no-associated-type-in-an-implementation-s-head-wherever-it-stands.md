# No associated type in an implementation's head, wherever it stands

2026-12-31

- The type checker already refused `impl Named for Any<|S: Flag| -> (Ptr<S>, <u8 as Tr>::Out)>`. The core missed an associated type inside a trait value type
  or inside a type of the logic such as `Snap<..>`. With a second implementation for the type written out, one type had two implementations, and a core
  program written by hand proved `1 === 2`. An associated type of the type that the trait value hides, `S::Out`, may still stand there.
