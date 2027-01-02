# Review of the Rust printer, step 1 (PR 1365), paused 2027-01-02

Read in full. The structure is sound: it prints from checked trees, refuses
unknown operations and publishes safely. Evaluation order of assignments and
the default type of integer literals match Rust in the spec. The programs in
this folder have **not run yet**. From the worktree root:
`job run --fit --cores 2-4 --mem 6G --time 60m -- sh scratch-review/run.sh`

Found by reading, certain:

1. `module` drops every private `use` and writes `crate::util::coding::fixed32(..)`
   where the source says `fixed32(..)`. RFC 0248 keeps names. Keep the import.
2. `#[allow(dead_code)]` on each internal function is noise. One attribute at
   the crate root keeps `rustout.stable`.

Suspected, for the programs to confirm:

3. `comments`: a comment at the end of a line moves below it and then seems to
   belong to the next statement. One inside an expression moves after it. The
   report doesn't list either as displaced, which `rustout.report` asks for.
   Blank lines between statements are lost.
4. `comments`, `lastdoc`: the `///` text of an erased item is printed without
   the item, so it joins the next item's documentation, or is an error at the
   end of a file.
5. `names`, `kw`: renamed imports, and Rust keywords used as names. They should
   give a clear refusal or a raw identifier, not rustc's error.
6. `ints`, `wide`, `order`: literal types and evaluation order should agree
   with the C output.

Next: run them, fix 1 to 5 in PR 1365, then step 2 (the whole LevelDB port).
