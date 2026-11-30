# Error index

Every error the compiler reports has a code and a page here, `Pnnnn.md`,
saying what it means and how to fix it. `proverb explain Pnnnn` prints the
same page. What a diagnostic must contain is in
[design/diagnostics.md](../design/diagnostics.md). Codes below P0100 are the
parser's; P0100 to P0199 are name resolution's.

## A page

````markdown
# P0204: an index may be out of bounds

An element is read or written at an index that is not known to be less than
the length.

```proverb reject P0204
fn first(v: &Vec<u32>) -> u32 { v[0] }
```

Prove the bound, or test for it:

```proverb check
fn first(v: &Vec<u32>) -> Option<u32> { if v.len() > 0 { Some(v[0]) } else { None } }
```

Enforces: [ops.split](../spec/06-operations.md)
````

- The title is `# Pnnnn: <meaning>`.
- At least one `proverb reject Pnnnn` example shows the error, and each
  example that fixes it is `proverb check`. `cargo xtask check` runs every
  example through the stages that exist: a `reject` example must be
  reported with its page's code and no other, and a `check` example must
  be accepted. An example of more than one file starts each file with a
  line `// file: package/directory/name.prvb`.
- The page links the rules the error enforces. One rule may be enforced by
  several codes, and one code may enforce several rules.

## Codes

A code is `P` and four digits. Codes are permanent and never reused; a code
no longer reported keeps its page with a `- **Status:** retired` line.
`cargo xtask check` requires a page for every code an example expects.
