# What do unsafe casts in Rust crates actually need?

Can one proof about a storage image and the obligations it carries explain the operation at a real call site? **Sometimes.** An especially useful dividing line is whether the caller already has authority over precisely the storage in question.

Read the [86 observations with links to source](observations.md). The classification describes the operation at the anchor, including the immediate safety condition. It makes no judgment about soundness of the crate or about every operation nearby.

## Method

I sampled released Rust source independently of RFC 0111's catalog. I chose cast libraries, then consumers and adjacent systems where the same low-level spelling has a different purpose. Examples include archives, parser and text libraries, containers, concurrency, futures, platform interfaces and compile-time assertions. I used the Cargo cache and crates.io archives, scanned `src/**/*.rs` and read selected call sites in context, including code behind target and feature flags. I kept counterexamples, trait declarations and negative controls. I assigned one primary route per site according to the strongest extra requirement I found.

[Archive hashes](archives.sha256) fix all 48 releases. The scan finds 2,012 candidate lines in 1,435 Rust files. Its broad expression in [check.py](check.py) includes pointer casts, `from_raw_parts`, `assume_init` and `transmute`. It skips whole-line `//` comments. It also hits declarations and tests, misses macro expansions and other spellings, and can find many sites in one function. The 86 selections are purposive, including manually located sites outside this search. These counts give neither prevalence nor a coverage percentage.

The [source ledger](operations.tsv) records the operation, precondition and route. [Route groups](routes.txt) feed the report. To reproduce from this directory, with Python 3 and an empty cache or a directory of Cargo archives, run

```sh
python3 check.py /tmp/repr-crates --fetch
python3 check.py /tmp/repr-crates --context 8
```

This checks hashes, archive membership, source anchors, unique selections, counts and report freshness, without running crate code. Use `--write` only to regenerate the report after editing the ledger. Classification is human analysis. Lean checks the **family laws** linked below. Instantiating each law for the actual Rust layouts, validators, allocator and borrow discipline would be a separate verification project.

## Results and proof obligations

| Group | Sites | What the evidence buys |
|---|---:|---|
| Direct | 33 | A move or a loan, once the ordinary layout, validity and access premises hold. |
| Composed | 10 | An additional bounded copy or exclusive allocation operation. |
| Protocol | 17 | A separate proof about the surrounding state or the origin of a capability. |
| Gap | 22 | An essential guarantee outside the modeled fragment. |
| Control | 4 | No executed cast at this anchor. |

[Sites.lean](../Sites.lean) adds `checkedSlice`, `regroup`,
`misaligned`, `spareByte` and `needsRange` for five obligations drawn
from these sites. The first two reuse arbitrary element certificates.
The last three show why address, capacity and relative range evidence
cannot be dropped.

### Direct

| Route | Sites | Witness or remaining input |
|---|---:|---|
| bits | 5 | [`allBits`](../Cases.lean) and [`viaBytes`](../Recovery.lean) cover complete initialized representations. Supply the actual target packing. Rounding and swapping still compute. A move consumes its source once. |
| check | 3 | [`restoreProof`](../Decode.lean) and `parse` require the actual discriminant or refinement. A default or inactive payload needs an explicit encoding. |
| emit | 1 | `emit` requires an exact initialized data image and no protected part. `paddedNoBytes` demonstrates the limit. |
| view | 8 | [`Carries.read`](../Transport.lean) uses the existing loan. PR 914's `ByteCuts.middle`, `tryRun_sound` and `cut_spec` supply range and address conditions. Require a valid element at each position. |
| mut | 9 | `byteLens` and [`fieldWrite`](../HeapPatch.lean) require every permitted write to be readable back. Split loans still require separation. |
| text | 2 | PR 914's `ByteScalars.text_fits` handles the text extent. Supply a UTF-8 proof for the live range and preserve it on edits. This is no proof of a particular UTF-8 validator. |
| shape | 3 | [`BasisKit.same`](../Structural.lean) and [`structural`](../Mutable.lean) preserve the nominal leaves, count and reverse obligation. Static identity must include all type parameters. |
| zero | 2 | `zeroed` needs validity of this particular zero pattern. Producing zeros in storage is a separate write. |

### Composed

* **load (6)**. The unaligned reads in bytemuck, bytecheck, zerocopy, flatbuffers, memchr and hashbrown need a bounded copy. [`load`](../Cases.lean) gives a machine read with alignment one and a value proof given initialized bytes, validity and bounds. It grants no reference at the source address. The caller must have read access.
* **owner (4)**. bytemuck's Box and Vec, smallvec's spilled storage and bumpalo's unsizing require consuming the old owner. [`changeStride` and `Table.owned`](../Owned.lean) separate live prefix, capacity and exclusive cell. Supply metadata and a compatible allocator, deallocation layout and destructor protocol. The proofs do not implement these containers.

### Protocol

* **raw (4), address (1), tag (2)**. A pointer projection needs the allocation and range evidence. A number can name an address without granting access. `Tagged.get_set` gives a bit law only. Retain the original provenance separately through masking and restore the original address before use.
* **init (4)**. Model the initialized prefix or bitmap and a write-only grant. The I/O or construction code must advance it. Read only after promotion. Treating a hole as an arbitrary initialized byte would contradict `noReadHole`.
* **graph (4)**. rkyv's local root view is a direct case once validated. Its subtree check, relative-pointer resolution and Vec traversal additionally need bounds relative to the right allocation, live storage, validation state and, for edits, exclusivity across reachable ranges. A visited set or a format-specific order can discharge traversal obligations. A proof for the root alone cannot.
* **external (2)**. Mapping lifetime and freedom from competing writes, or a socket length and initialization promise, must come from the operating-system interface.

### Gaps and what would close them

| Route | Sites | Missing evidence and disposition |
|---|---:|---|
| life | 7 | Yoke, owning_ref and async buffers need an owner-bound or suspended loan that can be safely reopened. [`noExtend`](../Recovery.lean) excludes changing the scope label. A shorter reborrow may solve a particular use through the borrow rules. |
| atomic | 3 | Establish synchronization, publication, reclamation and legal access mode first. Reinterpret a privately loaded value afterwards. |
| abi | 3 | Waker, vtable and dynamic-symbol layouts or call conventions need a specified ABI and a typed producer. Use the producer's API when layout is private. |
| pin | 1 | A structural pin projection must prove address stability through moves and destruction. Keep the original pin. |
| shared | 3 | Rc/Arc conversion needs a control-block invariant shared by all aliases, including weak handles and the last drop. Exclusive retyping alone is insufficient. |
| dst | 3 | Arbitrary wide pointers and trailing records need a metadata, extent, alignment and destruction contract. The experiment handles explicit counts and fixed prefixes. |
| simd | 2 | Provide target-certified lane order, alignment, representation and feature conditions before applying the ordinary image law. |

Controls are static_assertions' type check, the public ref-cast trait declaration and source anchors in tinyvec and zerofrom. Generated implementations are outside the sample.

A useful acceptance test for any extension is to supply its extra evidence **before** calling the ordinary rule, then try removing it. A tag without provenance, a dead buffer with matching bytes or a second owner still capable of destruction must remain unusable.
