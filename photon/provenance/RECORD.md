# Inputs for the conductor-four specialisation

Frozen on 14 December 2026, Melbourne time. The only external zero-location theorem used in the note is `LFunction_eq_zero_re` of the shorter GRH project. The finite computation uses a separate published counting estimate. No claim depends on the statement of an extended hypothesis for general number fields.

## Source identity

- Levent Alpöge, [original announcement](https://alpo.ge/remark.pdf), 20 November 2026. [MIT record of the original project](https://math.mit.edu/~drew/grh/). Background.
- Luke Sernau and collaborators, [shorter proof](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207), published 25 November 2026. The repository credits Alpöge and describes the role of collaborators and AI.
- A. V. Sutherland, [MIT verification page](https://math.mit.edu/~drew/shortgrh/), updated 27 November 2026. Read the entries for the compact proof. The two projects are related. Treating the releases as independent evidence would double count.
- [Proposition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Statements.lean) and [term](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean). The main source introduces the theorem as `LFunction_eq_zero_re : DirichletLZerosOnLine`. The proposition quantifies over all natural moduli with a `[NeZero N]` instance, all complex Dirichlet characters modulo N and all complex arguments in the open strip that are zeros. The required conclusion is equality of the real part with one half.
- [Source tarball as downloaded](https://codeload.github.com/lsernau/grh-lean/tar.gz/72fead10). Its top directory depends on the abbreviated reference in this URL. Regenerated tarballs can have different container bytes. The published per-file manifest is a separate check. All 1,625 entries of [source-files.sha256](https://math.mit.edu/~drew/shortgrh/source-files.sha256) passed. See `logs/source.log`.

| Item | SHA-256 |
| --- | --- |
| Source archive | `6c67ba7c05d2aca3c074f199baff368e3569251230ae51dcfb6f0533bbe9c36d` |
| Manifest for the two source editions | `cd537287df9d0580afa93fcf7237370967520295f38075805964e4d4bbb9f1f8` |
| Compact src/Statements.lean | `79ef7ca776e42abe1f46caee13ea09bd19f1e2d0b1620d8d5d200258f33b47bf` |
| Compact src/Main.lean | `e831c518e29e2f1bc06965cda6fed7a8ea77740915c64fdbb96639126ff1c013` |

## Toolchain and proof terms

- [Lean v4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0), release commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Both the local project and the external project specify this revision.
- MIT [compressed hash list](https://math.mit.edu/~drew/shortgrh/SHA256SUMS), [uncompressed export hash list](https://math.mit.edu/~drew/shortgrh/exports.sha256) and [compact proof term export](https://math.mit.edu/~drew/shortgrh/compact-solution.ndjson.zst). The files in this directory named SHA256SUMS, exports.sha256, source-files.sha256 and compact-standalone-con-ron.log are reference records from that site. The top-level SHA256SUMS covers this review package. The top-level logs/linked.log comes from our combined run.
- Both hashes of the external proof export were recomputed locally. Its 5,172,274,528 decoded bytes are retained unchanged as the prefix of the checked stream. The public package supplies the sources and the commands to regenerate the suffix. An offline run needs the Lean dependencies and the external prefix. The compressed suffix digest below identifies the earlier reference run. The scripts compare the decoded bytes.

| Item | SHA-256 |
| --- | --- |
| Lean Linux x86-64 release tar.zst | `7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d` |
| Linux x86-64 con-ron | `60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8eec` |
| Compact export compressed | `d558294b0c2c659b76118cc8af8aa24c42464a22e1c0180440fa46997a4518c3` |
| Compact export decoded | `ab7b4223b9bd748a1aa68bdb63afb6d6264121fc834aadba7ba3d3796c32115b` |
| Local export, before relocation | `e31d7fb770f3c46d2609fadd66d63354d725e7f068513963e1b6fe7ae90f7bc7` |
| Reference suffix compressed | `0c005d4ecb26b7e93924086bcb38279febf1929e50cac3ef90037299715bfa6c` |
| Local suffix decoded | `2347a4dcb8ad9729e94f28d43b13df98dae570fe1f5d047d5f769c6ed8f4a8c3` |

## Interface audit

The pinned export has 204,583 declaration records. Name index 1356750 denotes a theorem with a proof value, `LFunction_eq_zero_re`. Its type is the proposition above. The local exporter walks the dependencies of `Zohre.Beta.reduce`, skipping shared names. This saves duplication. Those references have to typecheck against the declarations in the actual incoming stream. No local axiom declarations are appended.

The linker relocates the local indices. Offsets are 1,356,766 for nonzero name indices, 13,274 for nonzero level indices and 93,313,601 for zero-based expression indices. The last six lines of the decoded suffix introduce the new name, reference the target, function and argument, form the application, then declare a theorem with that value. The application has no placeholder. Its result contains an unconditional line assertion and a thermodynamic implication with hypotheses enumerated in A4.

The linked checker verified 204,583 external records, 152 local dependency records and one final theorem in one stream. This is a proof-term import. No claim is made of a fresh source build of all external modules. An auditor can separately rebuild the external project and use `link/MainImport.lean`. Read the theorem types as well as the acceptance line. The program checks the stream it receives. A reader still has to identify the mathematical content of the definitions and assess the physical model. Checksums identify bytes and do not attest authorship or refereeing.
