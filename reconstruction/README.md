# Recovering individual zeta ordinates from sparse zeta ratios

Ali Reza Motavalli · v1.2.0 · 14 December 2026

See the [rank theorem](../papers/Recovery.pdf) and its appendix for the precise Lean statements. The unchanged Lean modules import the local mathematics in [the v1.1.0 base](https://github.com/alirezmota-zo/zohre-identity/tree/e075d8fdaba09e4b8345a1b2930569652350c0e9/lean).

## What is proved

Fix a nonnegative integer `k`. The target is the positive imaginary part of nontrivial zero number `k+1`, ordered by height and repeated with analytic multiplicity. The formal theorem uses the Riemann hypothesis (RH) to identify the real part and to express the paired product in terms of the ordinates. It needs neither a simple-zero assumption nor a bound on gaps between distinct zeros.

For each positive integer scale `M`, the mathematical procedure tests the grid `0, 1/M, …, M`. It takes the least passing grid point. The error is at most `2/M` on every successful scan. A scan succeeds once `M` is at least the ordinate plus one. No target data are needed to recognize a pass. For an error below ε, begin at any integer greater than 2/ε and increase the scale until a pass. The conventional zero returned by the definition on a failed scan has no accuracy certificate.

Each trial uses finitely many **separate** factors from one of the following sequences, for m = 1, 2, … .

| Input stream | n in the prime product | Equivalent input |
| --- | --- | --- |
| Family I | 2m² | The zero products for the first progression |
| Family II | 12m² − 1 | The zero products at even parameter 2m in the second progression |

The measurements are −log Pₙ with Pₙ = ζ(n+1)/ζ(n), or the corresponding W values with explicit calibration. The second proof uses family I expressions as templates and replaces all of their sample reads. It consumes only family II data. The rational constants PₙᵉW alone are not the input of either theorem.

The analytic argument in Section 3 extends the interpolation to unbounded sets of integer indices. Lean covers the two specific sequences. The proof concerns the zeta function and uses its arithmetic structure. It does not assert uniqueness for arbitrary point sets giving the same products.

## Navigating the Lean code

All local theorem names below are in `Zohre.Recover`.

| Step | Main declarations |
| --- | --- |
| Recover log ζ from sparse measurements | `Form.stable`, `sample_sum`, `predict_error`, `predict_error₂` |
| Convert zero products using even special values | `family_input`, `family_input₂` |
| Obtain shifted power sums and polynomial sums | `spectral`, `moments_good`, `estimate_good` |
| Prove the rank test, existence and uniqueness | `test`, `exists_rank`, `rank_of_index`, `unique_rank` |
| Bound the error on a successful scan and prove eventual success | `certify`, `complete`, `arbitrary` |
| Bound log-sample tails from primes up to N by 4/N | `prime_error`, `prime_error₂` |
| Transfer the calculation to family II | `translate_error`, `ready₂_accurate`, `second` |
| Account for evaluation errors and assemble both results | `Ready`, `Ready₂`, `finish`, `both` |

The local source target is

```lean
theorem Zohre.Recover.both (rh : RiemannHypothesis) :
    Zohre.Recover.Reconstruction ∧ Zohre.Recover.Reconstruction₂
```

The last declaration in the combined export expresses

```lean
theorem Zohre.Recover.reconstruction :
    Zohre.Recover.Reconstruction ∧ Zohre.Recover.Reconstruction₂ :=
  Zohre.Recover.both riemannHypothesis
```

The final application uses the external theorem provided by [the readable grh-lean development](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh). See [the verification files hosted by Andrew Sutherland](https://math.mit.edu/~drew/shortgrh/). This work gives no independent proof of RH.

## Verification record

* The two original modules were built in separate Lean 4.35.0 processes against the pinned development and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The logs are [verification.log](certificate/verification.log) and [second.log](certificate/second.log). The reports for the local theorems list only `propext`, `Classical.choice` and `Quot.sound`.
* The [release rerun](certificate/release-local.txt) confirmed the local result. The checker shipped with Lean 4.35.0 independently accepted 63,441 declarations in the local export, with RH as an input. See [the independent checker log](certificate/local-con-ron.log) and [the second run with the included local-check script](certificate/repeat-local.log). Its verdict covers both reconstruction implications.
* The local proof was exported with `leanexport Second -- Zohre.Recover.both`. The linking script resolves the shared names, checks the RH export digest and axiom list, reindexes the required extra expressions, rejects new axioms and writes the final application. [The linking log](certificate/link.log) counts 2,053 additional constants before the final application. A constant count and a checker declaration count measure different things.
* [The input digests](certificate/digests.txt) are SHA-256 values of the decompressed files. [The regeneration log](certificate/regeneration.log) records a fresh link from the full RH export and the local export. The supplied extension is only the extra fragment. It requires the exact upstream input.
* The [combined check](certificate/combined-con-ron.log) accepted 218,596 declarations, including the final application of the local theorem to the external proof of RH. This run used the stock Lean 4.35.0 con-ron binary with two workers. A separate memory allocation helper paged some large data areas to temporary files on this machine. The [unfiltered log](certificate/combined-raw.log), [runtime record](certificate/run-environment.txt) and [paging helper source](certificate/paging.c) document that environment. The replication script uses the standard allocator with the same proof inputs.
* Local validation did not include a full rebuild of the upstream RH source tree or a replay of that full tree with Lean’s standard kernel. The scripts below collect the steps for use on a fresh computer. The shell scripts passed syntax checks. The local checker script ran successfully. The actual run used a prepared checkout and dependency cache. The network bootstrap was not rerun end to end.

## Reproduce the checks

Use Linux, the pinned toolchain in `lean-toolchain`, Bash, Python 3, zstd, Git, curl and sha256sum. On a fresh machine install the toolchain with elan. The combined check reads several gigabytes uncompressed. Use a machine with ample free RAM or swap.

```sh
(cd .. && sha256sum --check SHA256SUMS)
elan toolchain install leanprover/lean4:v4.35.0
bash certificate/check.sh
```

This fetches the pinned readable export from MIT, verifies both decompressed digests, and runs `con-ron --verified` on their concatenation. You can instead provide a local copy as the first argument. For source builds use

```sh
bash build.sh
```

The script creates a temporary checkout, checks the exact base commit, fetches the Mathlib cache and builds the two files. It exports the local proof, compares its uncompressed digest and independently checks it with `con-ron --verified` with one worker. To regenerate the extension as well, install Python’s `orjson` in an environment of your choice, then run

```sh
bash build.sh certificate/readable-solution.ndjson.zst
```

The optional path regenerates the extension and compares its uncompressed SHA-256. A byte mismatch requires investigation. The combined proof checker is a separate step. To typeset the [rank paper](../papers/Recovery.tex), run `pdflatex Recovery.tex` twice from the `papers` directory with Latin Modern fonts installed.

## Numerical scope

The formal construction uses mathematical reals and provides sufficient tolerances for any implementation meeting them. It contains no executable interval arithmetic backend. At k = 0 and M = 16 the prescribed polynomial recurrence alone takes 3,984,093,690,103,808 iterations per trial. No zero was computed by running the full reconstruction.

The [companion calculation](../papers/Two-Zeros.pdf) bounds the first two ordinates using twenty products from both families. The [scripts and primitive integer vectors](../checks) implement these separate arguments using exact arithmetic and Arb intervals. Those numerical arguments are outside the Lean development.

Ali Reza Motavalli posed the reconstruction problem and accepts responsibility for this work. OpenAI's ChatGPT developed the construction, proofs and Lean modules. The release revision used Codex (GPT-6) on 14 December 2026.
