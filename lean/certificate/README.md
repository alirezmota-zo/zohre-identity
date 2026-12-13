# Certificate for the height formula

In v1.2.0 the Zohre Identity is the full complex-zero product, proved as `Zohre.companion` in [Factorisation.lean](../Zohre/Factorisation.lean). The historical identifier `Zohre.identity` below still names the height equality in Proposition 3.1.

## What is being proved

The target is the following closed Lean declaration. The exact source is [Final.lean](../Final.lean).

```lean
theorem Zohre.identity : Zohre.zohreProduct Zohre.rho = 8 / 15 :=
  Zohre.conclude riemannHypothesis
```

[Zohre.lean](../Zohre.lean) defines the product from the prime factors and positive imaginary parts. [Pairing.lean](../Zohre/Pairing.lean) defines the indexing of the actual zeros. [Factorisation.lean](../Zohre/Factorisation.lean) proves the criterion. [Combine.lean](../Zohre/Combine.lean) takes its reverse direction. The RH argument is supplied by a theorem from the [readable proof](https://math.mit.edu/~drew/shortgrh/).

## Recheck the combined proof

Use Lean v4.35.0 on Linux, Bash, curl, Python 3 and the Zstandard command-line tools. Start in the `lean` directory. This command does not need a Mathlib build.

```sh
bash certificate/check.sh
```

To reuse an existing local copy, pass its absolute path as the first argument. The command verifies SHA-256 digests of the uncompressed inputs. It streams the two fragments together through the Lean distribution's `con-ron` checker in verified mode. It does not assume the last theorem as a premise. The initial download is about 574 MB and expands to 4,485,867,644 bytes before the extension. The stream is processed without writing the full decompressed file. The workflow was tested with two checker jobs. Set `JOBS=1` to use one.

The [recorded log](con-ron.log) is from the combined run. Read its final verdict and check that the process exits with status zero. The independent standard Lean kernel command below is an optional, slower second replay of exactly the same declarations. It requires space for the expanded file.

```sh
zstd -dc certificate/readable-solution.ndjson.zst certificate/zohre-extension.ndjson.zst > combined.ndjson
"$(lean --print-prefix)/bin/leanchecker" --from-export combined.ndjson
```

## How the last theorem enters the stream

The input is the exact readable solution export hosted at MIT. The local input is produced by `leanexport Zohre.Combine -- Zohre.conclude`. [splice.py](splice.py) translates indices in the local export to the combined name, universe and expression tables. It keeps the existing upstream declarations for shared constants, retains the additional local declarations and their reachable expressions, and refuses any new axiom. It then adds a closed application of two proof constants. The target is the body of the implication in the type of `Zohre.conclude`. Both constants have empty universe parameter lists. The proof checker validates the combined terms, including the application and its type. The link script is not a proof checker.

For this release, these are the relevant name indices in the combined export.

| Index | Name |
|---:|---|
| 2774 | `propext` |
| 3159 | `Quot.sound` |
| 5098 | `Classical.choice` |
| 328854 | `RiemannHypothesis` |
| 1425859 | `riemannHypothesis` |
| 1435898 | `Zohre.conclude` |
| 1435899 | `Zohre.identity` |

The final theorem has type expression 81221091 and value expression 81221114. The last five records can be inspected with `zstd -dc certificate/zohre-extension.ndjson.zst | tail -5`. The [link log](link.log) records both the external digest and the extra declarations. The compressed extension only has meaning following the pinned RH export.

## Regenerate from the local Lean sources

After building the local project and downloading the RH export as above, use a Python environment with `orjson`. The command regenerates the extension from the local source build and compares uncompressed bytes. The proof checker is independent of Python's reindexing code.

```sh
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install orjson==3.13.0
bash certificate/rebuild.sh
```

## Alternative source route

For a full build of the upstream readable proof and the local [Final.lean](../Final.lean) together, run `bash certificate/from-source.sh`. This fetches the exact upstream commit and may need substantially more time and memory. The local attempt at an upstream source rebuild ran into memory pressure. The verification record for this draft covers local Lean compilation and the combined export check. It does not claim a completed local rebuild of the 803 upstream source files or a local run of the optional whole-stream standard kernel replay.
