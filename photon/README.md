# A sharp projection bound for compensated products

**Ali Reza Motavalli** · Independent researcher · Revised 26 December 2026 · Mathematical physics and analytic number theory

[Paper](../papers/Photon.pdf) · [Supplement](../papers/Photon-Supplement.pdf) · [Verification archive](https://github.com/alirezmota-zo/zohre-identity/releases/download/v1.4.0/Photon-Verification-v1.4.0.zip) · [Archived v1.3.0 code and proofs](https://github.com/alirezmota-zo/zohre-identity/releases/download/v1.3.0/Photon-Verification-v1.3.0.zip) · [Original publication](https://github.com/alirezmota-zo/zohre-identity/releases/tag/v1.3.0)

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

The paper and proof supplement include the earlier AI disclosures. OpenAI Codex assisted with this editorial revision. The versioned archives above retain the original files.

## The projection bound

A thermal calculation between ideal conductors gives an exact product over the complex zeros of Dirichlet beta. A separate sharp inequality bounds the change in that product when each point is moved horizontally to the centre line. The core multiset has $t\ge H\ge 3/2$ and summable inverse squared heights. The optional extension in Theorem 2 permits finitely many centre-line points with $0<t<H$. Their common positive factors cancel and their weights vanish. The refined estimate and the variable shift are written proofs.

## Abstract

At the temperature for which the thermal length equals twice the separation of two perfect conductors, we evaluate the entropy and a linear combination of entropy and heat capacity. A chosen normalisation pairs the two values into a product over the complex zeros of Dirichlet beta. This identity requires no hypothesis on their real parts. For arbitrary point multisets in a strip, we give sharp bounds for the logarithmic error of projection onto the centre line, including a refinement that retains both coordinates. An external machine-checked Dirichlet theorem makes this error zero for beta. We treat that input as unrefereed and state separately what follows from finite computations.

## Paper resources

| Resource | Contents |
| --- | --- |
| [Main paper](../papers/Photon.pdf) · [LaTeX](../papers/Photon.tex) | Theorems 1–3, the external input for Corollary 4 and the physical interpretation. |
| [Supporting proofs](../papers/Photon-Supplement.pdf) · [LaTeX](../papers/Photon-Supplement.tex) | Analytic details, computational certificates and 26 Lean statements with their hypotheses. |
| [Lean reduction](BetaBridge.lean) · [linked term](link/MainImport.lean) | Specialisation to the character modulo four and the external theorem interface. |
| [Provenance](provenance/RECORD.md) · [checker log](logs/linked.log) | Pinned external inputs and proof-term checks. |
| [Numerical checks](check-numbers.sh) · [results](logs) | Zero count, isolation, products, exact inequalities and adversarial tests. |
| [Checksums](SHA256SUMS) | Hashes for this directory and the four paper files. |

The free-field calculation retains bulk radiation. The observable was chosen to pair the two classical lattice evaluations. The zeros do not label photon modes. Theorem 1 uses the full complex zeros. The all-height input is used separately in Corollary 4. The formal checks cover the reductions specified in the supplement. See the written analytic proofs in S1–S11.

Ali Reza Motavalli posed the question. OpenAI's ChatGPT assisted with the derivations, writing, code and computational checks. External projects retain their own authorship. No priority claim is made.

## 1. Check integrity and exact arithmetic

Run the commands in this guide from the **photon** directory of the checkout or the extracted ZIP. Use Bash and keep the sibling **papers** directory in place. Hashes identify the contents of this specific copy. They do not authenticate an author.

```bash
sha256sum -c SHA256SUMS
python3 polynomials.py
python3 sharp.py
python3 gradient.py
python3 example.py
python3 rational.py
```

On macOS the first command can use `shasum -a 256 -c SHA256SUMS`. The shell scripts for the external export use the GNU utilities. The recorded numerical run used CPython 3.12 and python-flint 0.9.0 with FLINT 3.6.0. The five commands above require only the standard library. The gradient proof takes 36 rational rectangles for x and the entire displacement interval. Its prefix minima give a lower bound for every allowed shift after the change of variable in S10.

## 2. Reproduce the contour count and numerical tests

```bash
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements.txt
bash check-numbers.sh
```

The fresh pass finds candidates, counts zeros independently by change of argument, certifies signs at 406 endpoints, proves isolation using the count and encloses the omitted part of the product. The seeded pass repeats certification using the supplied guesses. The guesses are dispensable. The published claims assume correct ball enclosures by FLINT and the log-gamma branch on the right half-plane. The two beta interfaces call into the same library.

The controls reject a list with an omission, duplication, permutation, out-of-range entry or a perturbation of size 10^(-130). The original numerical tests run on displaced points, reflected pairs, endpoints and a small-height counterexample. The additional script `stability_checks.py` uses 460 decimal digits for 320 cases. Its corner slopes are evaluated by differentiating the rational and log expressions in the squared coordinates. Each test point is evaluated through a complex product factor. These tests check the algebra. The continuum proof is in §6 and S10.

## 3. Rebuild and check the six local modules

Use Lean 4.35.0, Lake and the checked-in manifest. With elan installed, the lean-toolchain file selects the release. The first invocation requires network access unless the dependencies and cache already exist. Allow several gigabytes of disk for the toolchain and imported modules.

```bash
lake exe cache get $(awk '$1 == "import" && $2 ~ /^Mathlib[.]/ {print $2}' *.lean | sort -u)
bash check-lean.sh --fresh
diff -u logs/statements.txt build/statements.txt
bash test-withheld.sh
```

The script compiles modules in order, runs the ordinary Lean module checker, checks the printed axiom lists and writes the theorem types. The optional final replay uses a new kernel environment and checks the dependencies of all 26 selected roots. `logs/direct.log` is the transcript of the six module checks and the fresh replay run locally using the pinned compiled imports. The six compilation logs are provided separately. The reference replay used two workers and the script defaults to one for lower resource use. Both checks use Lean's kernel.

The replay driver and exporter use environment inspection in metaprograms. They are outside the mathematical theorem declarations. The replay rejects unsafe or partial declarations and unexpected axioms in the selected dependency closure and compares proof terms and types. The three allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

### Negative control

The auxiliary file `link/Withheld.lean` is intentionally ill-typed at its last example. It is excluded from the six local libraries. The positive example supplies the premise. The next example attempts to present the unapplied reduction as the conclusion. `test-withheld.sh` checks the failure message. The recorded source-level test rejected the term of type AllDirichlet → Result when Result was required. See logs/negative.log.

The separate joint *positive* check completed. Two additional attempts to run the entire external stream with its final proof reference deliberately changed were killed before a verdict, so no negative result is claimed for the large stream. To isolate the same test without the large unused proof, we exported the entire local dependency closure of the reduction with an empty shared-name index. We then appended the failing theorem using the unapplied reduction as its value. In verified mode con-ron rejected the final declaration specifically for a type mismatch at zero-based position 54,694. The input consisted of 54,694 valid local records and the deliberate error. See logs/checker-negative.log. Recreate this smaller checker control after step 3 with `bash test-checker.sh` and the CHECKER variable set as below. The reference run generated the local-only export once with the included exporter, then passed its path as REPLAY_CONTROL. Neither negative test modifies the positive proof suffix.

### Scope

The fixed shift is covered by the Lean sharp comparison, including optimality and the rational lower estimate. The variable-shift generalisation, Theorem 3, the square-lattice special values, the analytic zero product and the proofs about the numerical calculations are mathematical arguments in the PDFs. Inspect the hypotheses in A1–A4 before quoting any formal result. The global line theorem alone does not give a thermodynamic value.

## 4. Check the external application

The public distribution contains readable source, the exporter, the linker, the digests and the verification record. It omits the two precomputed proof fragments. Complete step 3 first. The scripts reconstruct both fragments locally. The proof input from MIT is a separate download. For the full stream, 12–16 GB of available memory is advisable. Use the pinned Linux x86-64 Lean 4.35.0 checker with Bash, curl, zstd, sha256sum and Python 3.

```bash
bash check-source.sh
export CHECKER="$(lean --print-prefix)/bin/con-ron"
bash rebuild-link.sh
bash check-relocation.sh
bash check-linked.sh
```

The first script checks all 1,625 entries in the external source manifest. The rebuild fetches the 664,051,500-byte compact export, checks its compressed and decoded hashes, indexes its declarations and compiles the exporter using LeanExport. It reconstructs `build/local.ndjson` and `build/suffix.ndjson` and checks their SHA-256 digests. For offline use, give the source check an absolute path to the source archive and the rebuild and linked checks an absolute path to the compact proof export.

The relocation check reruns the linker with the archived offsets, compares the resulting bytes and checks the final six records. The linked check streams the decoded prefix and the locally reconstructed suffix to the checker. A successful reference run ends with `con-ron: accepted 204736 declarations (--verified)`. See [the checker log](logs/linked.log) and [the pinned inputs](provenance/RECORD.md). Matching digests alone establish byte agreement. The checker verifies the actual terms.

### Source alternative

The direct source counterpart `link/MainImport.lean` is included for auditors who have built the external compact edition. The reported result uses the exported proof terms and does not claim this source build was run. After step 3 and extraction of the matching external tree, set GRH to the absolute path ending in `grh-compact` and use

```bash
HERE="$PWD"
(cd "$GRH" && lake exe cache get && lake build Main)
(cd "$GRH" && lake env env LEAN_PATH="$HERE/build:$GRH/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)" lean "$HERE/link/MainImport.lean")
```

The only theorem application needed is `Zohre.Beta.reduce LFunction_eq_zero_re`. The separate proof of the conductor-four bridge and the definition of the conjunction appear in `BetaBridge.lean`.


## 5. Rebuild the PDFs and the ZIP

Use XeLaTeX with Latin Modern Roman, Latin Modern Math, Latin Modern Mono and DejaVu Sans. The sources list the required packages. Run the first command before retypesetting to build the release archive, `Photon-Verification-v1.4.0.zip`. Use a checkout of the v1.3.0 tag to reproduce the historical ZIP. A new TeX build can change PDF metadata and therefore the digests.

```bash
python3 package.py
cd ../papers
for f in Photon Photon-Supplement; do
    xelatex -halt-on-error -interaction=nonstopmode "$f.tex"
    xelatex -halt-on-error -interaction=nonstopmode "$f.tex"
done
```

The numerical logs were reproduced for this edition. The source comparison log omits the machine-specific temporary directory. The records of earlier formal checks are retained with their original run times.
