# Arithmetic tensor geometry · Binary incidence tensors

**Ali Reza Motavalli** · 14 December 2026 · Lean 4.28.0

[New paper](paper/Binary-Incidence-Tensors.pdf) · [Main Lean theorem](Binary/Precision.lean) · [Exact model](Binary/Model.lean) · [Verification transcript](verification.txt)

## Main result

Let $A$ be an $N$ by $N$ matrix over the field with two elements. Its columns specify sets of row labels. The last input $y$ chooses a column. The target equals one exactly when every earlier input belongs to that column's set. Equivalently, using the zero-one lift of each matrix entry,

$$
T_A(x_1,\ldots,x_{k-1},y)=\prod_{i=1}^{k-1}\bar A_{x_i y}.
$$

Pick $k\ge 2$, $n,q\ge 1$ with $N\le 2^n$. A representation uses $M$ rational products. Within each product the first $k-1$ sites share a table and the final site has its own table. The sum $Z$ lies on the grid $2^{-b}\mathbb Z$. The difference $T_A-Z$ consists of an integer multiple of $2^q$ and a real error of magnitude at most $2^{-q-kn}$ per entry. The formal definition also includes the implied squared Frobenius estimate. There is no bound on the heights of the local factors.

For $1\le M<N$ and $A$ invertible **over the two-element field**, the minimum feasible precision exists and satisfies

$$
\frac{N}{2M}(q+n)\le b_{\min}\le C_k\frac NM(q+n),
\qquad C_k=k+2(2k+4)(k-1).
$$

Putting $B_{\min}=\log_2 M+\log_2(1+b_{\min}/q)$ gives

$$
-1\le B_{\min}-\log_2 N-\log_2(1+n/q)\le\log_2(C_k+1).
$$

The choice $n=\lceil\log_2 N\rceil$ works for every $N\ge2$. At $M=N$ the minimum precision is zero, including the one-label case. The upper construction also works for singular matrices. Invertibility supplies the rank obstruction in the converse. No claim is made that the constructed precision is the exact minimum for $M<N$.

## Proof map

All new declarations are in the namespace `Discovery.Binary`. The shared prime and rounding lemmas are in [Upper](Upper).

| Result | Lean declarations |
| --- | --- |
| Target, errors and grid | [Model](Binary/Model.lean) · `Table`, `target`, `Wireless` |
| Product of zero-one entries and equivalence to the original diagonal model | [Endpoint](Binary/Endpoint.lean) · `target_product`, `identity_iff` |
| Threshold tensor testing whether every input is at most the last | [Order](Binary/Order.lean) · `order_det`, `order_target` |
| Cost and squared error for arbitrary sizes | [Tools](Binary/Tools.lean) · `schedule_cost`, `energy` |
| Encoding a complete row in residues, with only the last input selecting a group | [Construction](Binary/Construction.lean) · `row_pattern`, `block_rows`, `construction` |
| Rank obstruction, minor bound and precision threshold | [Converse](Binary/Converse.lean) · `slice`, `finite_converse`, `below`, `uniform_lower` |
| Explicit additive constants in the logarithmic bound | [Budget](Binary/Budget.lean) · `budget_window` |
| Attainment, both bounds, arbitrary size and endpoint | [Precision](Binary/Precision.lean) · `minimum_upper`, `precision_window`, `real_window`, `arbitrary_size`, `integral_iff`, `endpoint`, `order_window` |

## Papers and scope

| Paper | Verification status |
| --- | --- |
| [The precision cost of binary incidence tensors](paper/Binary-Incidence-Tensors.pdf) · [TeX](paper/Binary-Incidence-Tensors.tex) | The generalisation, including the lower and upper bounds and exact endpoint, is proved in [Binary](Binary). |
| [A Chinese remainder proof of the diagonal precision bound](paper/Theorem-5.1-CRT.pdf) · [TeX](paper/Theorem-5.1-CRT.tex) | [Theorem 5.1](Upper/Theorem51.lean) with explicit constants, logarithmic estimate and endpoint. |
| [The precision cost of a diagonal tensor](paper/Precision-Cost-Addendum.pdf) · [TeX](paper/Precision-Cost-Addendum.tex) | The original addendum is unchanged. Its status note predates the CRT proof. The conclusion of Theorem 5.1 now has a complete Lean proof by a different method. The curve and lifting argument is a written proof. The [packing step](Review/Bridge.lean) has explicit hypotheses. |
| [One network must carry every cut](paper/One-Network-Every-Cut-Parent.pdf) · [TeX](paper/One-Network-Every-Cut-Parent.tex) | The original parent paper is unchanged. The [combined graph statements](Discovery/Main.lean) retain four substantive inputs concerning minors, contraction, specialisation and the exact-copy cost comparison. Those hypotheses do not occur in the binary precision theorem. |

The papers use the [shared preamble](paper/common.tex). Run pdfLaTeX twice on the chosen TeX file from the paper directory to resolve its references.

## Reproducing the results

Lean 4.28.0 and Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365` are pinned. With elan, Git, Bash and Python 3.8 or later, run the following commands in the directory containing this README. The initial dependency download requires network access.

```sh
lake exe cache get
REPLAY=1 lake env bash verify.sh
python3 binary_examples.py
python3 examples.py
python3 check_interpolation.py
python3 check_two_layers.py
```

[verify.sh](verify.sh) compiles 39 modules from project sources in a fresh temporary directory with warnings treated as errors. [Audit.lean](Audit.lean) prints the formal models and selected statements, including the conditional graph theorems. It checks the axiom dependencies of 187 named public theorems, 25 in the binary section. Any dependency beyond `propext`, `Classical.choice` and `Quot.sound` fails the audit. Hypotheses are visible in the theorem types and must be assessed separately. The replay option invokes Lean's own kernel checker.

For an incremental build use `lake build`, followed by `lake env lean Audit.lean`. The local [rebuild and audit](verification.txt), [replay record](replay.txt) and [exact test results](tests.txt) are included. Check file integrity with `sha256sum -c SHA256SUMS` or `shasum -a 256 -c SHA256SUMS`.

The [binary examples](binary_examples.py) test 3,903,938 entries. They cover every invertible matrix of sizes 2, 3 and 4 at the listed parameters, plus selected invertible and singular matrices of sizes 5 and 8. These checks illustrate the construction. The Lean proof quantifies over arbitrary sizes.

## Contributions

Ali Reza Motavalli posed the research questions and requested the formalisation. OpenAI's ChatGPT assisted with the arguments, exposition, scripts and Lean code. This collection makes no claim of historical priority. The verification is specific to the printed Lean statements.
