# Arithmetic tensor geometry

**Ali Reza Motavalli** · 14 December 2026

How many independent binary entries can a sum of products encode when the output is read modulo an even number and only a finite number of fractional digits are retained?

## Papers

| PDF | Pages | Source |
|---|---:|---|
| [How many bits can a low-rank tensor carry?](paper/Tensor-Capacity.pdf) | 12 | [LaTeX](paper/Tensor-Capacity.tex) |
| [The precision cost of binary incidence tensors](paper/Binary-Incidence-Tensors.pdf) | 9 | [LaTeX](paper/Binary-Incidence-Tensors.tex) |
| [Writing independent bits at every tensor site](paper/Tensor-Sites-Supplement.pdf) | 8 | [LaTeX](paper/Tensor-Sites-Supplement.tex) |

[BibTeX citations for the three papers](paper/Papers.bib)

### Independent modulus and accuracy

Let $k\ge 2$ be the number of sites and $N=2^n$ with $n\ge 1$ the number of labels per site. The local rational tables have unrestricted height. Only the sum of the $M$ products must lie on the grid $2^{-b}\mathbb Z$. For even modulus $w\ge 2$ and pointwise tolerance $1/K$ with $K\ge 256$, put

$$
H=\max\{\log_2 w,\log_2 K\}.
$$

Corollary 4.3 of the capacity paper gives the following order of growth at fixed $k$ for the maximum number of entries on which every binary labelling is possible.

$$
\operatorname{VCdim}(\mathcal A_{w,K,M,b})
=\Theta_k\left(\min\{N^k,NM(1+b/H)\}\right).
$$

The upper bound permits grid outputs of complex border rank at most $M$. The proof uses two divisibility arguments. The matching lower bound constructs rational tables. For the special choice $w=2^q$ and $K=2^{q+kn}$, the supplement improves the dependence of the lower bound on $k$.

### Binary incidence

A binary matrix $A$ determines an array by taking a product of entries in a common column. Put $h=q+kn$. For $A$ invertible over the field of two elements and $1\le M\le N\le 2^n$, the minimum feasible precision satisfies

$$
N-\frac{N-M}{2k}\le M(1+b_{\min}/h)\le(8k-5)N .
$$

The paper also gives the exact product count for arbitrary binary matrices at $0\le b<h$ using the Smith factors of the incidence flattening.

## Proofs and verification

| Result | Lean 4.28.0 source or written proof |
|---|---|
| Polynomial witness, Lemma 3.1 | [lemma_3_1](Capacity/Line.lean) |
| Tolerance and combined upper bounds, Proposition 4.1 and Theorem 4.2 | [shattering_bound](Capacity/CapacityBound.lean) with the flag false and true respectively. See the [two obstructions](Capacity/Obstruction.lean). |
| Tensor and root mean square upper bounds | [tensor_combined_bound and canonical_shattering_bound](Capacity/Tensors.lean) and [rms_shattering_bound](Capacity/RMS.lean) |
| Binary incidence, Theorem 1.1 | [Wireless](Binary/Model.lean), [construction](Binary/Construction.lean), [converse](Binary/Converse.lean), [precision_window](Binary/Precision.lean) and [normalized_window](Binary/Normalized.lean) |
| Further results | Written proofs cover the constant conversion and matching lower bound in Corollary 4.3, the probabilistic results, the balanced flattening comparison, the Smith and extremal results in Sections 4–7 of the binary paper and the supplement. |

The [capacity statements](Capacity-statements.txt) and [binary statements](Binary-statements.txt) provide short extracts. The [capacity transcript](verify-capacity.txt) records 17 rebuilt and replayed modules and 42 audited theorems. The [binary and supporting transcript](verify-binary.txt) records 40 modules and 192 audited theorems. These counts include earlier supporting work. The audits check dependencies against the list of standard axioms consisting of propext, Classical.choice and Quot.sound. Hypotheses are part of the theorem statements.

## Reproducing the checks

From the directory containing this file, use elan, Git, Bash and Python 3.10 or later. The toolchain and [dependency manifest](lake-manifest.json) pin Lean 4.28.0 and Mathlib at commit 8f9d9cff6bd728b17a24e163c9402775d9e6a365. The first build needs network access to retrieve dependencies. Check file integrity before rebuilding.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
REPLAY=1 lake env bash verify.sh
python3 binary_examples.py
for script in tests/*_checks.py; do python3 "$script"; done
~~~

On macOS the integrity command is shasum -a 256 -c SHA256SUMS. [verify.sh](verify.sh) runs both audits in clean temporary directories. Both scripts treat warnings as errors. The replay option runs Lean's kernel checker. The [exact arithmetic examples](tests) illustrate individual constructions and have accompanying output files. The [paper directory](paper) includes a shared [preamble](paper/common.tex). Run pdfLaTeX twice on the chosen source in that directory.

## Related papers in the collection

- [A Chinese remainder proof of the diagonal precision bound](paper/Theorem-5.1-CRT.pdf) gives the proof of [Theorem 5.1](Upper/Theorem51.lean).
- [The precision cost of a diagonal tensor](paper/Precision-Cost-Addendum.pdf) gives the original addendum. Its curve and lifting argument is a written proof.
- [One network must carry every cut](paper/One-Network-Every-Cut-Parent.pdf) gives the parent network argument. The [combined graph statements](Discovery/Main.lean) retain four substantive hypotheses concerning minors, contraction, specialisation and cost comparison.

Ali Reza Motavalli posed the research questions. OpenAI's ChatGPT assisted with the arguments, exposition, tests and Lean formalisation.
