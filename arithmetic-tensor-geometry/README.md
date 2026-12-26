# Arithmetic tensor geometry

**Ali Reza Motavalli** · Independent researcher · Manuscripts revised 26–27 December 2026

[Additional Lean proofs](formal/2026-12-27/README.md) · 27 December 2026 · Finite specialization, conditional optimal network costs and the Section 4 Smith bounds for three product models.

[Twelve-product representation](formal/2026-12-27/capacity/README.md) · 27 December 2026 · Binary incidence and the twelve-product covering corollary for integer moduli.

Historical edition · [tensor-v1.0.0](https://github.com/alirezmota-zo/zohre-identity/releases/tag/tensor-v1.0.0) · 15 December 2026

[Original collected papers](Tensor-Papers-v1.0.0.pdf) · [Original individual PDFs](https://github.com/alirezmota-zo/zohre-identity/releases/tag/tensor-v1.0.0) · [Verification archive](https://github.com/alirezmota-zo/zohre-identity/releases/download/tensor-v1.0.0/Tensor-Verification-v1.0.0.zip) · [Download checksums](https://github.com/alirezmota-zo/zohre-identity/releases/download/tensor-v1.0.0/SHA256SUMS) · [Zohre papers](https://github.com/alirezmota-zo/zohre-identity/releases/tag/v1.4.0)

The archive contains the 15 December edition of this directory, including the original LaTeX sources, proof files, test scripts and transcripts. The individual manuscripts below carry revised author and contribution lines and a dedication. The archived collection, Lean sources and original receipts are unchanged. The [source manifest](https://github.com/alirezmota-zo/zohre-identity/releases/download/tensor-v1.0.0/SOURCE-SHA256SUMS) covers its contents. To rebuild the release assets from the root of a clean Git checkout of this tag, run `python3 release/package.py arithmetic-tensor-geometry dist`.

## The diagonal precision window

[Polynomial interpolation in the diagonal addendum](formal/2026-12-27/interpolation/README.md) · 27 December 2026 · Lean proofs of the one-stage decoder, composition with a short inner code and degree bounds under specified residue hypotheses.

[Theorem 5.1 of the addendum](paper/Precision-Cost-Addendum.pdf) and Theorem 1.1 of the Chinese remainder paper give one precision window. The Chinese remainder proof uses a smaller explicit constant. The original Lean verification follows the Chinese remainder construction.

[A Chinese remainder proof of the diagonal precision bound](paper/Theorem-5.1-CRT.pdf) · [LaTeX](paper/Theorem-5.1-CRT.tex) · [Lean](Upper/Theorem51.lean)

For an order-$k$ diagonal tensor on $N=2^n$ labels, with $1\le M<N$ products and entrywise error at most $2^{-(q+kn)}$, the minimum grid precision satisfies

$$
\frac{N}{2M}(q+n)\le b_{\min}\le A_k\frac{N}{M}(q+n),
\qquad A_k=k+2(2k+4)(k-1).
$$

This is a constant-factor window for fixed $k$. At $M=N$ the minimum is exactly zero. The Lean theorem `Discovery.Upper.theorem_5_1` proves attainment, both estimates with denominators cleared and the associated budget bounds. The endpoint is `Discovery.Upper.endpoint`. The declaration `real_window` deduces the inequality with the larger constant of the curve argument from the Chinese remainder bound.

## Other papers

### How many bits can a low-rank tensor carry?

[Paper](paper/Tensor-Capacity.pdf) · [LaTeX](paper/Tensor-Capacity.tex) · [Lean](Capacity/Tensors.lean) · [Statements](Capacity-statements.txt)

Theorem 1.1 bounds the number of independently prescribed binary labels. The upper bound in `Capacity.decoupled_shattering_bound` allows every integer modulus $w\ge2$ and every $K\ge256$. The proof uses a coefficient of absolute value one modulo $w$ and converts the internal coefficient 1024 to 1088 by the scale factor $17/16$. The interpolation, lower bounds and random-target theorem are written proofs. The cost per block in the unsaturated range is an average. Corollary 9.1 weights each residue by the size of its fibre.

### The precision cost of binary incidence tensors

[Paper](paper/Binary-Incidence-Tensors.pdf) · [LaTeX](paper/Binary-Incidence-Tensors.tex) · [Lean](Binary/Normalized.lean) · [Statements](Binary-statements.txt)

Theorem 4.1 selects actual generating columns so that the products retain their required form. The full dot-product table is related to the affine incidence lattice of [Chandler, Sin and Xiang](https://arxiv.org/pdf/math/0312506#page=22). The simultaneous extremisers for truncated tables need a separate argument. In Lean, `Discovery.Binary.normalized_window` assumes invertibility over the binary field. The upper estimate `normalized_upper` applies to any binary table. The full Smith theorem is proved in the manuscript.

### One network must carry every cut

[Paper](paper/One-Network-Every-Cut-Parent.pdf) · [LaTeX](paper/One-Network-Every-Cut-Parent.tex) · [Comparison](Discovery/Main.lean) · [Restriction](Discovery/Contraction.lean)

The paper bounds the Frobenius norm of the error relative to the norm of the diagonal tensor. Theorem 1.1 assumes $2^{-n}\le\varepsilon_n\le100^{-k}$ eventually. An optimised sequence of constructions can achieve vanishing error. A prescribed sequence decaying faster can have a larger cost. The four inputs of the Lean comparison are `MinorInput`, `ContractionInput`, `Specialize` and `CopyComparison`. The last supplies a comparison for a feasible cost. Feasibility alone does not give it. The restriction step now receives $N\le4N'$ from `choose_pair` for energy rescaling.

### The precision cost of a diagonal tensor

[Addendum](paper/Precision-Cost-Addendum.pdf) · [LaTeX](paper/Precision-Cost-Addendum.tex) · 15 December 2026, revised 26 and 27 December 2026

[OpenAI, Theorem 2.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L514) uses a relative Frobenius error and a minor of the perturbed identity. The addendum uses an entrywise bound and a minor of the error itself. Its matrix construction applies [OpenAI’s rank-one example following Theorem 6.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1483-L1511) to blocks of labels. For $k=2$ and $N/2\le M<N$, [the exact threshold](Discovery/Breakpoint.lean#L92-L100) is $b_{\min}=q+2n$. At $M=N$, $b_{\min}=0$.

The [interpolation supplement](formal/2026-12-27/interpolation/MonicStages.lean#L32-L84) assumes a monic polynomial of degree $t>0$ and a suitable residue map. Composition requires a correct inner code of input degree at most $B$ with $dB<t$. The supplement proves the conditional decoder identities and degree bounds. The construction of the residue data, choice of layer sizes, integer lifts, Laurent estimates, group assembly and resulting precision bound in Theorem 4.1 remain written arguments. The curve argument gives another proof of the same window as the Chinese remainder paper. Section 6 distinguishes these proofs from the formal results.

## Reproduction

Use Lean 4.28.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json). From this directory, with the pinned toolchain, Git, curl, Bash, Zstandard and Python 3.10+ installed, run

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib/ {print $2}' */*.lean | sort -u)
REPLAY=1 lake env bash verify.sh
bash test-numbers.sh
```

The scripts build into temporary directories with warnings treated as errors. They check [44 capacity declarations](AuditCapacity.lean) and [192 companion declarations](Audit.lean) for unexpected axioms. With `REPLAY=1` each of the 57 modules runs through leanchecker separately against its compiled imports. This limits memory use. These are local kernel checks with pinned imports. The axiom lists leave hypotheses inside theorem statements intact.

- [Capacity log](verify-capacity.txt) includes a [modulus-three regression](tests/OddWitness.lean) with nonzero shift. The all-moduli extension was reconstructed from the argument and the audit's declaration record. It is not a byte copy of the separately archived package.
- [Companion log](verify-binary.txt) covers the network, review, Chinese remainder and binary projects. [Replay record](replay.txt) lists the modules. [Combined transcript](verification.txt) combines these checks. The odd-modulus example ran in a second build whose theorem output matched the replay build.
- [Smith test](tests/smith_checks.py) uses $s=2t+1$ and $12k-9$ as printed. It checks 13,570 constructions and 738,386 entries. [Exhaustive test](tests/incidence_checks.py) checks all 65,536 four-by-four tables for $1\le d,q\le4$, with simultaneous witnesses for each rank. Finite tests do not establish the general theorem.

Compile from `paper/` with pdfLaTeX, repeating until references resolve. The network paper, addendum and Chinese remainder proof share [common.tex](paper/common.tex). [BibTeX](paper/Papers.bib) covers all five papers.

## Contributions

The author conceived the research programme. The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** ChatGPT (OpenAI) carried out the mathematical investigation, developed the proofs and wrote the manuscripts. OpenAI Codex edited and typeset this revision.
