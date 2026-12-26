# The Zohre Identity

**Ali Reza Motavalli** · Independent researcher · [Historical volume v1.4.0](https://github.com/alirezmota-zo/zohre-identity/releases/tag/v1.4.0) · 15 December 2026

[Collected papers and proofs](Zohre-Papers-v1.4.0.pdf) · [Individual PDFs](https://github.com/alirezmota-zo/zohre-identity/releases/tag/v1.4.0) · [Verification archive](https://github.com/alirezmota-zo/zohre-identity/releases/download/v1.4.0/Zohre-Verification-v1.4.0.zip) · [Arithmetic tensor geometry](https://github.com/alirezmota-zo/zohre-identity/releases/tag/tensor-v1.0.0)

[Additional Lean proofs](formal/2026-12-27/README.md) · 27 December 2026 · Reconstruction from unbounded ratio indices, divergent triangle sampling and estimates for Voros coefficients. The supplement lists the analytic inputs for each result.

[Two-ordinate interval argument](formal/2026-12-27/ordinates/README.md) · 27 December 2026 · Convex mass bound and conditional deductions from the two interval tables.

[Bernoulli products and a common exceptional set](formal/2026-12-27/bernoulli/README.md) · 27 December 2026 · Both logarithmic limits from the stated analytic bounds.

**Revision of 26 December 2026.** All thirteen individual PDFs carry the revised byline, dedication and contribution statement. The eight later preprints link to their manuscripts and sources here. The collected volume remains the 15 December edition. The twenty-product intervals below are conditional on RH. For independent verification of a finite range of zeros on the critical line see [Platt and Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765).

The proof supplement uses DejaVu Sans for the displayed Lean signatures. Install the font or put DejaVuSans.ttf and DejaVuSans-Bold.ttf beside its TeX source for an offline build.

## Triangle products and the Riemann zeros

Seven AI-assisted preprints, 22 December 2026, revised 26 December 2026. These papers await independent review. The minimum theorem uses earlier arithmetic results that already imply the Riemann hypothesis (RH).

| Preprint | Scope | Source |
| --- | --- | --- |
| [Triangle products and the full positivity criterion of Voros](papers/zero-spectrum/spectrum.pdf) | A proposed proof of Voros’s all-index criterion, an unconditional positivity bound through coefficient index $10^{30}$ and recovery of zeros from exact rational data. | [TeX](papers/zero-spectrum/spectrum.tex) |
| [When sparse triangle products fail to determine the zeta spectrum](papers/zero-spectrum/ambiguity.pdf) | A sharp sampling condition for a class of entire functions. The construction at the Riemann Xi function assumes RH. The abstract counterexample is unconditional. | [TeX](papers/zero-spectrum/ambiguity.tex) |
| [The minimum of the Voros coefficients](papers/zero-spectrum/minimum/minimum.pdf) | Using two arithmetic results from the shortened Alpöge development, the first coefficient is the unique minimum. An exact criterion recovers the supremum of the horizontal distances of the zeros from the critical line. A separate finite argument covers indices through $10^{59}$. | [TeX](papers/zero-spectrum/minimum/minimum.tex) |
| [Consecutive Voros coefficients and the Riemann zeros](papers/zero-spectrum/consecutive/voros.pdf) | A mean-square form of Voros’s second prediction under RH and a converse from series convergence. The pointwise limit remains open. | [TeX](papers/zero-spectrum/consecutive/voros.tex) |
| [Small values of rational Bernoulli products and the Riemann zeros](papers/zero-spectrum/bernoulli/bernoulli.pdf) | A typical exponent outside a set of finite reciprocal sum and a two-sided rational criterion for RH. | [TeX](papers/zero-spectrum/bernoulli/bernoulli.tex) |
| [Pointwise smoothing and dyadic moments of Voros coefficients](papers/zero-spectrum/smoothing/smoothing.pdf) | Three-term smoothing is unconditional. Sharp dyadic moments assume RH for fixed finite p. The paper also gives a sparse sampling theorem. Convergence of the original two-term average remains open. | [TeX](papers/zero-spectrum/smoothing/smoothing.tex) |
| [Limits of pair-correlation estimates for consecutive Voros coefficients](papers/zero-spectrum/limits/limits.pdf) | Two comparison spectra satisfy strong pair estimates while the scaled Voros error fails to tend to zero. A separate displacement theorem and a sufficient test identify the scope of the obstruction. The question for zeta remains open. | [TeX](papers/zero-spectrum/limits/limits.tex) |

[Sources and reproduction instructions](papers/zero-spectrum) · [Internal proof audit](papers/zero-spectrum/AUDIT.md) · [Integer certificate](papers/zero-spectrum/positivity.py) · [Second calculation](papers/zero-spectrum/crosscheck.py)

[Minimum theorem audit](papers/zero-spectrum/minimum/AUDIT.md) · [Source and reproducible checks](papers/zero-spectrum/minimum)

[Consecutive coefficients and audit](papers/zero-spectrum/consecutive) · [Bernoulli products and audit](papers/zero-spectrum/bernoulli)

[Smoothing, sampling and audit](papers/zero-spectrum/smoothing) · [Pair-correlation limits and audit](papers/zero-spectrum/limits)

## The first two zeta zeros from twenty products

Under the Riemann hypothesis, the [twenty-product certificate](papers/Two-Zeros.pdf) separates the first two ordinates counted with multiplicity. It gives $14.134<\gamma_1<14.135$ and $20.88<\gamma_2<21.15$. The certificate uses sixteen distinct indices. Its ten strict inequalities can be checked by [rational intervals](checks/check_two_zeros.py) or [Arb](checks/second_zero.py) without a zero table. The contribution is the short input list and its sign proof. The [general rank algorithm](papers/Recovery.pdf) is separate and computationally prohibitive.

[Revised mobile edition](Zohre-Reader-v1.4.0.html) · [Numerical checks](checks/README.md) · [Corrected projection theorem](papers/Photon.pdf) · [Proof supplement](papers/Photon-Supplement.pdf)

Theorem 2 of the projection paper now permits only finitely many extra centre-line points with $0<t<H$. The [proof supplement](papers/Photon-Supplement.pdf) retains its original date and version. The [bibliography](CITATION.bib) identifies the editions of each paper. Earlier collections and their verification records remain available at [v1.2.0](https://github.com/alirezmota-zo/zohre-identity/releases/tag/v1.2.0) and [v1.3.0](https://github.com/alirezmota-zo/zohre-identity/releases/tag/v1.3.0).

## The identity at complex zeros

For the nontrivial zeros $\rho$ of the Riemann zeta function in the upper half-plane, counted with multiplicity, the following equality holds **without assuming the Riemann hypothesis**.

$$
\prod_{p\ \mathrm{prime}}\left(1-\frac{1}{p^2+p+1}\right)^2
\prod_{\Im\rho>0}\left|1-\frac{36}{(6+\rho(1-\rho))^2}\right|
=\frac{8}{15}.
$$

The odd squares $1,25,49$ are equally spaced. In the paired product for $X=2\xi$, the factorization $(x+1)(x+49)=(x+25)^2-24^2$ turns the product over zeros into $X(1)X(4)/X(3)^2$. Its factors of $\pi$ and $\zeta(3)$ cancel those of the Euler product. This is an expository application of classical formulas.

## The papers

| Paper | Statement and scope | Materials |
| --- | --- | --- |
| [The Zohre Identity](papers/Identity.pdf) | The complex-zero product is unconditional. The height-only product reaches $8/15$ exactly under RH. The two-family classification is formal. Its numerical corollary assumes joint algebraic independence. | [LaTeX](papers/Identity.tex) · [Lean](lean/Audit.lean) · [Calculations](anc) |
| [Computability of zeta zeros from sparse ratios of zeta values](papers/Recovery.pdf) | Under RH, a finite test returns a certified approximation of the ordinate of any given rank at sufficiently large scales. The general construction is computationally infeasible. | [LaTeX](papers/Recovery.tex) · [Lean and replay instructions](reconstruction/README.md) · [Cost check](checks/cost.py) |
| [The first two zeta zeros from twenty products](papers/Two-Zeros.pdf) | Under RH, $14.134<\gamma_1<14.135$ and $20.88<\gamma_2<21.15$. The intervals separate the first two ranks, so the first zero is simple under this assumption. | [LaTeX](papers/Two-Zeros.tex) · [Scripts](checks/README.md) · [Integer weights](checks/weights) |
| [A sharp projection bound for compensated products](papers/Photon.pdf) | The ideal-conductor evaluation and the two sharp comparison theorems are unconditional. Corollary 4 uses an external Dirichlet theorem. | [Overview and code](photon) · [LaTeX](papers/Photon.tex) · [Supplement](papers/Photon-Supplement.pdf) |

For a phone, save the [revised HTML file](Zohre-Reader-v1.4.0.html) and open it in a browser with MathML support. All text and formulas are embedded.

### The identity paper and the triangle extension

[The Zohre identity and Pythagorean triples](papers/Zohre-Triangles.pdf) (revision of 26 December 2026) extends the single-ratio classification to finite products of adjacent zeta ratios with nonnegative exponents. With the signed-root convention of Appendix A, formal cancellation is possible exactly when the hypotenuse exceeds the selected leg by more than one. The five reduced families have differences 2, 3, 5, 6 and 8. [LaTeX source](papers/Zohre-Triangles.tex) · [Exact checks](anc/check_triangles.py) (run `python3 anc/check_triangles.py` with Python 3.9 or later).

[Appendix A](papers/Identity.pdf) gives a geometric proof of the two-family classification. Each progression of squares is a right triangle, and the weight of the zero product is minus the hypotenuse-leg defect. Cancellation fixes the defect at 2 or 3. The rows are then Plato's family of Pythagorean triples and three times Pythagoras' family. [pythagorean.py](anc/pythagorean.py) checks the enumeration with the standard library ([output](anc/pythagorean_out.txt)). [Zohre/Geometry.lean](lean/Zohre/Geometry.lean) formalises the appendix against the definitions of the families module, ending in `Zohre.Geometry.classify_geometric`. Claude (Anthropic) developed the geometric argument and the original module. That version was uncompiled when the appendix was released. On 27 December 2026, OpenAI Codex corrected the unfolding order in the proof of `parabola` and updated tactic syntax. The theorem statements are unchanged. The optional module passed a separate Lean 4.35.0 build and kernel replay from imports and from an empty environment. The main `Zohre` and `Audit` builds do not import it. This check concerns the integer classification. It leaves the analytic results and the separate algebraic independence hypothesis unchanged. To check it, run `lake build +Zohre.Geometry` and then `lake env lean GeometryAudit.lean` in `lean`. The collected PDF and the mobile edition still contain v1.2.0 of this paper.

### What changed in v1.4.0

The collection brings together the four papers and their proof supplement. It includes the corrected projection theorem and an independent rational interval check for the two-zero certificate. The [download checksums](https://github.com/alirezmota-zo/zohre-identity/releases/download/v1.4.0/SHA256SUMS) cover the individual PDFs, collected editions, bibliography, verification archives and provenance files. To rebuild the release assets from a clean Git checkout, run `python3 release/package.py main dist`.

### What changed in v1.3.0

The [fourth paper](photon) evaluates two thermodynamic quantities when the thermal length equals twice the plate separation. Their normalised product is an exact product over Dirichlet beta zeros. A sharp inequality bounds the error of retaining only the heights. The [supplement](papers/Photon-Supplement.pdf) records the analytic proofs and the scope of the formal checks.

The [release](https://github.com/alirezmota-zo/zohre-identity/releases/tag/v1.3.0) includes both reading editions and a separate verification package. The first three papers retain their v1.2.0 texts, dates and version numbers. To check the new material, follow the [photon instructions](photon/README.md). The original zeta materials are documented below.

### What changed in v1.2.0

**Terminology.** Equation (1.1) of the first paper gives the identity above. Version 1.1.0 and the Lean declaration `Zohre.identity` used the name for the height equality. Replacing $\rho(1-\rho)$ by $(\Im\rho)^2+1/4$ gives the product $M$ of Proposition 3.1. It satisfies $0<M\le8/15$, with equality precisely under RH. The local theorem for the full identity is `Zohre.companion`. The revision places the height comparison alongside the results of Gun, Murty and Rath and of Suman and Das.

**Sparse data.** The input is a stream of ratios $\zeta(n+1)/\zeta(n)$, or corresponding separate zero products. The rational values of the combined products alone are insufficient as inputs to this construction. Any effectively enumerable unbounded set of integers $n\ge2$ works in the paper. The [two Lean modules](https://github.com/alirezmota-zo/zohre-identity/tree/1ba15a9d89e5756d106274ae5a6dee754339f9bb/reconstruction) treat $n=2m^2$ and $n=12m^2-1$. For rank $k+1$, a success at scale $M$ gives error at most $2/M$, and success follows once $M\ge\gamma_{k+1}+1$. At $M=16$ and $k=0$, the counting degree has 1,199,331,706,256,845 decimal digits. The second interpolation index lies strictly between $2\times 10^{20341}$ and $3\times 10^{20341}$. These costs apply to this construction. They leave the complexity of other methods open.

**The first two zeros.** A single paper now presents both calculations. The [twenty rows](checks/weights/rows.csv) use sixteen distinct indices. The two bounds use a direct convexity argument independent of the general rank procedure. Each of the two polynomials that certify convexity has 191 positive coefficients in the original variable. The [five vectors and their hashes](checks/weights/SHA256SUMS) let readers reproduce the certificates. The numerical bounds use exact polynomial arithmetic and Arb intervals and have no Lean certificate.

## Reproduction

Verify a checkout or an extracted source archive against its own [SHA-256 manifest](SHA256SUMS). The [source manifest](https://github.com/alirezmota-zo/zohre-identity/releases/download/v1.4.0/SOURCE-SHA256SUMS) covers the Zohre files in the tagged source. The tensor project has its own manifest. Run the following commands from the repository root with Python 3.10 or later. The script for the second zero also checks the first. See the [instructions and recorded output](checks/README.md) for details.

```sh
sha256sum --check SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install -r checks/requirements.txt
.venv/bin/python checks/weights.py
.venv/bin/python checks/zohre_zero_bound.py
.venv/bin/python checks/second_zero.py
.venv/bin/python checks/cost.py
.venv/bin/python checks/check_two_zeros.py checks/weights
```

### Formal verification and limits

The [identity verification record](lean/verification.txt) explains the local Lean 4.35.0 build. The rank paper prints the definitions of `Reconstruction` and `Reconstruction₂`. The [rank proof guide](reconstruction/README.md) links the two modules, checker logs, export extension and scripts. The local theorem `Zohre.Recover.both` explicitly assumes RH.

The following numbers belong to the archived verification records. This revision did not rebuild the external proof or relink the extensions. The recorded combined exports apply an [external proof of RH](https://math.mit.edu/~drew/shortgrh/) to the local theorems. The [height check](lean/certificate/con-ron.log) accepted 218,065 declarations. The [combined rank check](reconstruction/certificate/combined-con-ron.log) accepted 218,596. The [standalone rank check](reconstruction/certificate/release-local.txt) covers 63,441 declarations. The full upstream source build and separate standard Lean kernel replay of the upstream proof were not completed here. The closing applications of RH were checked in the combined exports. The numerical interval calculations are separate.

The following table maps each proof obligation for the identity paper to the principal Lean declarations. The [audit](lean/audit_out.txt) prints definitions, types and axiom dependencies. [Dependencies](lean/DEPENDENCIES.md) gives the exact revisions and provenance.

| # | Obligation | Where to inspect it |
|---|---|---|
| 1 | Index the upper zeros by their true analytic multiplicities and pair them with the lower zeros | [Analytic](lean/Zohre/Analytic.lean), [Pairing](lean/Zohre/Pairing.lean) and [Fibres](lean/Zohre/Fibres.lean) · `upper_multiplicity`, `mult_reflect`, `zeros`, `join_bijective` |
| 2 | Prove the paired Hadamard product at every complex argument | [Factorisation](lean/Zohre/Factorisation.lean) · `coeff_sum`, `hadamard` |
| 3 | Evaluate the three products and prove Proposition 3.1 and the full identity | [Factorisation](lean/Zohre/Factorisation.lean) · `analytic_products`, `criterion_unconditional`, `companion` |
| 4 | Prove absolute convergence and strict positivity | [Tails](lean/Zohre/Tails.lean) · `absolute_convergence`, `positive`. [Absolute](lean/Zohre/Absolute.lean) covers the generalised products |
| 5 | Apply a proof of RH to obtain the height identity | [Combine](lean/Zohre/Combine.lean), [Final](lean/Final.lean) and [verified proof export](lean/certificate/README.md) · `Zohre.identity` |
| 6 | Classify both families for all admissible indices and prove positive rationality | [Families](lean/Zohre/Families.lean), [Products](lean/Zohre/Products.lean), [Weights](lean/Zohre/Weights.lean) and [Corollary](lean/Zohre/Corollary.lean) · `Families.classify`, `weights_iff`, `rational_family` |
| 7 | Prove the stated conditional transcendence and independence corollary | [Laurent](lean/Zohre/Laurent.lean), [Corollary](lean/Zohre/Corollary.lean) and [Consequences](lean/Zohre/Consequences.lean) · `transcendence`, `pair_independence`, `individual_factors` |
| 8 | Bound the error for every positive integer prime cutoff and positive real height cutoff | [Tails](lean/Zohre/Tails.lean) and [Consequences](lean/Zohre/Consequences.lean) · `truncation`, `finite_bound_of_identity` |

### Reproducing the identity checks

With [Elan](https://github.com/leanprover/elan), Git, curl, Bash, Python 3 and Zstandard installed, run these commands from the repository root. The initial setup downloads the pinned toolchain, Mathlib dependencies and cache.

```sh
cd lean
lake exe cache get
lake build +Audit
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Zohre Audit
bash certificate/check.sh
```

The last command downloads a 574 MB compressed proof once and checks the combined result. It runs independently of the source build. The [certificate instructions](lean/certificate/README.md) cover regeneration and an optional full upstream source build. The [recorded log](lean/certificate/con-ron.log) documents the verification performed for this draft. Compiling the local project alone ends with the implication from RH.

## The original computations

Run each block below from the repository root.

### Exact arithmetic

[verify.py](anc/verify.py) uses only the Python 3.10+ standard library. It reconstructs the middle square from each pair of endpoints through $c=2000$, checks the exponent vectors against the two parametrisations and evaluates the first three constants with Bernoulli numbers.

```sh
python3 anc/verify.py
```

[Expected output](anc/verify_out.txt) records 1,813 progressions, 55 cancellations and the fractions $8/15$, $86375/93184$ and $707584/773955$.

### Interval arithmetic

[intervals.py](anc/intervals.py) multiplies the finite factors using 128-bit [Arb arithmetic](https://flintlib.org/doc/acb_dirichlet/zeta-zeros.html) via Python-FLINT. It checks zero counts, disjoint intervals, prime counts, the rounded values and consistency with the tail bound in the identity paper.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r anc/requirements.txt
.venv/bin/python anc/intervals.py
```

| Prime cutoff | Height cutoff | Primes | Zeros | Finite product, rounded |
| ---: | ---: | ---: | ---: | ---: |
| 1,000 | 50 | 168 | 10 | 0.533486634792 |
| 100,000 | 250 | 9,592 | 108 | 0.533334449201 |
| 10,000,000 | 1,500 | 664,579 | 1,069 | 0.533333341338 |

[Interval output](anc/intervals_out.txt) gives the enclosures. The last finite product exceeds $8/15$ by about $8.00489114\times10^{-9}$. A finite computation alone cannot establish equality of infinite products.

### Typesetting

The [fourth paper and supplement](photon/README.md) use XeLaTeX. For the original three papers use pdfLaTeX with Latin Modern fonts and the packages listed in each preamble. On a clean build the first paper needs a third pass to resolve the theorem numbers in its PDF bookmarks. The second and third papers take two passes. The published files include the resolved bookmarks.

```sh
cd papers
for paper in Identity Recovery Two-Zeros
do
  pdflatex -halt-on-error "$paper.tex"
  pdflatex -halt-on-error "$paper.tex"
done
pdflatex -halt-on-error Identity.tex
```

## Contributions and citation

Ali Reza Motavalli conceived the identity project, posed the question of recovering individual zeros and takes responsibility for the first three papers. OpenAI's ChatGPT found and proved the identity, devised the reconstruction and numerical arguments, and wrote the local Lean code and scripts. For the fourth paper, Motavalli asked for a connection to physics. ChatGPT assisted with the derivations, writing, code and checks. Each paper describes its own contributions. These are working papers. The AI-assisted review was not journal peer review.

Cite the relevant paper by title, author, year and version using the [BibTeX entries](CITATION.bib). The [citation metadata](CITATION.cff) also identifies the software collection.

## Revision record

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

OpenAI Codex assisted with the citation review, editing and typesetting of this revision. The [revision record](REVISION-2026-12-26.md) distinguishes these edits from the earlier proof checks. The original contribution disclosures remain in the manuscripts.

---

[Voluntary gifts](https://alirezmota-zo.github.io/donate)
