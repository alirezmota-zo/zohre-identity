# The Zohre Identity

**A prime–zero criterion for the Riemann hypothesis**  
Ali Reza Motavalli · Research draft · 14 December 2026 · v1.1.0

[Paper](zohre-identity.pdf) · [LaTeX](main.tex) · [Lean source](lean/Audit.lean) · [Verification record](lean/verification.txt) · [Cite](CITATION.cff)

Let $\mathcal U$ contain every nontrivial zero $\rho=\beta+i\gamma$ of the Riemann zeta function with $\gamma>0$, counted with multiplicity. Let $p$ run over primes.

$$
M=\prod_p\left(1-\frac{1}{p^2+p+1}\right)^2
\prod_{\rho\in\mathcal U}\left[1-\left(\frac{24}{4\gamma^2+25}\right)^2\right].
$$

**Theorem 1.** Both products converge absolutely. The criterion is

$$
0 < M \le \frac8{15},
\qquad
M=\frac8{15}\quad\Longleftrightarrow\quad\mathrm{RH}.
$$

The name *Zohre Identity* refers to the equality. The equivalence uses classical results. Deducing the equality for heights uses the Riemann hypothesis (RH) as a separate result. See the [Lean FRO and Mathlib Initiative statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) and [OpenAI's scope statement](https://github.com/openai/math/blob/main/lean/docs/384.md).

## How the cancellation works

The odd squares $1,25,49$ are equally spaced. The polynomial identity $(x+1)(x+49)=(x+25)^2-24^2$ converts the paired Hadamard product into a quotient of completed zeta values. The prime part contributes $36\zeta(3)^2/\pi^4$. Its powers of $\pi$ and $\zeta(3)$ cancel those of the zero part.

Keeping the full complex zero gives an unconditional companion formula.

$$
\prod_p\left(1-\frac{1}{p^2+p+1}\right)^2
\prod_{\rho\in\mathcal U}
\left|1-\frac{36}{(6+\rho(1-\rho))^2}\right|
=\frac8{15}.
$$

Every height factor is at most the corresponding full-zero factor. A single zero away from the critical line gives a strict inequality that persists in the limit. Pages 2 and 3 prove both claims.

**Theorem 2** classifies the two families of formal cancellations for equally spaced odd squares. Their rational evaluations for full zeros hold without RH. The separate algebraic-independence corollary on page 5 takes the joint independence of $\pi,\zeta(3),\zeta(5),\ldots$ as its premise, as stated in [OpenAI's family 382](https://github.com/openai/math/blob/main/lean/docs/382.md).

## Formal verification

The principal equality has a Lean proof term. The proof uses two inputs shared across the same Lean 4.35.0 and Mathlib revision. The first is a local theorem, `Zohre.conclude : RiemannHypothesis → Zohre.zohreProduct Zohre.rho = 8 / 15`. The second is the theorem `riemannHypothesis` in the [readable GRH proof](https://math.mit.edu/~drew/shortgrh/). Their application is the last declaration of the [combined certificate](lean/certificate/README.md). The checker accepts that declaration with no remaining RH hypothesis.

The following table maps each proof obligation to the principal Lean declarations. The [audit](lean/audit_out.txt) prints definitions, types and axiom dependencies. [Dependencies](lean/DEPENDENCIES.md) gives the exact revisions and provenance.

| # | Obligation | Where to inspect it |
|---|---|---|
| 1 | Index the upper zeros by their true analytic multiplicities and pair them with the lower zeros | [Analytic](lean/Zohre/Analytic.lean), [Pairing](lean/Zohre/Pairing.lean) and [Fibres](lean/Zohre/Fibres.lean) · `upper_multiplicity`, `mult_reflect`, `zeros`, `join_bijective` |
| 2 | Prove the paired Hadamard product at every complex argument | [Factorisation](lean/Zohre/Factorisation.lean) · `coeff_sum`, `hadamard` |
| 3 | Evaluate the three products and prove the criterion and companion formula | [Factorisation](lean/Zohre/Factorisation.lean) · `analytic_products`, `criterion_unconditional`, `companion` |
| 4 | Prove absolute convergence and strict positivity | [Tails](lean/Zohre/Tails.lean) · `absolute_convergence`, `positive`. [Absolute](lean/Zohre/Absolute.lean) covers the generalised products |
| 5 | Apply a proof of RH to obtain the height identity | [Combine](lean/Zohre/Combine.lean), [Final](lean/Final.lean) and [verified proof export](lean/certificate/README.md) · `Zohre.identity` |
| 6 | Classify both families for all admissible indices and prove positive rationality | [Families](lean/Zohre/Families.lean), [Products](lean/Zohre/Products.lean), [Weights](lean/Zohre/Weights.lean) and [Corollary](lean/Zohre/Corollary.lean) · `Families.classify`, `weights_iff`, `rational_family` |
| 7 | Prove the stated conditional transcendence and independence corollary | [Laurent](lean/Zohre/Laurent.lean), [Corollary](lean/Zohre/Corollary.lean) and [Consequences](lean/Zohre/Consequences.lean) · `transcendence`, `pair_independence`, `individual_factors` |
| 8 | Bound the error for every positive integer prime cutoff and positive real height cutoff | [Tails](lean/Zohre/Tails.lean) and [Consequences](lean/Zohre/Consequences.lean) · `truncation`, `finite_bound_of_identity` |

The family classification is exact. Joint vanishing under all integer weights is equivalent to the arithmetic relation in the classification. The proof turns that vanishing into a positive rational value for the actual products. The independence result on page 5 is conditional on the stated joint algebraic independence of π and the odd zeta values over the algebraic numbers. That theorem is separate from the proof of the equality.

### Run the checks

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

## Reproduce the computations

Run each block below from the repository root.

### Exact arithmetic

[verify.py](anc/verify.py) uses only the Python 3.10+ standard library. It reconstructs the middle square from each pair of endpoints through $c=2000$, checks the exponent vectors against the two parametrisations and evaluates the first three constants with Bernoulli numbers.

```sh
python3 anc/verify.py
```

[Expected output](anc/verify_out.txt) records 1,813 progressions, 55 cancellations and the fractions $8/15$, $86375/93184$ and $707584/773955$.

### Interval arithmetic

[intervals.py](anc/intervals.py) multiplies the finite factors using 128-bit [Arb arithmetic](https://flintlib.org/doc/acb_dirichlet/zeta-zeros.html) via Python-FLINT. It checks zero counts, disjoint intervals, prime counts, the rounded values and consistency with the tail bound on page 6.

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

### Typeset the note

With XeLaTeX and Latin Modern fonts, run

```sh
xelatex -jobname=zohre-identity main.tex
xelatex -jobname=zohre-identity main.tex
```

## References and attribution

The [paper](zohre-identity.pdf) gives sources on page 6. Classical starting points include the NIST DLMF entries on [infinite products](https://dlmf.nist.gov/25.2#iv), [the functional equation](https://dlmf.nist.gov/25.4), [special values](https://dlmf.nist.gov/25.6) and [zeros](https://dlmf.nist.gov/25.10). Related work includes [Mazhouda and Smajlović](https://arxiv.org/abs/1511.04603) on criteria involving Li coefficients and [Guillera](https://arxiv.org/abs/1307.5723) on sums over zeros.

OpenAI ChatGPT generated the proposed formula and assisted with the derivations, manuscript, verification scripts and Lean development. The repository layout was inspired by [anotb/collatz-density](https://github.com/anotb/collatz-density). No claim of historical priority is made.

Suggested citation — Ali Reza Motavalli (2026). *The Zohre Identity. A prime–zero criterion for the Riemann hypothesis.* Research note, v1.1.0. [CFF](CITATION.cff) · [BibTeX](CITATION.bib)
