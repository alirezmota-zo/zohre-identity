# Theorem 5.1 · The precision cost of a diagonal tensor

**Ali Reza Motavalli** · 14 December 2026

[Read the paper](paper/Theorem-5.1-CRT.pdf) · [Inspect the theorem](Upper/Theorem51.lean) · [Check the model](Discovery/Wireless.lean) · [Read the Lean transcript](verification.txt)

The last input of a diagonal tensor selects a prime. Reduce a single product of integer labels modulo that prime and the residue tells you whether all the inputs agree. Rounding one rational coefficient then gives simultaneous control of the dyadic grid, the overflow and the real error.

This is an elementary proof of the numerical conclusions of Theorem 5.1 in *The precision cost of a diagonal tensor*. It uses the Chinese remainder theorem. The earlier argument using curves, lifting and Riemann–Roch remains outside the formalisation.

## Statement

Let $k\ge 2$, $n,q\ge 1$, $N=2^n$ and $1\le M<N$ be integers. Write $d=k-1$. The first $d$ inputs share one rational table within each summand. The final input has its own table. The resulting tensor is

$$
Z(x,y)=\sum_{t=1}^M v_t(y)\prod_{i=1}^d u_t(x_i).
$$

A nonnegative integer $b$ is feasible when the equality indicator $D_N$ can be written as $Z+G+E$ with $2^bZ$ integral, $G$ divisible by $2^q$ over the integers and $|E|\le 2^{-(q+kn)}$ entrywise. The model includes the relative squared Frobenius bound $\lVert E\rVert_F^2/N\le 2^{-(k+1)n}$. Coefficient heights are unrestricted. The minimum $b_{\min}$ exists and satisfies

$$
\frac{N}{2M}(q+n)\le b_{\min}\le A_k\frac NM(q+n),
\qquad A_k=k+2(2k+4)(k-1).
$$

With $B_{\min}=\log_2 M+\log_2(1+b_{\min}/q)$, the uniform error interval is

$$
-1\le B_{\min}-n-\log_2(1+n/q)\le\log_2(A_k+1).
$$

At $M=N$ the minimum is zero and the budget is exactly $n$. The construction gives a feasible precision. It need not attain the minimum.

## Proof map

All declarations in the table are in the namespace `Discovery.Upper`. The lower bound comes from [`Discovery.Review.uniform_lower`](Review/Converse.lean).

| Mathematical step | Lean source and declaration |
| --- | --- |
| Supply enough primes using the central binomial coefficient | [Primes](Upper/Primes.lean) · `prime_supply` |
| Encode every equality test in one integer product | [Labels](Upper/Labels.lean) · `labels` |
| Round the final coefficient and bound both errors | [Round](Upper/Round.lean) · `round_entry` |
| Pack the labels into arbitrary blocks and prove feasibility | [Construction](Upper/Construction.lean) · `assemble`, `construction` |
| Compare the explicit constants | [Constants](Upper/Constants.lean) · `schedule_cost`, `safe_le_paper` |
| Convert the bounds to logarithms | [Budget](Upper/Budget.lean) · `budget_window` |
| Prove minimality and the original upper inequality | [Theorem51](Upper/Theorem51.lean) · `minimum_upper`, `geometric_upper_bound` |
| Prove both bounds, the explicit logarithmic remainder and the endpoint | [Theorem51](Upper/Theorem51.lean) · `theorem_5_1`, `real_window`, `endpoint` |

The result `theorem_5_1` uses the smaller constant above and clears the positive denominator $M$. The result `real_window` states both inequalities over the reals with the addendum's constant $2Ck(2+\lceil\log_2 C\rceil)$, where $C=5(k-1)^2k+k$. The only hypotheses of these two theorems are the five size conditions on $k,n,q,M$.

## Reproduce the checks

The toolchain is Lean 4.28.0. Mathlib is pinned to commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The manifest records the transitive dependencies. Run these commands in the directory containing this README with Lean installed through elan, Git, Bash and Python 3.8 or later. The initial dependency download requires network access.

```sh
lake exe cache get
REPLAY=1 lake env bash verify.sh
python3 examples.py
```

The [verification script](verify.sh) copies only project sources to a new temporary directory, compiles the 20 modules in dependency order with warnings treated as errors, runs [Audit.lean](Audit.lean) and, with the flag above, replays the modules using Lean's `leanchecker`. The audit prints the model and theorem types, collects the axiom dependencies of 97 named public theorems and fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. Replay uses Lean's kernel. The Python program independently checks the displayed construction on five finite examples, totalling 8,784 entries.

For an incremental build and a separate inspection of the theorem types, run

```sh
lake build Upper
lake env lean Audit.lean
```

The supplied [compilation record](verification.txt), [replay log](replay.txt) and [example output](examples.txt) document the local run. Compare the source files and evidence against [SHA256SUMS](SHA256SUMS) with `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.

The [paper source](paper/Theorem-5.1-CRT.tex) uses the adjacent [shared preamble](paper/common.tex). Run pdfLaTeX twice in the paper directory to resolve the equation references.

## Contributions and scope

Ali Reza Motavalli posed the research question and requested a full Lean proof of the upper bound. OpenAI's ChatGPT developed the Chinese remainder argument and prepared the formalisation, exposition and example checks. The verification concerns the formal statements printed by Lean. It establishes neither historical priority nor peer review.
