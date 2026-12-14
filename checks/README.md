# The first two positive ordinates

See [the joint note](../papers/Two-Zeros.pdf). Under RH, these two interval arguments use the same 20 products and count each ordinate with analytic multiplicity. No zeta zero table is required. They use no code from the reconstruction proof.

## Running the verification

Run these commands from this directory using Python 3.10 or later in a virtual environment.

```sh
python3 -m pip install -r requirements.txt
(cd weights && sha256sum -c SHA256SUMS)
python3 weights.py
python3 zohre_zero_bound.py
python3 second_zero.py
python3 cost.py
python3 check_two_zeros.py weights
```

The first script reconstructs all five integer vectors and compares every byte with the published files. The second checks the first ordinate. The third checks both ordinates, including all 191 coefficients of each convexity polynomial in the original variable. Each numerical script tests all the strict lower bounds printed in the note at 384, 768 and 1408 bits with Arb. The cost check is a separate verification of the two size examples in Section 1.4 of the rank paper. The expected output is in [weights.txt](weights.txt), [first-check.txt](first-check.txt), [both-checks.txt](both-checks.txt) and [cost.txt](cost.txt).

### Independent rational calculation

[check_two_zeros.py](check_two_zeros.py) comes from the 14 December 2026 mathematical audit. With standard Python and the optional weights directory it reconstructs all five vectors, compares the integers and certifies the ten strict inequalities with rational enclosures. The [recorded margins](rational-check.txt) are rounded for display. The smallest exceeds the stated bound of 5.4848 × 10⁻⁸. The two convexity polynomials each have 191 positive coefficients. The inference from these finite checks to the ordinates still assumes RH.

## Vector format and orientation

The [row table](weights/rows.csv) gives the ordered tuples (a, b, c, n, e). Each vector records one signed decimal integer per line in that order, in ASCII with LF endings. The 19-row systems omit the last row. All five vectors are primitive, oriented so the reduced derivative numerator has positive constant coefficient. The scripts clear the denominators exactly and check nullity, every original constraint, the forced polynomial factors, the derivative signs, the total normalization and all ten numerical inequalities.

| Sum | Vector | Rows | Minimum and maximum digits |
| --- | --- | ---: | ---: |
| First ordinate | [h₁](weights/h1.txt) | 20 | 1644–1652 |
| First ordinate | [k₁](weights/k1.txt) | 19 | 1526–1533 |
| Second ordinate | [g₂](weights/g2.txt) | 20 | 1611–1618 |
| Second ordinate | [h₂](weights/h2.txt) | 20 | 1588–1596 |
| Second ordinate | [k₂](weights/k2.txt) | 19 | 1487–1494 |

The [SHA-256 manifest](weights/SHA256SUMS) also covers the table. To regenerate all six files in a working copy, run `python3 weights.py --write`. A normal check leaves the files untouched. These are computer-assisted inequalities under RH, separate from the Lean development.
