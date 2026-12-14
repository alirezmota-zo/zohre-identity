"""Exhaustive finite check of Theorem 7.1, adapted from the audit's check_incidence.py.

Compute the Smith factors via gcds of minors, independently of the elementary
row and column operations in smith_checks.py. Each bit of a row is a column.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd

if not __debug__:
    raise RuntimeError("Run without -O so every assertion is checked.")


@lru_cache(None)
def determinant(rows, columns):
    if not rows:
        return 1
    return sum((-1)**i * determinant(rows[1:], columns[:i] + columns[i+1:])
               for i, j in enumerate(columns) if rows[0] & (1 << j))


@lru_cache(None)
def factors(masks):
    previous = 1
    result = []
    for order in range(1, 5):
        divisor = 0
        for rows in combinations(sorted(masks), order):
            for columns in combinations(range(4), order):
                divisor = gcd(divisor, determinant(rows, columns))
                if divisor == 1:
                    break
            if divisor == 1:
                break
        if divisor == 0:
            break
        assert divisor % previous == 0
        result.append(divisor // previous)
        previous = divisor
    return tuple(result)


def check(rows):
    span = {0}
    for row in rows:
        span |= {x ^ row for x in span}
    rho = len(span).bit_length() - 1
    simultaneous = True
    masks = frozenset({15})
    for d in range(1, 5):
        # Each new site ANDs another row into every row of the flattening.
        # Removing zeros and duplicate rows preserves all determinantal divisors.
        masks = frozenset(r & x for r in rows for x in masks if r & x)
        smith = factors(masks)
        for q in range(1, 5):
            mu = sum(z % (1 << q) != 0 for z in smith)
            bound = min(4, sum(comb(rho, j) for j in range(1, min(rho, d+q-1)+1)))
            assert mu <= bound, (rows, d, q, mu, bound)
            simultaneous &= mu == bound
    return rho, simultaneous


def main():
    witnesses = {}
    matrices = 0
    for rows in product(range(16), repeat=4):
        rho, simultaneous = check(rows)
        if simultaneous:
            witnesses[rho] = rows
        matrices += 1
    assert matrices == 2**16 and witnesses.keys() == set(range(5))
    print(f"{matrices} binary 4x4 matrices, d,q=1..4, {16*matrices} bounds checked")
    for rho in sorted(witnesses):
        print(f"Rank {rho} simultaneous witness (row masks): {witnesses[rho]}")


if __name__ == "__main__":
    main()
