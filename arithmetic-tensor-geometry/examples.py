"""Finite CRT examples for Theorem 5.1. Run with Python 3.8+ and assertions on.

All arithmetic is integral. The stored last-site coefficients, Z and E
are scaled by 2**b. The examples exhibit feasible b, without assuming
that the CRT construction attains the minimum.
"""
from itertools import product
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Run without -O so that every check executes.")


def primes(t, count):
    """Find admissible primes by trial division in the proved interval."""
    out = []
    for p in range((1 << (t - 1)) + 1, (1 << (2*t + 1)) + 1, 2):
        if all(p % j for j in range(3, isqrt(p) + 1, 2)):
            out.append(p)
            if len(out) == count:
                return out
    raise AssertionError("Too few primes")


def check(n, k, q, M):
    N, d, modulus = 1 << n, k - 1, 1 << q
    assert n >= 1 and k >= 2 and q >= 1 and 1 <= M < N
    L = (N - 1) // M + 1
    h = q + k*n
    t = h + q + 2
    w = (2*t + 1)*L*d
    b = h + 1 + w
    scale = 1 << b
    ps = primes(t, L)
    P = prod(ps)
    u, v = [], []
    for i, p in enumerate(ps):
        # The selector is 1 modulo p and 0 at every other prime.
        Q = P // p
        selector = Q * pow(Q, -1, p)
        assert 0 <= selector < P <= 1 << ((2*t + 1)*L)
        assert all(selector % r == int(i == j) for j, r in enumerate(ps))
        u.append(selector)
        v.append((scale * modulus * (p // modulus)) // p)

    # Pad with zeros in the final short block and any unused groups.
    def gate(row):
        return [[row[i % L] if i // L == g else 0 for i in range(N)]
                for g in range(M)]

    U, V = gate(u), gate(v)
    energy = entries = 0
    for x in product(range(N), repeat=d):
        factors = [prod(row[i] for i in x) for row in U]
        for y in range(N):
            z = sum(factors[g] * V[g][y] for g in range(M))
            a = int(all(i == y for i in x))
            total, p = factors[y // L], ps[y % L]
            m, residue = divmod(total, p)
            assert total <= 1 << w and residue == a
            G = -modulus * (p // modulus) * m
            E = a * scale - z - G * scale
            # Check the two error terms from round_entry separately.
            rounding = total * (scale * modulus * (p // modulus) - p * v[y % L])
            offset = a * scale * (p % modulus)
            assert 0 <= (rounding << (h + 1)) <= p * scale
            assert 0 <= (offset << (h + 1)) <= p * scale
            assert p * E == offset + rounding
            assert G % modulus == 0 and (abs(E) << h) <= scale
            energy += E**2
            entries += 1

    assert entries == N**k
    assert (energy << ((k + 1)*n)) <= N * scale**2
    safe = k + 2 * (2*k + 4) * d
    C = 5*d*d*k + d + 1
    paper = 2*C*k*(2 + (C - 1).bit_length())
    assert N*(q + n) <= 2*b*M and b*M <= safe*N*(q + n) and safe <= paper
    print(f"n={n} k={k} q={q} M={M} L={L} pad={M*L-N} b={b} entries={entries}")
    return entries


if __name__ == "__main__":
    cases = [(2, 2, 2, 1), (2, 3, 1, 2), (3, 4, 2, 2),
             (3, 4, 2, 3), (3, 3, 1, 5)]
    total = sum(check(*case) for case in cases)
    print(f"Passed {len(cases)} cases and {total} exact entry checks.")
