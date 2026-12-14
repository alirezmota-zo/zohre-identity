"""Exact checks for Binary.Model and the CRT witnesses, using Python 3.8+.

Represent row i by the integer whose bit y is A[i,y].  The code uses
integer arithmetic throughout, storing v, Z and E scaled by 2**b.
Use the least integer n such that N <= 2**n, without padding the matrix.
The lower inequalities are tested only on feasible witnesses where their
hypotheses hold.  Their necessity for all witnesses is proved in Lean.
"""
from functools import lru_cache
from itertools import product
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Run without -O so that every assertion is checked.")


def invertible(rows):
    """Gaussian elimination in F_2, with XOR for row addition."""
    a = list(rows)
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i] >> j & 1), None)
        if i is None:
            return False
        a[j], a[i] = a[i], a[j]
        for i in range(j + 1, len(a)):
            if a[i] >> j & 1:
                a[i] ^= a[j]
    return True


def gl(N):
    """An invertible matrix cannot have a zero row."""
    for rows in product(range(1, 1 << N), repeat=N):
        if invertible(rows):
            yield rows


def prime_list(t, L):
    primes = []
    for p in range((1 << (t-1)) + 1, (1 << (2*t+1)) + 1, 2):
        if all(p % j for j in range(3, isqrt(p) + 1, 2)):
            primes.append(p)
            if len(primes) == L:
                return primes
    raise AssertionError("Too few primes")


def check(cases, N, k, q, M, exhaustive=False):
    n, d, modulus = (N-1).bit_length(), k-1, 1 << q
    assert 2 <= N <= 1 << n and k >= 2 and q >= 1 and 1 <= M <= N
    L, h = (N-1)//M + 1, q + k*n
    t = h + q + 2
    w = (2*t + 1)*L*d
    b = h + 1 + w
    scale = 1 << b
    assert b*M <= (k + 2*(2*k + 4)*d)*N*(q+n)
    ps = prime_list(t, L)
    P = prod(ps)
    assert P <= 1 << ((2*t+1)*L)
    selectors = [(P//p)*pow(P//p, -1, p) for p in ps]

    @lru_cache(None)
    def encode(mask):
        u = sum(s for j, s in enumerate(selectors) if mask >> j & 1) % P
        assert all(u % p == (mask >> j & 1) for j, p in enumerate(ps))
        return u

    # Only the final site selects a group. Each input row contributes
    # independently to every group, even when its index lies elsewhere.
    v = [scale * modulus * (p//modulus) // p for p in ps]
    V = [[v[y % L] if y//L == g else 0 for g in range(M)] for y in range(N)]
    matrices = nonsingular = entries = 0
    for rows in cases:
        assert len(rows) == N and all(0 <= r < 1 << N for r in rows)
        matrices += 1
        regular = invertible(rows)
        nonsingular += regular
        if regular and M < N:
            assert b >= h and N*(q+n) <= 2*b*M
            assert (2*q + (2*k-1)*n)*(N-M) <= 2*b*M
            assert q*N < M*(q+b)
        U = [[encode((r >> (g*L)) & ((1 << L)-1)) for r in rows]
             for g in range(M)]
        energy = 0
        for x in product(range(N), repeat=d):
            factors = [prod(row[i] for i in x) for row in U]
            # Bitwise intersection gives all N target entries at this x.
            truth = (1 << N)-1
            for i in x:
                truth &= rows[i]
            for y in range(N):
                a = truth >> y & 1
                z = sum(f*vy for f, vy in zip(factors, V[y]))
                u, p = factors[y//L], ps[y % L]
                m, residue = divmod(u, p)
                assert 0 <= u <= 1 << w and residue == a
                assert isinstance(z, int) and z == u*v[y % L]
                G = -modulus*(p//modulus)*m
                E = a*scale - z - G*scale
                # After multiplying by p*2**b the two errors are integers.
                offset = a*scale*(p % modulus)
                rounding = u*(scale*modulus*(p//modulus) - p*v[y % L])
                assert 0 <= offset << (h+1) <= p*scale
                assert 0 <= rounding << (h+1) <= p*scale
                assert p*E == offset + rounding
                assert G % modulus == 0 and abs(E) << h <= scale
                energy += E*E
                entries += 1
        assert energy << ((k+1)*n) <= N*scale**2
    if exhaustive:
        assert matrices == nonsingular == prod(2**N - 2**j for j in range(N))
    assert entries == matrices*N**k
    print(f"N={N} n={n} k={k} q={q} M={M} L={L} b={b} matrices={matrices} "
          f"invertible={nonsingular} entries={entries}")
    return entries


if __name__ == "__main__":
    small = list(gl(4))
    total = sum(check(small, 4, 3, 1, M, exhaustive=True) for M in (1, 2, 3))
    assert total == 3_870_720
    total += check(gl(2), 2, 4, 2, 1, exhaustive=True)
    total += sum(check(gl(3), 3, 3, 1, M, exhaustive=True) for M in (1, 2))
    # Upper triangular incidence A[i,y] = 1 iff i <= y. Also test an
    # invertible row permutation and three singular matrices.
    for N in (5, 8):
        order = tuple((1 << N) - (1 << i) for i in range(N))
        duplicate = (1,) + tuple(1 << i for i in range(N-1))
        larger = [order, order[::-1], (0,)*N, ((1 << N)-1,)*N, duplicate]
        assert [invertible(a) for a in larger] == [True, True, False, False, False]
        total += check(larger, N, 4, 2, 3)
        total += check(larger, N, 2, 3, 2 if N == 5 else 5)
    print(f"Passed {total} exact entry checks.")
