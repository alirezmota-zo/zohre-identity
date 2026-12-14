"""Exact tests for Smith-factor precision bounds, Python 3.8+ standard library.

A is specified by row masks, least significant bit for column zero. We
compute the full ordered incidence flattening, using its distinct nonzero
row masks for the Smith and module computations. CRT checks then use every
ordered tuple, including repeated labels. No floating-point arithmetic.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, gcd, isqrt, prod
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O so every assertion is checked.")


def smith_factors(masks, N):
    """Smith algorithm by Euclidean row/column operations over the integers."""
    B = [[mask >> j & 1 for j in range(N)] for mask in masks]
    factors = []
    while B and B[0]:
        nr, nc = len(B), len(B[0])
        nz = [(abs(z), i, j) for i, row in enumerate(B)
              for j, z in enumerate(row) if z]
        if not nz:
            break
        _, i, j = min(nz)
        B[0], B[i] = B[i], B[0]
        for row in B:
            row[0], row[j] = row[j], row[0]
        if B[0][0] < 0:
            B[0] = [-z for z in B[0]]
        p = B[0][0]
        for i in range(1, nr):
            q = B[i][0] // p
            B[i] = [a - q*b for a, b in zip(B[i], B[0])]
        if any(row[0] for row in B[1:]):
            continue  # a nonzero remainder smaller than p
        for j in range(1, nc):
            q = B[0][j] // p
            for row in B:
                row[j] -= q*row[0]
        if any(B[0][1:]):
            continue
        bad = next((row for row in B[1:] if any(z % p for z in row)), None)
        if bad is not None:
            B[0] = [a+b for a, b in zip(B[0], bad)]
            continue
        assert not factors or p % factors[-1] == 0
        factors.append(p)
        B = [row[1:] for row in B[1:]]
    return tuple(factors)


def extend(span, col, Q):
    """Generate one new cyclic extension and record short coordinates."""
    zero = (0,) * len(col)
    shift = zero
    out = {}
    for j in range(Q):
        if j and shift in span:
            break
        for x, coords in span.items():
            y = tuple((a+b) % Q for a, b in zip(x, shift))
            assert y not in out
            out[y] = coords + (j,)
        shift = tuple((a+b) % Q for a, b in zip(shift, col))
    return out


def generators(masks, N, factors, q):
    """Independent generator count via explicit C/2C, then solve for weights."""
    Q = 1 << q
    cols = [tuple(row >> j & 1 for row in masks) for j in range(N)]
    zero = (0,) * len(masks)
    # Enumerate 2C directly, and add columns independent modulo 2C.
    U = {zero: ()}
    for col in cols:
        twice = tuple((2*a) % Q for a in col)
        if twice not in U:
            U = extend(U, twice, Q)
    size2 = len(U)
    idx = []
    for j, col in enumerate(cols):
        if col not in U:
            before = len(U)
            U = extend(U, col, Q)
            assert len(U) == 2*before
            idx.append(j)
    mu = len(idx)
    assert len(U) == size2 * 2**mu
    assert len(U) == prod(Q//gcd(Q, z) for z in factors)
    assert mu == sum(z % Q != 0 for z in factors)
    # Rebuild using only the chosen original columns, without seeding 2C.
    V = {zero: ()}
    for j in idx:
        V = extend(V, cols[j], Q)
    assert U.keys() == V.keys()
    coeffs = [V[col] for col in cols]
    assert all(0 <= z < Q for v in coeffs for z in v)
    return idx, coeffs, len(U)


@lru_cache(None)
def prime_list(t, s, L):
    assert t >= 7 and 2**(s-1) >= (1 << t)*s
    primes = []
    for p in range((1 << (t-1))+1, 1 << s, 2):
        if all(p % j for j in range(3, isqrt(p)+1, 2)):
            primes.append(p)
            if len(primes) == L:
                return primes
    raise AssertionError("not enough primes")


def crt(rows, d, q, F, idx, coeffs, M):
    N, mu = len(rows), len(idx)
    n, k, Q = max(1, (N-1).bit_length()), d+1, 1 << q
    h = q+k*n
    H = h+q+n
    t, L = H+q+2, (mu+M-1)//M
    # Section 4 uses the same s for prime selection and grid precision.
    s = 2*t+1
    b = H+1+s*L*d
    assert s <= 6*h and H+1 <= 2*h and L*M <= 2*mu
    assert M*(h+b) <= (12*k-9)*mu*h
    assert 2*k*M*(h+b) >= ((2*k-1)*mu+M)*h
    if M < mu:
        assert b >= h and 2*b*M >= (mu-M)*(2*h-n)
    scale = 1 << b
    ps = prime_list(t, s, L)
    P = prod(ps)
    selectors = [(P//p) * pow(P//p, -1, p) for p in ps]
    U = [[sum(selectors[j % L] * (row >> idx[j] & 1)
              for j in range(g*L, min((g+1)*L, mu))) % P
          for row in rows] for g in range(M)]
    v = [scale*Q*(p//Q)//p for p in ps]
    # Combine final-site coefficients before multiplying the shared tables.
    V = [[sum(c[j]*v[j % L] for j in range(g*L, min((g+1)*L, mu)))
          for g in range(M)] for c in coeffs]
    energy = 0
    for x, mask in F:
        factors = [prod(u[i] for i in x) for u in U]
        residuals = []
        for j, y in enumerate(idx):
            factor, p = factors[j//L], ps[j % L]
            quotient, bit = divmod(factor, p)
            assert bit == (mask >> y & 1)
            G = -Q * (p//Q) * quotient
            E = (bit-G)*scale - factor*v[j % L]
            assert (abs(E) << H) <= scale
            residuals.append(E)
        for y, c in enumerate(coeffs):
            T = (mask >> y) & 1
            Z = sum(u*w for u, w in zip(factors, V[y]))
            E = sum(z*e for z, e in zip(c, residuals))
            assert (T*scale-Z-E) % (Q*scale) == 0
            assert (abs(E) << h) <= scale
            energy += E*E
    assert energy << ((k+1)*n) <= N*scale*scale
    return N**k



def binary_rank(rows):
    pivots = {}
    for mask in rows:
        while mask:
            j = mask.bit_length()-1
            if j not in pivots:
                pivots[j] = mask
                break
            mask ^= pivots[j]
    return len(pivots)


def extremal_checks():
    """Test every initial subset family through binary rank four.

    Use the first N nonempty subsets ordered by size. Once the subsets
    run out, append zero labels. Repeated flattening rows can be dropped.
    """
    cases = moduli = 0
    for rho in range(1, 5):
        labels = sorted(range(1, 1 << rho), key=lambda u: (bin(u).count('1'), u))
        for N in range(rho, (1 << rho)+2):
            chosen = labels[:N] + [0]*max(0, N-len(labels))
            rows = tuple(sum((bin(u & v).count('1') % 2) << j
                             for j,v in enumerate(chosen)) for u in chosen)
            assert binary_rank(rows) == rho
            masks = {(1 << N)-1}
            for d in range(1, 6):
                masks = {m & row for m in masks for row in rows} - {0}
                actual = smith_factors(sorted(masks), N)
                expected = tuple(2**max(0, bin(u).count('1')-d) for u in chosen if u)
                assert actual == expected
                cases += 1
                for q in range(1, 6):
                    mu = sum(z % (1 << q) != 0 for z in actual)
                    assert mu == min(N, sum(comb(rho,j) for j in range(1,min(d+q-1,rho)+1)))
                    moduli += 1
    print(f"Initial subset families through rank 4: {cases} Smith lists, "
          f"{moduli} extremal counts")

def check(rows, d, qs, stats, label=None):
    N = len(rows)
    assert N >= 1 and d >= 1 and all(0 <= row < 2**N for row in rows)
    F = []
    for x in product(range(N), repeat=d):
        mask = (1 << N)-1
        for i in x:
            mask &= rows[i]
        F.append((x, mask))
    masks = sorted({mask for _,mask in F if mask})
    factors = smith_factors(masks, N)
    rho = binary_rank(rows)
    stats['flattenings'] += 1
    mu_seq = []
    for q in qs:
        Q = 1 << q
        idx, coeffs, size = generators(masks, N, factors, q)
        mu = len(idx)
        assert rho <= mu <= min(N, sum(comb(rho,j) for j in range(1,min(d+q-1,rho)+1)))
        mu_seq.append(mu)
        stats['largest_span'] = max(stats['largest_span'], size)
        stats['modules'] += 1
        stats['zero_modules'] += int(mu == 0)
        stats['nonunit_visible'] += int(any(z % 2 == 0 and z % Q != 0 for z in factors))
        stats['fewer_than_columns'] += int(mu < len({tuple(row >> j & 1 for row in rows)
                                                 for j in range(N)} - {(0,)*N}))
        for x, mask in F:
            basis = [prod(rows[i] >> j & 1 for i in x) for j in idx]
            for y, c in enumerate(coeffs):
                Z = sum(a*z for a,z in zip(basis,c))
                assert ((mask >> y & 1)-Z) % Q == 0
                stats['integral_entries'] += 1
        for M in range(1, mu+1):
            stats['crt_entries'] += crt(rows, d, q, F, idx, coeffs, M)
            stats['crt_instances'] += 1
    if label is not None:
        print(f"{label} N={N} d={d} Smith={factors} q={qs} mu={tuple(mu_seq)}")
    return factors, tuple(mu_seq)


def main():
    stats = Counter()
    for N in (1, 2, 3):
        for rows in product(range(1 << N), repeat=N):
            for d in (1, 2, 3):
                check(rows, d, (1, 2, 3), stats)
        print(f"Exhaustive N={N} matrices={2**(N*N)} d=1,2,3 q=1,2,3")
    rng = Random(20261214)
    for _ in range(96):
        rows = tuple(rng.randrange(16) for _ in range(4))
        for d in (1, 2, 3):
            check(rows, d, (1, 2, 3), stats)
    print("Sample N=4 matrices=96 d=1,2,3 q=1,2,3")
    for r in (2, 3):
        N = (1 << r)-1
        A = tuple(sum((bin(i & j).count('1') % 2) << (j-1)
                      for j in range(1, N+1)) for i in range(1, N+1))
        for d in (1, 2):
            qs = (1, 2, 3) if d == 1 or r == 2 else (1, 2)
            _, mu = check(A, d, qs, stats, 'Binary dot product')
            assert mu[0] == (r if d == 1 else r*(r+1)//2)
            assert mu[-1] == N
    extremal_checks()
    print("Exact checks passed.")
    for key, value in sorted(stats.items()):
        print(f"{key}={value}")


if __name__ == '__main__':
    main()
