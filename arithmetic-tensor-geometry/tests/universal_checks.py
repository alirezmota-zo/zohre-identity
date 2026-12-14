"""Exact finite tests for universal binary tensor encoding and dyadic clearing.

Run with Python 3.8+ and assertions enabled. The tensor test uses only
integers. The independent determinant test expands all mixed partials
that can be nonzero, using rational coefficients.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O for exact checks.")


def check_tensor(T, n, k, q, M):
    """T[a*N+y] uses a=sum_i x_i N^i with the first input least significant."""
    N, d = 1 << n, k-1
    P = N**d
    assert n >= 1 and k >= 2 and q >= 1 and 1 <= M <= P
    assert len(T) == P*N and all(bit in (0, 1) for bit in T)
    h = q + k*n
    w = h+1
    g = M.bit_length()-1
    M0, low = 1 << g, n*d-g
    R = 1 << low
    assert M0 <= M < 2*M0 and M0*R == P
    b = w*(R-1)
    scale = 1 << b
    assert b*M < 2*w*P

    def local(m, i, x):
        # The split can occur inside a digit. Each site checks only the
        # high bits in its own digit and contributes its low-bit weight.
        digit = x << (n*i)
        high_mask = ((N-1) << (n*i)) >> low
        if m >= M0 or (digit >> low) != (m & high_mask):
            return 0
        return 1 << (w*(digit & (R-1)))

    U = [[[local(m, i, x) for x in range(N)] for i in range(d)]
         for m in range(M)]
    # V stores the final table scaled by 2**b, with unused terms zero.
    V = [[sum(T[(m*R+s)*N+y] << (w*(R-1-s)) for s in range(R))
          for y in range(N)] if m < M0 else [0]*N for m in range(M)]
    energy = entries = 0
    for x in product(range(N), repeat=d):
        a = sum(xi*N**i for i, xi in enumerate(x))
        group, j = divmod(a, R)
        weights = [prod(row[i][xi] for i, xi in enumerate(x)) for row in U]
        assert all(f == (1 << (w*j) if m == group else 0)
                   for m, f in enumerate(weights))
        for y in range(N):
            # Z and E here are integer numerators on the common grid.
            Z = sum(f*row[y] for f, row in zip(weights, V))
            G = -sum(T[(group*R+s)*N+y] << (w*(j-s)) for s in range(j))
            E = -sum(T[(group*R+s)*N+y] << (w*(R-1+j-s))
                     for s in range(j+1, R))
            assert isinstance(Z, int) and G % (1 << q) == 0
            assert T[a*N+y]*scale == Z + G*scale + E
            assert E <= 0 and (abs(E) << h) <= scale
            if M == P:
                assert b == G == E == 0
            energy += E*E
            entries += 1
    assert entries == N**k and (energy << ((k+1)*n)) <= N*scale**2
    return entries


def tensor_tests():
    total = runs = 0
    for k in (2, 3):
        N = 2
        count = 0
        for T in product((0, 1), repeat=N**k):
            for q in (1, 3):
                for M in range(1, N**(k-1)+1):
                    count += check_tensor(T, 1, k, q, M)
                    runs += 1
        print(f"Exhaustive N=2 k={k} tensors={2**(N**k)} q=1,3 all M entries={count}")
        total += count
    rng = Random(5271)
    for n, k, q in [(1, 4, 2), (2, 3, 2), (2, 4, 1), (3, 3, 3)]:
        N = 1 << n
        P = N**(k-1)
        budgets = sorted({1, 2, 3, 5, P//2, P//2+1, P-1, P})
        tests = [(0,)*(N*P), (1,)*(N*P),
                 tuple(i % 2 for i in range(N*P)),
                 tuple(int(a == y*((P-1)//(N-1))) for a in range(P) for y in range(N))]
        tests.extend(tuple(rng.randrange(2) for _ in range(N*P)) for _ in range(3))
        count = 0
        for T in tests:
            for M in budgets:
                count += check_tensor(T, n, k, q, M)
                runs += 1
        print(f"Sample N={N} k={k} tensors={len(tests)} q={q} M={budgets} entries={count}")
        total += count
    print(f"Tensor checks passed for {runs} parameter instances and {total} entries.")


def partial_polynomials(A, Z, size):
    """Expand H(A+tZ) for every potentially nonzero partial H of det.

    Each permutation monomial is squarefree. Differentiating by a subset
    removes exactly those variables. Repetition of an entry, row or
    column makes every monomial vanish. The empty subset gives det itself.
    """
    out = defaultdict(lambda: [Fraction(0)]*(size+1))
    for perm in permutations(range(size)):
        inversions = sum(perm[i] > perm[j] for i, j in combinations(range(size), 2))
        cells = tuple(i*size + j for i, j in enumerate(perm))
        for order in range(size+1):
            for partial in combinations(cells, order):
                poly = [Fraction((-1)**inversions)]
                for u in cells:
                    if u in partial:
                        continue
                    extended = [Fraction(0)]*(len(poly)+1)
                    for j, c in enumerate(poly):
                        extended[j] += c*A[u]
                        extended[j+1] += c*Z[u]
                    poly = extended
                for j, c in enumerate(poly):
                    out[partial][j] += c
    return out


def grid_bits(values):
    b = max(c.denominator.bit_length()-1 for c in values)
    assert all((1 << b) % c.denominator == 0 for c in values)
    return b


def determinant_tests():
    size = 4
    A = [int(i == j) + (3*i + 2*j + i*j) % 5 for i in range(4) for j in range(4)]
    u, v = (1, 3, 5, 7), (1, 4, 3, 2)
    r, s = (4, 1, 0, -3), (2, 7, 8, -1)
    # Both rank-one terms require four grid bits, but their sum needs
    # only two. The second numerator is congruent to -u v^T modulo 4.
    X = [Fraction(ui*vj, 16) for ui in u for vj in v]
    Y = [Fraction((-ui+4*ri)*(vj+4*sj), 16)
         for ui, ri in zip(u, r) for vj, sj in zip(v, s)]
    S = [x+y for x, y in zip(X, Y)]
    assert [grid_bits(Z) for Z in (X, Y, S)] == [4, 4, 2]
    for name, Z, M in [('X', X, 1), ('Y', Y, 1), ('X+Y', S, 2)]:
        b = grid_bits(Z)
        polys = partial_polynomials(A, Z, size)
        # 1 + 16 + 72 + 96 + 24 partials of orders zero through four.
        assert len(polys) == 209
        for poly in polys.values():
            assert all(c == 0 for c in poly[M+1:])
        assert any(poly[M] for poly in polys.values())
        for poly in polys.values():
            for j, c in enumerate(poly):
                assert (c*(1 << (b*j))).denominator == 1
            for t in (-1, 1):
                value = sum(c*t**j for j, c in enumerate(poly))
                assert (value*(1 << (b*M))).denominator == 1
        if M == 2:
            assert any(key and poly[2].denominator == sum(poly).denominator == 16
                       for key, poly in polys.items())
        print(f"det4 Z={name} M={M} b={b} partials={len(polys)} max_degree={M} "
              f"clearing_exponent={b*M}")


if __name__ == "__main__":
    tensor_tests()
    determinant_tests()
