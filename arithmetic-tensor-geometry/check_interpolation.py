"""Exact finite tests of extension-ring interpolation for the zero-wire model.

Run with Python 3 and assertions enabled. All arithmetic is integral. The
last factor and every tensor entry are stored after multiplication by 2^b.
This checks examples. It does not prove the asymptotic bound.
"""
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O to enable the checks.")

# Monic lifts of irreducible polynomials over F_2, low coefficient first.
POLYNOMIALS = {
    1: (1, 1),
    2: (1, 1, 1),
    3: (1, 1, 0, 1),
    4: (1, 1, 0, 0, 1),
}


class Extension:
    """Elements of (Z/2^q Z)[T]/(F) in the basis 1,T,...,T^(n-1)."""

    def __init__(self, n, q):
        self.n = n
        self.q = q
        self.mod = 1 << q
        self.F = POLYNOMIALS[n]
        assert self.F[-1] == 1 and len(self.F) == n + 1
        self.zero = (0,) * n
        self.one = (1,) + (0,) * (n - 1)
        self.T = self.reduce([0, 1])

    def point(self, i):
        assert 0 <= i < (1 << self.n)
        return tuple((i >> j) & 1 for j in range(self.n))

    def add(self, x, y):
        return tuple((a + b) % self.mod for a, b in zip(x, y))

    def sub(self, x, y):
        return tuple((a - b) % self.mod for a, b in zip(x, y))

    def reduce(self, c):
        c = list(c)
        while len(c) > self.n:
            u = c.pop()
            j = len(c) - self.n
            for i in range(self.n):
                c[j+i] -= u * self.F[i]
        c += [0] * (self.n - len(c))
        return tuple(a % self.mod for a in c)

    def mul(self, x, y):
        c = [0] * (2 * self.n - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                c[i+j] += a * b
        return self.reduce(c)

    def power(self, x, e):
        r = self.one
        while e > 0:
            if e & 1:
                r = self.mul(r, x)
            x = self.mul(x, x)
            e >>= 1
        return r

    def inv(self, x):
        # Invert modulo 2 and double the number of valid bits at each step.
        assert any(a & 1 for a in x)
        y = self.power(x, (1 << self.n) - 2)
        valid = 1
        while valid < self.q:
            y = self.mul(y, self.sub(self.add(self.one, self.one), self.mul(x, y)))
            valid *= 2
        assert self.mul(x, y) == self.one
        return y

    def lagrange(self, points, i):
        p = [self.one]
        denominator = self.one
        for j, x in enumerate(points):
            if j == i:
                continue
            denominator = self.mul(denominator, self.sub(points[i], x))
            new = [self.zero] * (len(p) + 1)
            for a, p_a in enumerate(p):
                new[a] = self.sub(new[a], self.mul(p_a, x))
                new[a+1] = self.add(new[a+1], p_a)
            p = new
        inv_den = self.inv(denominator)
        p = [self.mul(c, inv_den) for c in p]
        for j, x in enumerate(points):
            v = self.zero
            for c in reversed(p):
                v = self.add(self.mul(v, x), c)
            assert v == (self.one if i == j else self.zero)
        return p


def construct(n, k, q, M):
    """Return the two local tables, with the last table scaled by 2^b."""
    assert n in POLYNOMIALS and k >= 2 and q >= 1 and M >= 1
    N, d = 1 << n, k - 1
    L = (N + M - 1) // M
    width = d * (n - 1) + 1
    D = (d * (L - 1) + 1) * width - 1
    h = q + k * n
    mass = (L * n * (1 << q)) ** d * (D + 1) * (1 << q)
    H = h + (mass - 1).bit_length()
    # B = 2^H, and the negative-power tail is at most mass/B.
    assert H >= q and mass * (1 << h) <= (1 << H)
    b = D * H
    S = Extension(n, q)
    for i in range(1, N):
        S.inv(S.point(i))
    points = [S.point(i) for i in range(L)]
    t_powers = [S.power(S.T, c) for c in range(width)]
    left, right = [], []
    for i, point in enumerate(points):
        p = S.lagrange(points, i)
        # Encode each monomial X^a T^c at exponent a*width+c.
        u = sum(p_ac << (H * (a * width + c))
                for a, p_a in enumerate(p) for c, p_ac in enumerate(p_a))
        # Read the constant coordinate of each X^a T^c after evaluation.
        weights = [S.mul(S.power(point, a), t_c)[0]
                   for a in range(d * (L - 1) + 1) for t_c in t_powers]
        assert len(weights) == D + 1 and all(0 <= w < S.mod for w in weights)
        v_scaled = sum(w << (H * (D - j)) for j, w in enumerate(weights))
        left.append(u)
        right.append(v_scaled)
    # Gate the local factors by group, padding incomplete and unused groups.
    U = [[left[i % L] if i // L == t else 0 for i in range(N)] for t in range(M)]
    V = [[right[i % L] if i // L == t else 0 for i in range(N)] for t in range(M)]
    return U, V, b, H, D


def check(n, k, q, M):
    U, V, b, H, D = construct(n, k, q, M)
    N, h = 1 << n, q + k * n
    scale = 1 << b
    count = overflows = tails = both = energy = 0
    for x in product(range(N), repeat=k - 1):
        t_prod = [prod(row[i] for i in x) for row in U]
        for y in range(N):
            z_scaled = sum(t_prod[t] * V[t][y] for t in range(M))
            assert isinstance(z_scaled, int) and z_scaled >= 0
            integer, tail = divmod(z_scaled, scale)
            delta = int(all(i == y for i in x))
            G, E_scaled = delta - integer, -tail
            assert G % (1 << q) == 0
            assert abs(E_scaled) * (1 << h) <= scale
            assert z_scaled + scale * G + E_scaled == scale * delta
            energy += E_scaled ** 2
            overflows += int(G != 0)
            tails += int(E_scaled != 0)
            both += int(G != 0 and E_scaled != 0)
            count += 1
    assert count == N ** k
    assert energy * (1 << ((k + 1) * n)) <= N * scale ** 2
    if n > 1 and k >= 3 and M < N:
        assert overflows and tails and both
    print(f'{n:2} {k:2} {q:2} {M:2} {D:4} {H:3} {b:6} {count:7} '
          f'{overflows:7} {tails:7} {both:7}')
    return count


if __name__ == '__main__':
    print(' n  k  q  M    D   H      b entries    G!=0    E!=0    both')
    cases = [(1, 3, 1, 1), (2, 3, 2, 1), (2, 5, 3, 3), (3, 4, 3, 3),
             (4, 2, 3, 1), (4, 3, 4, 1), (4, 4, 2, 6), (2, 3, 2, 5)]
    total = sum(check(*case) for case in cases)
    print(f'Passed {len(cases)} cases and {total} exact entry checks.')
