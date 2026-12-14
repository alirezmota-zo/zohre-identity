"""Two-layer diagonal interpolation over Z/(2^q). Standard Python 3 only.

Each run checks all tuples in one full block, accounts for a truncated last
block by multiplicity, and uses disjoint supports for mixed-block tuples.
All inequalities are integer comparisons. These tests are finite examples.
"""
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Exponents of monic polynomials in F_2[T]. Irreducibility is checked below.
MODULI = {1: (1, 0), 2: (2, 1, 0), 3: (3, 1, 0), 4: (4, 1, 0),
          8: (8, 4, 3, 1, 0), 15: (15, 1, 0)}


def binary_remainder(x, modulus):
    while x.bit_length() >= modulus.bit_length():
        x ^= modulus << (x.bit_length() - modulus.bit_length())
    return x


def irreducible(m):
    f = sum(1 << j for j in MODULI[m])
    assert f.bit_length() == m + 1
    # Every reducible polynomial has a monic factor of degree <= m/2.
    return all(binary_remainder(f, g) != 0 for g in range(2, 1 << (m // 2 + 1)))


class Ring:
    """Monic quotient over the base ring, represented by coefficient tuples."""

    def __init__(self, degree, q):
        assert degree >= 1 and q >= 1 and irreducible(degree)
        self.degree = degree
        self.mod = 1 << q
        self.zero = self.lift([0])
        self.one = self.lift([1])
        self.T = self.lift([0, 1])

    def lift(self, coefficients):
        a = list(coefficients)
        while len(a) > self.degree:
            c = a.pop()
            offset = len(a) - self.degree
            for j in MODULI[self.degree][1:]:
                a[offset + j] -= c
        return tuple(x % self.mod for x in a + [0] * (self.degree - len(a)))

    def add(self, a, b):
        return tuple((x+y) % self.mod for x, y in zip(a, b))

    def neg(self, a):
        return tuple((-x) % self.mod for x in a)

    def mul(self, a, b):
        assert len(a) == len(b) == self.degree
        c = [0] * (2 * self.degree - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    c[i+j] += x*y
        return self.lift(c)

    def inverse(self, a):
        assert any(x % 2 for x in a)
        # Modulo 2 the exponent 2^degree-1 gives one. Repeated squaring
        # lifts that congruence to 2^q after at most q-1 further steps.
        e = ((1 << self.degree) - 1) * (self.mod // 2) - 1
        x, result = a, self.one
        while e:
            if e % 2:
                result = self.mul(result, x)
            x = self.mul(x, x)
            e //= 2
        assert self.mul(result, a) == self.one
        return result

    def powers(self, x, count):
        value = self.one
        for _ in range(count):
            yield value
            value = self.mul(value, x)


def interpolate(ring, count):
    """Produce all Lagrange polynomials on distinct binary representatives."""
    n = ring.degree
    assert 1 <= count <= 1 << n
    points = [tuple((i >> j) & 1 for j in range(n)) for i in range(count)]
    polynomials = []
    for i, x in enumerate(points):
        p = [ring.one]
        for j, y in enumerate(points):
            if i == j:
                continue
            scalar = ring.inverse(ring.add(x, ring.neg(y)))
            constant = ring.neg(ring.mul(scalar, y))
            expanded = [ring.zero] * (len(p) + 1)
            for a, u in enumerate(p):
                expanded[a] = ring.add(expanded[a], ring.mul(constant, u))
                expanded[a+1] = ring.add(expanded[a+1], ring.mul(scalar, u))
            p = expanded
        for j, y in enumerate(points):
            result = ring.zero
            for coeff in reversed(p):
                result = ring.add(ring.mul(result, y), coeff)
            assert result == (ring.one if i == j else ring.zero)
        polynomials.append(p)
    return points, polynomials


def layer(q, d, degree, count, inner=None):
    """Return dense coefficient lists for the codewords and linear decoders."""
    ring = Ring(degree, q)
    if inner is None:
        inner_u, inner_v = [[1]], [[1]]
    else:
        inner_u, inner_v = inner
    assert d * (len(inner_u[0]) - 1) < degree
    assert len(inner_v[0]) <= degree
    points, basis = interpolate(ring, count)
    width = d * (degree - 1) + 1
    m = (count - 1) * width + degree
    D = d * (m - 1)
    assert D + 1 == (d * (count - 1) + 1) * width
    out_u, out_v = [], []
    t_powers = list(ring.powers(ring.T, width))
    for x, p in zip(points, basis):
        evaluation = [ring.mul(xa, tc)
                      for xa in ring.powers(x, d * (count - 1) + 1)
                      for tc in t_powers]
        for u, v in zip(inner_u, inner_v):
            # Multiplication by the inner codeword occurs in the outer ring.
            w = ring.lift(u)
            assert w[:len(u)] == tuple(u)
            out = [0] * m
            for a, coeff in enumerate(p):
                out[a*width:a*width + degree] = ring.mul(w, coeff)
            out_u.append(out)
            # Discard coordinates above the inner product degree.
            out_v.append([sum(b*c for b, c in zip(v, value)) % ring.mod
                          for value in evaluation])
    assert all(len(row) == m for row in out_u)
    assert all(len(row) == D + 1 for row in out_v)
    return out_u, out_v


def multiply_raw(polys):
    """Ordinary product over Z, with no reduction by any modulus."""
    coeffs = [1]
    for p in polys:
        next_coeffs = [0] * (len(coeffs) + len(p) - 1)
        for i, a in enumerate(coeffs):
            if a:
                for j, b in enumerate(p):
                    next_coeffs[i+j] += a*b
        coeffs = next_coeffs
    return coeffs


def check(n, k, q, M, s):
    N, d, mod = 1 << n, k - 1, 1 << q
    L = (N + M - 1) // M
    J = (L + s - 1) // s
    t = max(1, (s - 1).bit_length())
    assert s >= 2 and J >= 2 and 1 <= M < N
    inner = layer(q, d, t, s)
    m = len(inner[0][0])
    D_in = d*(m-1)
    assert D_in < n
    for x in product(range(s), repeat=d):
        a = multiply_raw(inner[0][i] for i in x)
        assert len(a) == D_in + 1 <= n
        for y in range(s):
            assert sum(u*v for u, v in zip(a, inner[1][y])) % mod == int(all(i == y for i in x))
    u, v = layer(q, d, n, J, inner)
    u, v = u[:L], v[:L]
    D = (d * (J - 1) + 1) * (d * (n - 1) + 1) - 1
    assert D == d * (len(u[0]) - 1)
    assert all(sum(row) <= J*n*mod for row in u)
    assert all(sum(row) <= (D+1)*mod for row in v)
    h = q + k*n
    mass = (J*n*mod)**d * (D + 1) * mod
    H = h + (mass - 1).bit_length()
    b = H * D
    scale = 1 << b
    assert H >= q and (mass << h) <= (1 << H)
    U = [sum(a << (H*i) for i, a in enumerate(row)) for row in u]
    V = [sum(a << (H*(D-i)) for i, a in enumerate(row)) for row in v]
    full, last = divmod(N, L)
    assert full + int(last != 0) <= M
    total = energy = both = 0
    max_degree = 0
    for x in product(range(L), repeat=d):
        a = multiply_raw(u[i] for i in x)
        assert len(a) == D + 1
        max_degree = max(max_degree, max(i for i, c in enumerate(a) if c))
        encoded = prod(U[i] for i in x)
        assert encoded == sum(c << (H*i) for i, c in enumerate(a))
        for y in range(L):
            target = int(all(i == y for i in x))
            decoded = sum(c*w for c, w in zip(a, v[y]))
            assert decoded % mod == target
            z = encoded * V[y]
            integer, tail = divmod(z, scale)
            assert integer % mod == decoded % mod
            G, E = target - integer, -tail
            assert G % mod == 0 and (abs(E) << h) <= scale
            assert z + scale * G + E == target * scale
            copies = full + int(max(*x, y) < last)
            total += copies
            energy += copies * E**2
            both += copies * int(G != 0 and E != 0)
    assert total == full * L**k + last**k
    # A mixed-block tuple has zero diagonal and zero gated product in every term.
    assert (energy << ((k+1)*n)) <= N * scale**2
    assert both > 0 and max_degree <= D
    print(f'n={n} k={k} q={q} M={M} L={L} s={s} J={J} inner_degree<={D_in} '
          f'max_degree={max_degree} D={D} H={H} b={b} '
          f'tested={L**k} same_block={total} both={both}')
    return L**k


if __name__ == '__main__':
    cases = [(4, 3, 2, 3, 2), (8, 4, 3, 43, 2), (15, 3, 3, 2979, 3)]
    tested = sum(check(*params) for params in cases)
    print(f'Passed {len(cases)} cases and {tested} exact representative block tuples.')
