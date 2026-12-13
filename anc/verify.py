"""Exact checks of the two families and three rational values, Python 3.10+.

This is a finite search. No floating point values, zeta approximations,
or assertions about algebraic independence enter this computation.
"""
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, isqrt

LIMIT = 2000


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def triples(limit):
    """Loop over endpoints and recover the middle odd square."""
    for c in range(3, limit + 1):
        qc = (2*c - 1)**2
        for a in range(c - 1):
            if a == 1:
                continue  # index zero already represents 1 squared
            middle = (qc + (2*a - 1)**2) // 2
            u = isqrt(middle)
            if u*u == middle:
                b = (u + 1) // 2
                require(a < b < c and u % 2 == 1, "malformed progression")
                yield a, b, c


def cancellation(a, b, c):
    """Test proportionality of Laurent exponents, without weights or parametrisation."""
    mult = ((a, 1), (b, -2), (c, 1))
    # The indices a,b,c are distinct, so odd entries cannot cancel each other.
    odd = {s: t for s, t in mult if s % 2}
    pi = sum(t * (-(s//2) if s % 2 else s//2) for s, t in mult)
    require(pi or odd, "unexpected constant")
    if len(odd) != 1:
        return
    q, power = next(iter(odd.items()))
    # The unique odd entry must occur at n or n+1. Both signs are tested.
    for n, pp, zp in [(q - 1, 1 - q, 1), (q, q + 1, -1)]:
        if pi * zp == power * pp:
            yield (a, b, c, n, -power // zp)


def formulas(limit):
    r = 1
    while 2*r*(r+1) <= limit:
        n = 2*r*r
        yield (n-2*r, n+1, n+2*r, n, 2)
        r += 1
    j = 1
    while 3*(j+1)**2-1 <= limit:
        a, b, c = 3*j*j-1, 3*j*(j+1)+2, 3*(j+1)**2-1
        yield (a, b, c, a if a % 2 else c, 1)
        j += 1


@cache
def bernoulli(k):
    if k == 0:
        return Q(1)
    return -sum(comb(k+1, i)*bernoulli(i) for i in range(k)) / (k+1)


def E(k):
    """Coefficient in zeta(2k) = E(k) pi^(2k), k positive."""
    return 2**(2*k-1) * abs(bernoulli(2*k)) / factorial(2*k)


def C(s):
    """Rational part of X(s) after removing powers of pi and odd zeta values."""
    if s == 0:
        return Q(1)
    k = s // 2
    if s % 2:
        return Q(2*k*factorial(2*k+1), 4**k * factorial(k))
    return 2*(2*k-1) * factorial(k) * E(k)


def rational(t):
    a, b, c, n, e = t
    p = 1/E(n//2) if n % 2 == 0 else E((n+1)//2)
    return p**e * C(a) * C(c) / C(b)**2


def main():
    candidates = list(triples(LIMIT))
    found = {t for triple in candidates for t in cancellation(*triple)}
    expected = set(formulas(LIMIT))
    require(found == expected, f"Mismatch: {found ^ expected}")
    counts = {e: sum(t[-1] == e for t in found) for e in (1, 2)}
    require((len(candidates), len(found), counts) == (1813, 55, {1: 24, 2: 31}),
            "enumeration count")
    print(f"c <= {LIMIT}: {len(candidates)} progressions, {len(found)} matches")
    print(f"e=2: {counts[2]} matches, e=1: {counts[1]} matches")
    first = sorted(found, key=lambda t: t[2])[:3]
    targets = [Q(8, 15), Q(86375, 93184), Q(707584, 773955)]
    require([rational(t) for t in first] == targets, "rational constants")
    for t in first:
        print(f"(a,b,c,n,e) = {t}  gives  {rational(t)}")
    print("PASS: endpoint enumeration, both parametrisations and three constants.")


if __name__ == "__main__":
    main()
