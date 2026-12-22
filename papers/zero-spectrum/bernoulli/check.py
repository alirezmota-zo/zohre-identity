#!/usr/bin/env python3
"""Exact finite tests for Small values of rational Bernoulli products.

Only the Python standard library is needed. Bounds on logarithms use fixed
point integers and positive Taylor series, with outward rounding. No zeta
values, tabulated Bernoulli numbers, or assumed information on zeros enter.
"""
from fractions import Fraction
from math import comb, factorial, prod

MAX_M = 20
N = MAX_M**2
BITS = N + 80
SCALE = 1 << BITS
TERMS = BITS // 3 + 2


def ceildiv(a, b):
    return -((-a) // b)


def log_unit(p, q):
    """Enclose SCALE * log(p/q) for 1 <= p/q <= 2."""
    assert 0 < q <= p <= 2*q
    # z=(p-q)/(p+q) in [0,1/3]. Move from z^(2k+1) to z^(2k+3)
    # with directed rounding. The terms omitted after TERMS terms total
    # at most 2 * (1/3)^(2*TERMS+1) / (1 - 1/9) < 1/SCALE.
    a, b = p-q, p+q
    lo, hi = SCALE*a // b, ceildiv(SCALE*a, b)
    left = right = 0
    for k in range(TERMS):
        left += (2*lo) // (2*k+1)
        right += ceildiv(2*hi, 2*k+1)
        lo, hi = lo*(a*a) // (b*b), ceildiv(hi*(a*a), b*b)
    return left, right+1


LOG_TWO = log_unit(2, 1)


def add_scaled(interval, c, other):
    lo, hi = other if c >= 0 else other[::-1]
    return interval[0] + c*lo, interval[1] + c*hi


def log_bounds(value):
    p, q = value.numerator, value.denominator
    e = p.bit_length() - q.bit_length()
    p, q = p << max(-e, 0), q << max(e, 0)
    if p < q:
        p, e = p << 1, e-1
    return add_scaled(log_unit(p, q), e, LOG_TWO)


def even_bernoulli(count):
    # Multiplying t/(exp(t)-1) by exp(t)-1 and using B_1=-1/2
    # gives the recurrence for the even terms. The odd terms beyond
    # B_1 vanish since t/(exp(t)-1) + t/2 is even.
    numbers = [Fraction(1)]
    for k in range(1, count+1):
        c = 2*k+1
        total = sum(comb(c, 2*j)*v for j, v in enumerate(numbers))
        numbers.append((Fraction(c, 2)-total)/c)
    return numbers


def binomial_log(n, values):
    interval = (0, 0)
    for k in range(n+1):
        interval = add_scaled(interval, (-1)**k * comb(n, k), values[k])
    return interval


def main():
    assert 9*SCALE < 4 * 3**(2*TERMS+1)
    bern = even_bernoulli(N+1)
    assert bern[:5] == [1, Fraction(1, 6), Fraction(-1, 30),
                        Fraction(1, 42), Fraction(-1, 30)]
    b = [2**(2*k+1)*factorial(k)*abs(bern[k+1])/factorial(2*k)
         for k in range(N+1)]
    p = [Fraction(4*k+3) for k in range(N+1)]
    logb, logp = list(map(log_bounds, b)), list(map(log_bounds, p))
    print(f'Fixed-point scale 2^{BITS}, {TERMS} positive-series terms.')
    print('Bounds on log(S) / (-log(P)), multiplied by 10^6 and rounded outward')
    print(' m       n        lower        upper    P < S    S < 1/P')
    for m in range(2, MAX_M+1):
        n = m*m
        a = binomial_log(n, logb)
        c = binomial_log(n, logp)
        assert c[1] < 0
        quotients = [Fraction(10**6*t, -u) for t in a for u in c]
        low, high = min(quotients)//1, -((-max(quotients))//1)
        assert a[0] > c[1] or a[1] < c[0]
        assert a[1] < -c[1] or a[0] > -c[0]
        passes = a[0] > c[1], a[1] < -c[1]
        print(f'{m:2} {n:7} {low:12} {high:12} {str(passes[0]):>8} {str(passes[1]):>10}')
        if m <= 3:
            # Direct rational products for a second check at small orders.
            S, P = [prod(row[k]**((-1)**k * comb(n, k)) for k in range(n+1))
                    for row in (b, p)]
            assert passes == (P < S, S*P < 1)
    print('Direct rational product comparisons agree for m = 2, 3.')
    # Strict margin in the conditional estimate from pi < 22/7.
    assert 22*Fraction(1, 21)-1 == Fraction(1, 21)
    assert 4*Fraction(3, 4)*Fraction(7, 4)/41 < Fraction(1, 2)
    print('Rational constants in the conditional margin checked.')


if __name__ == '__main__':
    main()
