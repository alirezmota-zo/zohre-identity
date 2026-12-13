"""Exact and interval checks of the example in the rank paper, Section 1.4."""
from fractions import Fraction
from math import ceil
from flint import arb, ctx

def check(condition, why):
    if not condition:
        raise ArithmeticError(why)

ctx.prec = 256
M, k = 16, 0
d = Fraction(1, M*M) / ((M+1)**2 + Fraction(25,4))**2
ell = ceil(8*(k+1)/d**2)
check(d == Fraction(1,22316176) and ell == 3984093690103808, "iterations")
# The degree equals 2^(ell+1)-1. Bound the coefficient on the log scale
# well away from integer boundaries. For D >= 1, D-1 is the same decimal
# length as D unless D is a power of ten. Here D is a positive power of two.
log10_degree_plus_one = (ell+1)*arb(2).log()/arb(10).log()
digits = 1199331706256845
check(digits-1 < log10_degree_plus_one < digits, "degree digits")
print("M", M, "k", k, "d", d, "iterations", ell, "degree digits", digits)
# First two pivots for family I at s=3, epsilon=1/2.
e = Fraction(1,4)
L = 9
r = ceil(2*L/e)
n = 2*(r+1)**2
growth = L**(n-2)
c = Fraction(growth,L-1)
r_next = ceil(2*(L-1)*(1+growth)/(e/2))
n_next = 2*(1+r_next)**2
check((r,n)==(72,10658), "first sample")
check(10**10167 < c < 10**10168, "integer digits")
check(2*10**20341 < n_next < 3*10**20341, "second sample")
print("First sample n =", n, "and the integer part of c has 10168 digits")
print("Second sample n lies strictly between 2*10^20341 and 3*10^20341")
