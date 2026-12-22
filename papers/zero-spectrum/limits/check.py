"""Sanity checks for the four-value test and comparison construction.

Run with Python 3.10+. No third-party packages are needed.
None of these finite tests proves an asymptotic assertion.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, cos, cosh, exp, pi, sin, sinh

# Green kernel from convolution with e^(-2 |.|).
def box(y, a):
    y = abs(y)
    if y <= a:
        return 1-exp(-2*a)*cosh(2*y)
    return exp(-2*y)*sinh(2*a)

def g(y,h):
    y = abs(y)
    c = 0.5/cosh(2*h)
    if y <= h:
        return 1-c-c*cosh(2*y)
    if y <= 2*h:
        return c*(cosh(4*h-2*y)-1)
    return 0.0

def simpson(f, a, b, n=1024):
    step = (b-a)/n
    return step/3 * (f(a)+f(b)+sum((2 if j%2==0 else 4)*f(a+j*step)
                                   for j in range(1,n)))

err = 0.
mode_err = 0.
for h in [0.25, 0.07, 0.011, 0.001]:
    c = 0.5/cosh(2*h)
    for j in range(2001):
        y = h*(j-1000)/320.
        err = max(err,abs(g(y,h)-box(y,h)+c*box(y,2*h)))
        assert g(y,h) >= -1e-15
    for d in [0., .125, 1., 7.1, 21., 50.]:
        # Derivative of the convolution of g with sin(d*y) at zero
        # versus the four evaluations of its smoothed mode.
        f = lambda y: d*cos(d*y)*g(y,h)
        lhs = 2*(simpson(f,0,h)+simpson(f,h,2*h))
        rhs = 4/(4+d*d)*2*(sin(d*h)-c*sin(2*d*h))
        mode_err = max(mode_err,abs(lhs-rhs))
assert err < 2e-15 and mode_err < 1e-10
print(f"Green kernel, maximum absolute discrepancy {err:.3g}")
print(f"Four-point multiplier, maximum absolute discrepancy {mode_err:.3g}")
for power in range(7):
    delta = Q(1)**power-Q(-1)**power-(Q(2)**power-Q(-2)**power)/2
    if power in (0,1,2,4,6):
        assert delta == 0
    if power == 3:
        assert delta == -6
print("Third difference cancels degrees 0, 1, 2 and all even test powers.")

# Exact finite sign law including even m and ties.
for m in range(1,13):
    for sign in [-1,1]:
        p=mean=pair=0
        for v in product((-1,1),repeat=m):
            s = sum(v)
            w = 1+sign*((s>0)-(s<0))
            p += w
            mean += w*v[0]
            if m > 1:
                pair += w*v[0]*v[1]
        assert p == 2**m and pair == 0
        assert Q(mean,p)==sign*Q(comb(m-1,(m-1)//2),2**(m-1))
print("Exact sign moments and binomial formula through group size 12 verified.")

# A two-point finite CUE calculation on a periodic grid. For q=2
# the symmetric density divided by uniform product measure is 1-cos(x-z).
# The frequencies are below the grid size in every coordinate.
grid = [2*pi*j/96 for j in range(96)]
def s(x): return sin(12*x+.3)
def mark(x): return .5+.3*cos(2*x)
z = u = v = t = pair = 0.
for x in grid:
    for y in grid:
        base=(1-cos(x-y))/len(grid)**2
        # m=2 signs in one group. Both means are 1/2, pair moment zero.
        adjusted=base*(1+.5*mark(x)*s(x)+.5*mark(y)*s(y))
        z += adjusted
        u += adjusted*s(x)
        pair += adjusted*s(x)*s(y)
        v += adjusted*mark(x)*mark(y)
        t += base*mark(x)*mark(y)
assert abs(z-1) < 1e-12 and abs(pair) < 1e-12
assert abs(u-.125) < 1e-12 and abs(v-t)<1e-12
print("Finite circular ensemble and secondary marks checked on a 96 x 96 grid.")

# Direct differentiation of one zero pair in the finite binomial formula.
def deriv(j,x):
    ans=Q()
    for k in range(1,j+1):
        a=Q(4*k-1,2)
        coeff=Q((-1)**(j-k)*comb(2*j+2*k,j+k)*comb(j+k,2*k),4**j*(2*k-1))
        ans += coeff*2*x*(1/(x*x+a*a)-1/(x*x+Q(1,4)))
    return ans

def exact_kernel(n,x):
    # Real part after removing the last half-angle, all rational.
    c,s = Q(1),Q(0)
    for k in range(1,n):
        a=Q(4*k-1,2)
        b,d = (a*a-x*x)/(a*a+x*x),2*a*x/(a*a+x*x)
        c,s=c*b-s*d,s*b+c*d
    a=Q(4*n-1,2)
    return 2*n*x*(a*c-x*s)/((x*x+Q(1,4))*(a*a+x*x))

for x in (Q(3,5),Q(127,13),Q(55,2),Q(1000,7)):
    last=deriv(1,x)
    for n in range(2,49):
        cur=deriv(n,x)
        assert Q((-1)**n*n,2)*(cur+last)==exact_kernel(n,x)
        last=cur
print("Single-pair derivative verified exactly for 188 parameter pairs.")
print("Finite checks passed. No statement about all indices is inferred.")
