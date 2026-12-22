"""Finite checks for the prime and sampling arguments and the companion pair multiplier.
Use Python 3.10 or later. Only the standard library is needed.
The identities in the note require proofs independently of these examples.
"""
from fractions import Fraction as Q
from math import comb, prod, gcd, isqrt
from cmath import exp

cap = Q(18, 31)
assert Q(6, 11) < Q(29, 50) < cap
assert 2 - 1/cap == Q(5, 18)
assert 1-Q(29, 50) < Q(8, 19)
assert 1/Q(8, 19)-1 == Q(11, 8)
assert 1/(1-cap) == Q(31, 13)
r, k = Q(5, 18), Q(1, 2)
assert (r/2-k/2, 3*r/4-5*k/12, r-7*k/12) == (-Q(1,9), 0, -Q(1,72))
print("Bilinear, height and sampling exponents verified exactly.")

# A finite check of the zero-strip iteration for the exponent 7/3.
alpha, beta = 1-1/Q(7,3), Q(29,50)
assert Q(1,2) < alpha < beta < cap
theta = alpha
track = [theta]
while theta > Q(1,2):
    lam = beta*(Q(3,2)-theta)
    assert lam > Q(1,2)
    nxt = Q(1,2) + max(0,alpha-lam)
    assert nxt < theta
    theta = nxt
    track.append(theta)
print("Iteration for samples of exponent 7/3:", " -> ".join(map(str,track)))

# Transform of W_H - W_H''/4 on individual Fourier modes.
for b in range(1, 18):
    for j in range(-180, 181):
        d = Q(j,b)
        assert (1+d*d/4)*4/(4+d*d) == 1
# Example with a nonunit integral of W, using a finite sum of Fourier modes.
# This tests the multiplier, diagonal, and reference level, not a quadrature.
g = [11,15,15,32,37,46]
w = lambda d: 2/(1+d*d)
for y in (0, 0.25, 1.7, 3):
    lhs, rhs = 0j, 0j
    for u in g:
        for v in g:
            d = u-v
            phase = exp(1j*d*y)
            lhs += phase*w(d)
            rhs += phase * 4/(4+d*d)*(1+d*d/4)*w(d)
    ref = 7
    rhs -= ref*w(0)
    assert abs(lhs - ref*w(0)-rhs) < 1e-12
print("Fourier multiplier, ties and nonunit reference normalisation checked.")

def distance(x):
    y = x % 1
    return min(y,1-y)

def triangle(x):
    return max(0,4*distance(x)-1)

for d in range(1,104):
    for u in range(2*d):
        x = Q(u,d)
        assert triangle(x) == 4*distance(x)**2-distance(2*x)**2
        assert (d*triangle(x)).denominator == 1
print("Triangular identity and denominators checked through 103.")

def primes(n):
    return [p for p in range(2,n+1) if all(p%k for k in range(2,isqrt(p)+1))]

def divisors(n):
    return [d for d in range(1,n+1) if n % d == 0]

def mu(n):
    factors = [p for p in primes(n) if n%p == 0]
    return 0 if any(n%(p*p) == 0 for p in factors) else (-1)**len(factors)

# Dirichlet inverse of (-1)^(k-1)
inv = {n:sum(d*mu(n//d) for d in divisors(n) if d & (d-1)==0)
       for n in range(1,257)}
for n in inv:
    assert sum(inv[n//d]*(-1)**(d-1) for d in divisors(n)) == int(n==1)
print("Dirichlet convolution checked through 256.")

# Compare exact integers directly at m=2. For larger m avoid constructing
# the enormous powers. Cancel the common positive logarithmic factor D_m
# and enclose logs of all integers by exact rational intervals instead.
def log_small(t):
    # 1 <= t <= 2. Use 2*atanh((t-1)/(t+1)) with geometric tail.
    assert 1 <= t <= 2
    z = (t-1)/(t+1)
    v = z
    a = Q(0)
    for j in range(18):
        a += 2*v/(2*j+1)
        v *= z*z
    return a, a+2*v/(37*(1-z*z))

l2 = log_small(Q(2))
def log_bounds(n):
    a = n.bit_length()-1
    b = log_small(Q(n,1<<a))
    return tuple(a*u+v for u,v in zip(l2,b))

for m in (2,3,5,8,12,16):
    N = m*m
    pp = primes(4*N)
    dm = prod(pp)
    weights = [triangle(Q(N,p)) for p in pp]
    assert all((dm*f).denominator==1 for f in weights)
    C = comb(2*N,N)
    cl,ch = log_bounds(C)
    lo,hi = -ch,-cl
    for p,f in zip(pp,weights):
        l,h = log_bounds(p)
        lo += l*f
        hi += h*f
    l,h = log_bounds(m)
    verdicts = []
    for q in (1,2,4,8,16):
        yes = (q*lo > -m*l and q*hi < m*l)
        no = (q*hi <= -m*h or q*lo >= m*h)
        assert yes != no
        if m == 2:
            J = prod(p**int(dm*f) for p,f in zip(pp,weights))
            M = m**(m*dm)
            c, j = C**(q*dm), J**q
            assert yes == (c < M*j and j < M*c)
        verdicts.append("pass" if yes else "fail")
    print(f"m={m:2d}  q=1,2,4,8,16  {' '.join(verdicts)}")
print("Finite failures are compatible with an eventual bound. No limit is tested.")
