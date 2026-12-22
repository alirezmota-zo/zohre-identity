"""Finite checks of the Voros and triangular interpolation formulae.

Run with Python 3.9+ and mpmath: python3 check.py [N], default N=256.
No zero table or network access is used. The model column is a diagnostic,
not a numerical test of an asymptotic formula for the zeros.
"""
from fractions import Fraction as Q
from math import comb, factorial
from sys import argv
from mpmath import mp


def a(j):
    return Q(4*j - 1, 2)


def residues(n):
    """R[n,j] = 2 (-1)^(n-j) (j+1/2)_n / ((j-1)! (n-j)!)."""
    r = (-1)**(n-1) * Q(factorial(2*n+1), 4**n * factorial(n) * factorial(n-1)) * 2
    for j in range(1, n+1):
        yield r
        r *= -Q((2*j+2*n+1)*(n-j), (2*j+1)*j)


def inverse_row(k):
    """The coefficients multiplying v[n]+v[n-1] at the k-th node."""
    B = Q(1)
    for n in range(1, k+1):
        yield -B / (a(n)+a(k))
        B *= (a(n)-a(k)) / (a(n)+a(k))


def exact_matrix(m):
    """Test every column of the inverse with exact rational arithmetic."""
    signed = [[Q(0)] * m]
    for n in range(1, m+1):
        row = [(-1)**n*r for r in residues(n)]
        signed.append(row+[Q(0)]*(m-n))
        for j, r in enumerate(row, 1):
            d = 2*a(j)
            for i in range(1, n+1):
                if i != j:
                    d *= (a(j)+a(i))/(a(j)-a(i))
            assert r == (-1)**n*d
    for k in range(1, m+1):
        inv = list(inverse_row(k))
        for j in range(k):
            total = sum(inv[n-1]*(signed[n][j]+signed[n-1][j]) for n in range(1,k+1))
            assert total == int(j+1 == k)


def real(x):
    return mp.mpf(x.numerator)/x.denominator


def logX(s):
    """log(2 xi(s)), s an even positive integer."""
    h = s//2
    return mp.log(s*(s-1)) + mp.loggamma(h) - h*mp.log(mp.pi) + mp.log(mp.zeta(s))


def data(j):
    z = real(a(j))
    A, B, C = logX(2*j), logX(58*j-14), logX(82*j-20)
    return (A/(z*z-mp.mpf('0.25')),
            (A+C-2*B+4*z*mp.log(mp.pi**2/15))/(1+z)**5,
            (mp.log(2+z)-1-mp.log(2*mp.pi))/(2*(2+z)))


def bernoulli_check(m):
    """Recompute X(2h)/pi^h and the compensated ratio in Q."""
    bern = [Q(1)]
    for k in range(1, 82*m-19):
        if k % 2 and k > 1:
            bern.append(Q(0))
        else:
            bern.append(-sum(comb(k+1,i)*b for i,b in enumerate(bern))/(k+1))

    def c(h):
        return abs(bern[2*h]) * 2**(2*h-1) * factorial(h-1) / factorial(2*h-2)

    errors = []
    for j in range(1,m+1):
        z = real(a(j))
        ratio = c(j)*c(41*j-10)/(c(29*j-7)**2*15**(8*j-2))
        L, T, _ = data(j)
        errors += [abs(L-(mp.log(real(c(j)))+j*mp.log(mp.pi))/(z*z-mp.mpf('0.25'))),
                   abs(T-mp.log(real(ratio))/(1+z)**5)]
    return max(errors)


def check(N):
    # Maximal residue magnitudes are exponential. Allow generous guard digits.
    mp.dps = N+80
    exact_matrix(min(N,32))
    b_err = bernoulli_check(min(N,4))
    print(f'Exact residue and inverse matrices to n={min(N,32)}: OK')
    print(f'Bernoulli vs gamma at {min(N,4)} nodes, max absolute error: {mp.nstr(b_err,3)}')
    values = [data(j) for j in range(1,N+1)]
    signed = [(mp.zero,)*3]
    worst = [mp.zero]*3
    print('   n          Lambda_n              triangular v_n      V_n(model) - main term')
    for n in range(1,N+1):
        w = [real(r) for r in residues(n)]
        row = tuple(mp.fdot(w, col) for col in zip(*values[:n]))
        signed.append(tuple((-1)**n*x for x in row))
        inv = list(map(real,inverse_row(n)))
        for i in range(3):
            terms = [signed[k][i]+signed[k-1][i] for k in range(1,n+1)]
            worst[i] = max(worst[i],abs(mp.fdot(inv,terms)-values[n-1][i]))
        if n & (n-1) == 0 or n == N:
            model_error = row[2]-mp.log(n)-(mp.euler-mp.log(mp.pi)-1)/2
            print(f'{n:4d} {mp.nstr(row[0],14):>20} {mp.nstr(signed[n][1],14):>26} {mp.nstr(model_error,8):>20}')
    print('Maximum round-trip absolute errors (Voros, triangle, model):',
          ', '.join(mp.nstr(e,3) for e in worst))
    assert max(worst+[b_err]) < mp.mpf('1e-50')


if __name__=='__main__':
    check(int(argv[1]) if len(argv)>1 else 256)
