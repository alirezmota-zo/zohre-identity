"""Finite checks for consecutive Voros averages. Python 3.9+.

Run python3 avgtest.py with mpmath installed, or python3 avgtest.py --exact
for the standard-library checks only. No files or network access are used.
The numerical tests are sanity checks. They cannot certify RH or a limit.
"""

from fractions import Fraction as Q
from math import comb, prod
from sys import argv

MAX_N = 256


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def node(j):
    return Q(4*j-1, 2)


def legendre_rows():
    """Generate odd P_l by the three-term recurrence, low powers first."""
    old, row = [Q(1)], [Q(0), Q(1)]
    for degree in range(1, 2*MAX_N):
        if degree % 2:
            yield row[1::2]
        old, row = row, [((2*degree+1)*x-degree*y)/(degree+1)
                         for x, y in zip([Q(0)] + row, old + [Q(0)]*2)]


def weights(n, j):
    """Coefficient in Voros (36), with the alternating sign."""
    return Q((-1)**(n-j)*comb(2*n+2*j, n+j)*comb(n+j, 2*j),
             4**n * (2*j-1))


def exact_checks():
    previous = []
    # Test both the generic and an interpolating choice of s.
    pairs = [(Q(13, 7), Q(-8, 3)), (node(7), Q(3, 4))]
    states = [(Q(1), Q(1), Q(0)) for _ in pairs]
    count = 0
    for n, poly in enumerate(legendre_rows(), 1):
        a = node(n)
        residues = [old * (node(j)+a)/(node(j)-a)
                    for j, old in enumerate(previous, 1)]
        residues.append(2*a*prod((a+node(j))/(a-node(j)) for j in range(1,n)))
        for j, (r, old, c) in enumerate(zip(residues, previous+[0], poly), 1):
            b = node(j)
            require(r == (b*b-Q(1,4))*weights(n,j), ('Voros', n, j))
            require(r+old == 2*b*c, ('Legendre', n, j))
            count += 1
        require(sum(residues) == 2*n*n+n, ('sum of residues', n))
        require(Q(n,4*n-1)-Q(1,4) == Q(1,4*(4*n-1)), ('tail factor', n))
        for i, (s,z) in enumerate(pairs):
            A, p, total = states[i]
            p_new = p * (a+z)/(a-z)
            total += A * (p+p_new)/(s+a)
            A *= (a-s)/(a+s)
            require((s-z)*total == 1-A*p_new, ('interpolation', n, i))
            states[i] = A, p_new, total
        previous = residues
    print(f'Exact checks passed for {count} weights and Legendre coefficients,')
    print(f'and {len(pairs)*MAX_N} finite interpolation identities.')


def numerical_checks():
    from mpmath import mp
    # Alternating sums lose about 0.766 n decimal digits.
    mp.dps = MAX_N + 60
    c = (mp.euler-1-mp.log(mp.pi))/2

    # Synthetic boundary singularities at +/- gamma, one pair repeated.
    # g(y) = (exp(-y)-1)/y * sum d_gamma exp(i gamma y), y > 0.
    spectrum = [(s*mp.mpf(g), m) for s in (-1,1)
                for g,m in [('1.5',2), ('3.5',1)]]
    terms = [(g, -mp.j*m*g/(g*g+mp.mpf('0.25'))) for g,m in spectrum]
    C = mp.fsum(abs(d)**2 for g,d in terms)

    def kernel(h):
        # Integral of (1-e^-y)^2 cos(hy)/y^2 by integration by parts.
        def phi(x):
            z = x-mp.j*h
            return (z*mp.log(z)).real if z else 0
        return phi(2)-2*phi(1)+phi(0)

    def quadratic(fn):
        return mp.fsum((d*e.conjugate()).real*fn(g-h)
                       for g,d in terms for h,e in terms)

    energy = quadratic(kernel)
    u = mp.mpf('1e-20')
    abel = 2*u*quadratic(lambda h: mp.fsum(
        a*(1/(2*u+k-mp.j*h)).real for k,a in enumerate((1,-2,1))))
    require(abs(abel/C-1) < mp.mpf('1e-18'), 'synthetic Abel limit')

    data = []
    for j in range(1, MAX_N+1):
        a = 2*j-mp.mpf('0.5')
        X = 2*j*(2*j-1)*mp.factorial(j-1)*mp.zeta(2*j)/mp.pi**j
        M = (mp.log((a+2)/(2*mp.pi))-1)/(2*(a+2))
        H = mp.fsum(d*mp.log((a-mp.j*g)/(a+1-mp.j*g)) for g,d in terms).real
        data.append((mp.log(X), M*(a*a-mp.mpf('0.25')), H))

    def scale(q):
        return mp.mpf(q.numerator)/q.denominator

    references = ['0.069176395771', '0.22745427267', '0.45671413349']
    print('Numerical checks using', mp.dps, 'decimal digits')
    print('n   n(V_n(M)-log n-c)     r_n       synthetic log(n)*tail/C')
    for n, poly in enumerate(legendre_rows(), 1):
        if n in (32,64,128,256):
            # Parseval residual BEFORE removing coefficient n.
            ratio = mp.log(n)*energy/C
            require(mp.mpf('0.5') < ratio < 2, ('synthetic tail', n))
        b = mp.fsum(scale(p)*row[2] for p,row in zip(poly,data))
        energy -= (4*n-1)*b*b
        require(energy > 0, ('synthetic energy', n))
        if n <= 3 or n in (31,32,63,64,127,128,255,256):
            w = [scale(weights(n,j)) for j in range(1,n+1)]
            value = mp.fsum(x*r[0] for x,r in zip(w,data))
            if n <= 3:
                require(abs(value-mp.mpf(references[n-1])) < mp.mpf('1e-11'),
                        ('Voros (85)', n))
            delta = value-mp.log(n)-c
            if n in (32,64,128,256):
                model = mp.fsum(x*r[1] for x,r in zip(w,data))
                D = n*(model-mp.log(n)-c)
                require(abs(D-mp.mpf('0.25')) < 2*mp.log(n)/n, ('model', n))
                r = n*(delta+previous_delta)/2-mp.mpf('0.25')
                print(f'{n:3}', *(mp.nstr(v,10).rjust(15) for v in (D,r,ratio)))
            previous_delta = delta
    print('Numerical sanity checks passed. The synthetic spectrum is illustrative.')


if __name__ == '__main__':
    if argv[1:] not in ([], ['--exact']):
        raise SystemExit('Usage: python3 avgtest.py [--exact]')
    exact_checks()
    if not argv[1:]:
        numerical_checks()
