"""Second computation for the 512 signs in spectrum.tex, Python 3.9+.

Uses Bernoulli numbers, decimal logarithms, a different pi formula and
the closed binomial weights. Only the final comparison calls positivity.py.
The proof certificate in positivity.py does not depend on this program.
"""
from decimal import Decimal, localcontext
from fractions import Fraction
from math import comb, factorial

N = 512
S = 10**510


def atan_interval(d):
    low = high = 0
    k, power = 0, d
    while (2*k+1)*power < S:
        q = (2*k+1)*power
        v = (-1)**k * S
        low += v//q
        high -= (-v)//q
        k, power = k+1, power*d*d
    return low-1, high+1


def log_interval(x):
    # Decimal.ln is correctly rounded. At 540 digits and ln x < 10^5,
    # the absolute error after the exact scale shift is < 10^(-24).
    if not 1 <= x < 10**10000:
        raise ArithmeticError('log input out of range')
    with localcontext() as ctx:
        ctx.prec = 540
        y = int(Decimal(x).ln().scaleb(510))
        return y-1, y+2


def log_values():
    # pi/4 = atan(1/2) + atan(1/3)
    a,b = atan_interval(2)
    c,d = atan_interval(3)
    l,h = log_interval(S)
    low = log_interval(4*(a+c))[0]-h
    high = log_interval(4*(b+d))[1]-l
    bernoulli = [Fraction(1)]
    for j in range(1,N+1):
        t = 2*j+1
        bj = (Fraction(t,2)-sum(comb(t,2*k)*bernoulli[k]
                                for k in range(j)))/t
        bernoulli.append(bj)
        ratio = 2**(2*j-1)*factorial(j-1)*abs(bj)/factorial(2*j-2)
        a,b = log_interval(ratio.numerator)
        c,d = log_interval(ratio.denominator)
        yield a-d+j*low, b-c+j*high


def signs():
    samples = list(log_values())
    central = [comb(2*j,j) for j in range(2*N+1)]
    for n in range(1,N+1):
        low = high = 0
        for j in range(1,n+1):
            l,h = samples[j-1]
            if (n+j)%2:
                l,h = -h,-l
            c = central[n+j]*comb(n+j,2*j)
            low += c*l//(2*j-1)
            high -= (-c*h)//(2*j-1)
        l,h = low//(4**n), -((-high)//(4**n))
        if not 0 < l <= h:
            raise ArithmeticError(f'sign test failed at {n}')
        yield l,h


def main():
    results = list(signs())
    print('Bernoulli and binomial computation at scale 10^510')
    print(f'Positive lower endpoints: {len(results)}')
    print('Minimum lower endpoint rounded down to 16 places: 0.%016d' %
          (min(l for l,h in results)*10**16//S))
    import positivity as primary
    if len(results) != primary.N:
        raise ArithmeticError('different index ranges')
    data = list(primary.samples())
    for n,(l,h) in enumerate(results,1):
        a,b = primary.voros(n,data)
        if not (0 < a <= b and a*S <= h*primary.S and l*primary.S <= b*S):
            raise ArithmeticError(f'interval comparison failed at {n}')
    print(f'Overlaps with positivity.py: {len(results)} of {N}')


if __name__ == '__main__':
    main()
