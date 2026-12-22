"""Certificate for positivity of the first 512 Voros coefficients.

Run with Python 3.9+ (standard library). All enclosures use integers only.
Pairs (l,h) enclose numbers in [l/S,h/S]. The program fails explicitly if
a lower endpoint is not positive; it does not assume RH or use a zero list.
"""
from math import comb, factorial

N = 512
BITS = 1664
S = 1 << BITS


def up(p, q):
    return -((-p)//q)


def arctan_inv(d):
    """Alternating series at 1/d, with the first omitted term <= 1/S."""
    lo = hi = k = 0
    power = d
    while True:
        den = (2*k+1)*power
        if den >= S:
            return lo-1, hi+1
        x = S if k % 2 == 0 else -S
        lo += x//den
        hi += up(x,den)
        power *= d*d
        k += 1


def machin():
    l,h = arctan_inv(5)
    u,v = arctan_inv(239)
    return 16*l-4*v, 16*h-4*u


def log_ratio(p,q):
    """log(p/q), 1 <= p/q <= 2, by 2 atanh(t), 0 <= t <= 1/3."""
    if not (q <= p <= 2*q):
        raise ValueError('range reduction failed')
    t = (p-q)*S
    l,h = t//(p+q), up(t,p+q)
    l2,h2 = l*l//S, up(h*h,S)
    lo = hi = 0
    m = BITS//3 + 2
    for k in range(m):
        lo += (2*l)//(2*k+1)
        hi += up(2*h,2*k+1)
        l,h = l*l2//S, up(h*h2,S)
    # Omitted tail <= 2*(1/3)^(2m+1)/(1-1/9) < 2^(-3m) < 1/S.
    return lo,hi+1


LOG2 = log_ratio(2,1)


def log_integer(x):
    k = x.bit_length()-1
    l,h = log_ratio(x,1 << k)
    return l + k*LOG2[0], h + k*LOG2[1]


def log_pi():
    l,h = machin()
    return (log_integer(l)[0]-BITS*LOG2[1],
            log_integer(h)[1]-BITS*LOG2[0])


def samples():
    """Return bounds for log(2 xi(2j))/(2j(2j-1)).

    Write tan x = sum T_j x^(2j-1)/(2j-1)!. The recurrence follows from
    (tan x)' = 1 + tan(x)^2. By Euler's even zeta evaluation,
    2 xi(2j) = pi^j j! T_j / ((4^j-1)(2j-2)!).
    """
    pl,ph = log_pi()
    T = [0,1]
    for j in range(1,N+1):
        if j > 1:
            T.append(sum(comb(2*j-2,2*i-1)*T[i]*T[j-i] for i in range(1,j)))
        l,h = log_integer(factorial(j)*T[j])
        u,v = log_integer((4**j-1)*factorial(2*j-2))
        d = 2*j*(2*j-1)
        yield (l-v+j*pl)//d, up(h-u+j*ph,d)


def voros(n,data):
    """Residue j at a_j=2j-1/2 has sign (-1)^(n-j) and magnitude
    binom(n-1,j-1) prod_{i=1}^n (2j+2i-1) / (2^(n-1)(n-1)!).
    """
    den = (1 << (n-1))*factorial(n-1)
    w = 1
    for i in range(1,n+1):
        w *= 2*i+1
    lo = hi = 0
    for j in range(1,n+1):
        l,h = data[j-1]
        if (n-j) % 2:
            l,h = -h,-l
        lo += w*l
        hi += w*h
        w,r = divmod(w*(2*j+2*n+1)*(n-j), j*(2*j+1))
        if r:
            raise ArithmeticError('residue recurrence not exact')
    return lo//den, up(hi,den)


def fixed(x):
    return f'{x//10**16}.{x%10**16:016d}'


def main():
    data = list(samples())
    min_lo = None
    width = 0
    print(f'Integer interval certificate, scale 2^{BITS}')
    print('   n   lower bound          upper bound')
    for n in range(1,N+1):
        l,h = voros(n,data)
        if not 0 < l <= h:
            raise ArithmeticError(f'positivity not certified at n={n}')
        if min_lo is None or l < min_lo:
            min_lo = l
        width = max(width,h-l)
        if n & (n-1) == 0 or n == N:
            print(f'{n:4}   {fixed(l*10**16//S)}   {fixed(up(h*10**16,S))}')
    print(f'Certified: Lambda_n >= {fixed(min_lo*10**16//S)} for 1 <= n <= {N}.')
    print(f'Largest internal interval width < 2^(-{BITS-width.bit_length()}).')


if __name__ == '__main__':
    main()
