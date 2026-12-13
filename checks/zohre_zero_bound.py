"""Certificate for 14.134 < gamma_1 < 14.135 from twenty Zohre products.

Run with Python 3.10+ and python-flint 0.9.0. No network or zeta zero
table is used. See papers/Two-Zeros.pdf, Sections 2 and 3.
The analytic inputs are the product formulas for heights (using RH)
in The Zohre Identity, v1.2.0, Theorem 4.1. The base Lean proof is at
https://github.com/alirezmota-zo/zohre-identity/tree/e075d8fdaba09e4b8345a1b2930569652350c0e9

This is a separate computer-assisted deduction. It has no Lean proof here.
Exact integers certify the signs on the entire positive axis. Arb interval
comparisons certify the finitely many scalar inequalities. Each check raises
an exception on failure or an inconclusive comparison, including under -O.
"""
from functools import cache
from math import factorial, gcd
from pathlib import Path
from flint import arb, ctx, fmpq, fmpq_mat, fmpz_mat, fmpz_poly

KNOTS = tuple(4*s*s for s in (24, 32, 46, 67, 100, 150, 225, 330))
WEIGHTS = Path(__file__).resolve().with_name('weights')
X = fmpz_poly([0, 1])


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def family():
    """All terms with c <= 299, in increasing order of c."""
    cases = []
    r = 1
    while 2*r*(r+1) <= 299:
        n = 2*r*r
        cases.append((n-2*r, n+1, n+2*r, n, 2))
        r += 1
    j = 1
    while 3*(j+1)**2-1 <= 299:
        a, b, c = 3*j*j-1, 3*j*(j+1)+2, 3*(j+1)**2-1
        cases.append((a, b, c, a if a % 2 else c, 1))
        j += 1
    require(len(cases) == 20, "family count")
    return sorted(cases, key=lambda row: row[2])


@cache
def E(k):
    """Exact rational zeta(2k)/pi^(2k)."""
    return abs(fmpq.bernoulli(2*k)) * fmpq(2**(2*k-1), factorial(2*k))


@cache
def rational_X(s):
    if s == 0:
        return fmpq(1)
    k = s//2
    if s % 2:
        return fmpq(2*k*factorial(2*k+1), 4**k * factorial(k))
    return 2*(2*k-1)*factorial(k)*E(k)


@cache
def log_X(s):
    if s == 0:
        return arb(0)
    r = arb(s)/2
    return arb(s*(s-1)).log() + r.lgamma() - r*arb.pi().log() + arb(s).zeta().log()


def log_product(row):
    """Compute log W by rational cancellation and check the xi evaluation."""
    a,b,c,n,e = row
    prime_coeff = E((n+1)//2) if n % 2 else 1/E(n//2)
    R = prime_coeff**e * rational_X(a)*rational_X(c)/rational_X(b)**2
    if n == 2:
        require(R == fmpq(8, 15), "base identity")
    via_prime = arb(R).log() - e*(arb(n+1).zeta().log()-arb(n).zeta().log())
    via_xi = log_X(a) + log_X(c) - 2*log_X(b)
    require(via_prime.overlaps(via_xi) and via_prime < 0, "special values")
    return via_prime


def weights(triples, knots):
    m = len(triples)
    rows = [[a**j + c**j - 2*b**j for a,b,c in triples]
            for j in range(2, m-2*len(knots)+1)]
    for u in knots:
        for j in (1, 2):
            row = [fmpq(1,(u+a)**j) + fmpq(1,(u+c)**j) - fmpq(2,(u+b)**j)
                   for a,b,c in triples]
            # Clear this row's denominators exactly.
            rows.append(fmpq_mat([row]).numer_denom()[0].entries())
    M = fmpz_mat(rows)
    basis, dimension = M.nullspace()
    require(dimension == 1 and len(rows) == m-1, "system rank")
    w = [int(basis[i,0]) for i in range(m)]
    w = [wi//gcd(*w) for wi in w]
    require(all(wi != 0 for wi in w), "unused row")
    require(all(sum(a*b for a,b in zip(row,w)) == 0 for row in rows), "weights")
    return w


def system(triples, knots):
    """Return primitive signed weights and the reduced derivative data."""
    require(len(knots) == len(set(knots)) == 8 and min(knots) > 0, "knots")
    m = len(triples)
    w = weights(triples, knots)
    N, D = fmpz_poly([0]), fmpz_poly([1])
    for (a,b,c),wi in zip(triples,w):
        require(0 < a < b < c and a+c == 2*b, "square progression")
        p = (X+a)*(X+b)*(X+c)
        N, D = N*p + wi*(b-a)**2*D, D*p
    for t in knots:
        N, rem = divmod(N, (X-t)**2)
        require(rem == 0, "missing double root")
    if N[0] < 0:
        N, w = -N, [-wi for wi in w]
    require(N.degree() == 2*m-2 and min(N.coeffs()) > 0, "monotonicity")
    require(gcd(*w) == 1 and len(w) == m, "primitive vector")
    return w, N, D


def vector_bytes(w):
    return "".join(str(wi)+"\n" for wi in w).encode("ascii")


def score(triples, logs, knots, name):
    """Independently recompute the vector before checking the distributed file."""
    m = len(triples)
    require(len(logs)==m, "row count")
    w, N, D = system(triples, knots)
    require((WEIGHTS / (name+".txt")).read_bytes() == vector_bytes(w),
            "weight mismatch " + name)
    total = -sum(wi*logw for wi,logw in zip(w, logs))
    require(total > 0, "normalization")

    def normalized(t):
        x = 4*t*t
        return -sum(wi*(1-((b-a)/(x+b))**2).log()
                    for wi,(a,b,c) in zip(w,triples))/total

    print(f"{name}  {m} products, numerator degree {N.degree()}, all coefficients positive")
    return N, D, normalized


def main(bits=384):
    ctx.prec = bits
    log_X.cache_clear()
    cases = family()
    triples = [tuple((2*s-1)**2 for s in row[:3]) for row in cases]
    logs = [log_product(row) for row in cases]
    first_bound = (6/(1-logs[0].exp()).sqrt()-arb(25)/4).sqrt()
    require(first_bound > arb("12.71788815"), "one-product bound")
    print("One-product threshold", first_bound.str(18))

    A, B, h = score(triples, logs, KNOTS, "h1")
    C, D, k = score(triples[:-1], logs[:-1], KNOTS, "k1")
    U, V = A*D, C*B
    F = U*V.derivative() - V*U.derivative()
    require(F.degree() == 190 and min(F.coeffs()) > 0, "convexity")
    print("Derivative ratio sign polynomial degree 190, all coefficients positive")

    lo, hi, v = (arb(fmpq(p,q)) for p,q in [(14134,1000),(14135,1000),(2070445,100000)])
    margins = [h(lo)-1, k(hi)-arb(1)/2, 1-k(hi), k(hi)+k(v)-1, 1-h(hi)-h(v)]
    names = ["h1(L)-1","k1(U)-1/2","1-k1(U)","k1(U)+k1(V)-1","1-h1(U)-h1(V)"]
    floors = [fmpq(13324,10**8),fmpq(49921,10**5),fmpq(78164,10**8),
              fmpq(72537,10**12), fmpq(54848,10**12)]
    for name, margin, floor in zip(names, margins, floors, strict=True):
        print(name, margin.str(16), ">", floor)
        require(margin > arb(floor), name)
    print("PASS   14.134 < gamma_1 < 14.135 under RH")


if __name__ == "__main__":
    for precision in (384, 768, 1408):
        print("Working precision in bits", precision)
        main(precision)
