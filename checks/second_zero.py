"""Second positive zeta ordinate from the same 20 products as zohre_zero_bound.

The argument assumes RH. See papers/Two-Zeros.pdf, Section 4. Run with python-flint 0.9.0.
All sign and interval tests fail closed. The inputs contain no zero table.
"""
from flint import arb, ctx, fmpq
import zohre_zero_bound as first
from zohre_zero_bound import require, family, log_product, score

# These knots are in the polynomial variable X = 4t^2, not in t.
LOWER = (799, 3600, 7744, 16384, 36864, 102400, 230400, 478864)
UPPER = (799, 4096, 9216, 20736, 47524, 132496, 289444, 784996)


def main(bits):
    print("Working precision in bits", bits)
    first.main(bits)
    require(ctx.prec == bits, "precision")
    cases = family()
    triples = [tuple((2*s-1)**2 for s in row[:3]) for row in cases]
    logs = [log_product(row) for row in cases]
    alpha, beta, L, U, V = (arb(fmpq(p,q)) for p,q in [
        (14134,1000), (14135,1000), (2088,100), (2115,100), (2422413,100000)])
    require(0 < alpha < beta < L < U < V, "ordered test points")
    for seq in (LOWER, UPPER):
        require(len(set(seq)) == len(seq) and min(seq)>0, "knots")

    _, _, g = score(triples, logs, LOWER, "g2")
    A, B, h = score(triples, logs, UPPER, "h2")
    C, D, k = score(triples[:-1], logs[:-1], UPPER, "k2")
    P, R = A*D, C*B
    F = P*R.derivative() - R*P.derivative()
    require(F.degree() == 190 and min(F.coeffs()) > 0, "convexity")
    print("F(X) has degree 190 and all 191 coefficients positive on the unshifted basis")
    # Remove exactly one occurrence of the first ordinate from each sum.
    Gplus = 1-g(beta)
    Hminus = 1-h(alpha)
    Kminus, Kplus = 1-k(alpha), 1-k(beta)
    margins = [
        ("g(L)-Gplus", g(L)-Gplus),
        ("Kminus-k(U)", Kminus-k(U)),
        ("2k(U)-Kplus", 2*k(U)-Kplus),
        ("k(U)+k(V)-Kplus", k(U)+k(V)-Kplus),
        ("Hminus-h(U)-h(V)", Hminus-h(U)-h(V)),
    ]
    # The strict lower bounds printed in the companion PDF.
    floors = [fmpq(409,10**7), fmpq(216,10**4), fmpq(997,10**4),
              fmpq(143,10**9), fmpq(210,10**9)]
    for (name, margin), floor in zip(margins, floors, strict=True):
        print(name, margin.str(16), ">", floor)
        require(margin > arb(floor), name)
    require(beta < L, "disjoint intervals")
    print("PASS   20.88 < gamma_2 < 21.15 under RH")
    print("PASS   strictly separated ranks imply simplicity of the first zero under RH")


if __name__ == "__main__":
    for precision in (384, 768, 1408):
        main(precision)
