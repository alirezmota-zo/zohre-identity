"""Enclose finite products with Arb, without using their proposed limits.

Run from the repo root with python3 anc/intervals.py.
Dependency: python-flint. The separate script verify.py uses only Python.
"""
from math import isqrt
from flint import acb, arb, ctx

ROWS = (
    (1000, 50, 168, 10, "0.533486634792"),
    (100000, 250, 9592, 108, "0.533334449201"),
    (10000000, 1500, 664579, 1069, "0.533333341338"),
)


def primes(n):
    """Sieve all integers in [2,n]."""
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\x00\x00"
    for k in range(2, isqrt(n) + 1):
        if sieve[k]:
            sieve[k*k::k] = bytes(1 + (n - k*k) // k)
    return (p for p in range(2, n + 1) if sieve[p])


def require(condition, why):
    if not condition:
        raise ArithmeticError(why)


def main():
    ctx.prec = 128
    count = int(arb(ROWS[-1][1]).zeta_nzeros().unique_fmpz())
    roots = acb.zeta_zeros(1, count + 1)
    require(len(roots) == count + 1, "unexpected number of zeros")
    previous = arb(0)
    for root in roots:
        require(root.real == arb("1/2"), "real part is not certified as 1/2")
        require(root.imag > previous, "zero intervals are not disjoint and ordered")
        previous = root.imag
    target = arb(8) / 15
    last = arb(1)
    for n, t, pcount, zcount, rounded in ROWS:
        nz = int(arb(t).zeta_nzeros().unique_fmpz())
        require(nz == zcount and roots[nz-1].imag < t < roots[nz].imag, "zero count")
        prime_product, height_product = arb(1), arb(1)
        num_primes = 0
        for p in primes(n):
            prime_product *= arb(p * (p + 1)) / (p*p + p + 1)
            num_primes += 1
        require(num_primes == pcount, "prime count")
        for root in roots[:nz]:
            x = 4 * root.imag**2
            height_product *= (x + 1) * (x + 49) / (x + 25)**2
        value = prime_product**2 * height_product
        require(value.rel_accuracy_bits() > 95, "insufficient precision")
        require(abs(value - arb(rounded)) < arb("5e-13"), "table mismatch")
        require(target < value < last, "unexpected finite product order")
        tail = arb(2) / n + arb(18) * (arb.pi() / 3).log() / t**2
        require(value - target < tail, "target inconsistent with the tail bound")
        print(f"N={n}, T={t}, primes={num_primes}, zeros={nz}")
        print("H =", value.str(24))
        print("H - 8/15 =", (value - target).str(15))
        print("Tail bound =", tail.str(12))
        last = value
    print("PASS: three finite-product enclosures, counts and truncation checks.")


if __name__ == "__main__":
    main()
