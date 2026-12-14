"""Exact finite checks of the singular-table and binary dot-product theorems.

Use Python 3.8+ with assertions enabled. All entries, differences, rank
calculations and residue tests use integers. The test of sharpness checks
triangularity before perturbation and invertibility modulo two after
three deterministic families of divisible shifts.
"""
from functools import lru_cache
from itertools import product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Enable Python assertions to run the checks.")


def weight(v):
    return bin(v).count("1")


def parity(v):
    return weight(v) % 2


def row_basis(rows):
    """Return an independent list of binary rows and each row's coordinates."""
    basis = []
    coord = {0: 0}
    for value in rows:
        if value not in coord:
            append_bit = 1 << len(basis)
            coord.update({v ^ value: c | append_bit for v, c in coord.items()})
            basis.append(value)
    return basis, [coord[r] for r in rows]


def factor(rows):
    basis, u = row_basis(rows)
    v = [sum(((w >> k) & 1) << j for j, w in enumerate(basis))
         for k in range(len(rows))]
    assert all(parity(a & b) == ((rows[i] >> j) & 1)
               for i, a in enumerate(u) for j, b in enumerate(v))
    return len(basis), u, v


def subsets(v):
    s = v
    while True:
        yield s
        if s == 0:
            break
        s = (s - 1) & v


@lru_cache(None)
def virtual(rho, d, q):
    """Index columns and shared product coefficients, once per parameter triple."""
    R = range(1 << rho)
    support = tuple(sorted((u for u in R if 0 < weight(u) < d+q),
                           key=lambda u: (weight(u), u)))
    assert len(support) == sum(comb(rho, j) for j in range(1, min(rho, d+q-1)+1))
    W = []
    for y in R:
        # z_y = sum_J c_J over J subset of y. Substitute the signed
        # subset expansion of c_J and collect surviving pure powers.
        w = {t: 0 for t in support}
        for j in subsets(y):
            if 0 < weight(j) < d+q:
                for t in subsets(j):
                    if t:
                        w[t] += (-1)**(weight(j)-weight(t))
        W.append(tuple((t, a) for t, a in w.items() if a))
    return support, W


def check_table(rows, d, q):
    rho, u, v = factor(rows)
    support, W = virtual(rho, d, q)
    distinct = len(set(v) - {0})
    assert distinct == len({tuple((r >> i) & 1 for r in rows)
                            for i in range(len(rows))} - {(0,)*len(rows)})
    assert rho <= min(distinct, len(support))
    count = 0
    for x in product(range(len(rows)), repeat=d):
        P = [prod(parity(u[i] & t) for i in x) for t in range(1 << rho)]
        for y, label in enumerate(v):
            truth = prod((rows[i] >> y) & 1 for i in x)
            value = sum(a * P[t] for t, a in W[label])
            assert (truth - value) % (1 << q) == 0 and truth == P[label]
            count += 1
    return count


def splitting(j, d):
    """Ordered tuple realising the leading monomial indexed by j."""
    bits = [1 << k for k in range(j.bit_length()) if (j >> k) & 1]
    if len(bits) < d:
        return bits + [bits[0]]*(d-len(bits))
    return bits[:d-1] + [sum(bits[d-1:])]


def check_minor(rho, d, q):
    support, _ = virtual(rho, d, q)
    n = len(support)
    assert n > 0
    for mode in range(4):
        mod2 = []
        for idx, j in enumerate(support):
            row = splitting(j, d)
            def lifted(y):
                target = prod(parity(v & y) for v in row)
                perturb = (mode * (idx+1) * (y+3) + mode**2 * y**2) % 19
                return target + (1 << q)*perturb
            mask = 0
            for col, k in enumerate(support):
                # Empty subset omitted. Its target column is identically zero.
                diff = sum((-1)**(weight(k)-weight(y))*lifted(y)
                           for y in subsets(k) if y)
                value, rem = divmod(diff, 1 << max(0, weight(k)-d))
                assert rem == 0
                if mode == 0:
                    assert not (k & ~j) or value == 0
                    if col == idx:
                        assert value == (-1)**max(0, weight(k)-d)
                if col >= idx:
                    assert value % 2 == int(col == idx)
                mask |= (value % 2) << col
            mod2.append(mask)
        assert len(row_basis(mod2)[0]) == n
    return n


def main():
    matrices = runs = entries = 0
    for n in range(1, 4):
        for rows in product(range(1 << n), repeat=n):
            matrices += 1
            for d, q in product(range(1, 4), repeat=2):
                entries += check_table(rows, d, q)
                runs += 1
    print("All binary square matrices through size 3.",
          "Matrices", matrices, "instances", runs, "entries", entries)
    full = examples = minors = 0
    for rho in range(1, 5):
        n = 1 << rho
        rows = [sum(parity(a & y) << y for y in range(n)) for a in range(n)]
        for d in range(1, 5 if rho < 4 else 4):
            for q in range(1, 5):
                full += check_table(rows, d, q)
                size = check_minor(rho, d, q)
                examples += 1
                minors += 4
                if rho == 4 and d == 2:
                    print("rho=4 d=2 q=%s sharp product count=%s" % (q, size))
    print("Full binary dot-product tables, ranks 1 through 4.",
          "Instances", examples, "entries", full, "normalised minors", minors)
    print("Total instances", runs+examples, "total entries", full+entries)


if __name__ == "__main__":
    main()
