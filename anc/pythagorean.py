"""Check Appendix A of the identity paper with the Python standard library.

Every progression q_a, q_b, q_c of shifts q_s = (2s-1)^2 with c <= 2000 is
mapped to its right triangle (u, v, B). The script checks Lemma A.1, checks
that the weight a + c - 2b equals minus the defect k = B - v (Lemma A.2) and
tests formal cancellation of P_n^e W_{a,b,c} by exponent bookkeeping.
"""
from collections import Counter

CMAX = 2000
INDICES = [0] + list(range(2, CMAX + 1))
Q = {s: (2 * s - 1) ** 2 for s in INDICES}
INDEX_OF = {value: s for s, value in Q.items()}


def odd_zeta(s):
    """Index of the odd zeta value in X(s), or None."""
    return s if s >= 3 and s % 2 else None


def pi_exponent(s):
    if s == 0:
        return 0
    return s // 2 if s % 2 == 0 else -(s - 1) // 2


def cancels(a, b, c, n, e):
    """Formal cancellation of P_n^e W_{a,b,c}: all exponents vanish."""
    zeta = Counter()
    for s, mult in ((a, 1), (c, 1), (b, -2)):
        if odd_zeta(s):
            zeta[s] += mult
    if n % 2 == 0:
        zeta[n + 1] += e
        pi = -n * e
    else:
        zeta[n] -= e
        pi = (n + 1) * e
    pi += pi_exponent(a) + pi_exponent(c) - 2 * pi_exponent(b)
    return pi == 0 and not any(zeta.values())


progressions = 0
defects = Counter()
cancelled = Counter()
for i, a in enumerate(INDICES):
    for c in INDICES[i + 1:]:
        total = Q[a] + Q[c]
        if total % 2:
            continue
        b = INDEX_OF.get(total // 2)
        if b is None or not a < b < c:
            continue
        progressions += 1
        A, B, C = 2 * a - 1, 2 * b - 1, 2 * c - 1
        u, v = (C - A) // 2, (C + A) // 2
        assert u > 0 and v > 0 and u * u + v * v == B * B      # Lemma A.1
        assert Q[c] - Q[b] == 2 * u * v                         # D = 4 * area
        k = B - v
        assert a + c - 2 * b == -k                              # Lemma A.2
        defects[k] += 1
        # P_n contributes zeta(n) or zeta(n + 1), which must meet an index of W.
        candidates = [(n, e) for n in {a - 1, a, b - 1, b, c - 1, c} for e in range(1, 5)]
        if any(n >= 2 and cancels(a, b, c, n, e) for n, e in candidates):
            cancelled[k] += 1

print("progressions through c = %d: %d" % (CMAX, progressions))
print("Lemmas A.1 and A.2 hold for every progression")
print("cancellations: %d, by defect: %s" % (sum(cancelled.values()), dict(sorted(cancelled.items()))))
print("progressions with defect 1, 2, 3: %d, %d, %d" % (defects[1], defects[2], defects[3]))
