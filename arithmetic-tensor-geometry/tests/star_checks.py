"""Exact finite illustrations for Writing independent bits at every tensor site.

Only Python standard library, Python 3.9+. Run with assertions on.
The small hash examples illustrate the interpolation rule. They are not tests
of the large-dimensional existence argument in Sections 4 and 5.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
rng = Random(873421)


def boxes(N, k):
    """Enumerate all boxes, with at most 16 ground positions."""
    rows = list(product(range(N), repeat=k))
    labels = {sum((1 << j) for j, x in enumerate(rows)
                  if all(mask & (1 << i) for i, mask in zip(x, c)))
              for c in product(range(1 << N), repeat=k)}
    target = k * (N - 1)
    star = sum(1 << j for j, x in enumerate(rows) if sum(i != 0 for i in x) == 1)
    assert len({lab & star for lab in labels}) == 1 << target
    for indices in combinations(range(len(rows)), target + 1):
        mask = sum(1 << i for i in indices)
        assert len({lab & mask for lab in labels}) < 1 << (target + 1)
    print(f"Boxes N={N} k={k} exact VC={target} distinct boxes={len(labels)}")


def readable(scaled, b, h, q, target):
    """The output multiplied by 2^b is supplied as an integer."""
    assert type(scaled) is int
    period = 1 << (q + b)
    r = (scaled - (target << b)) % period
    assert min(r, period - r) << h <= 1 << b


def star_case(N, k, t, L, M, q):
    s, half = k-t, N//2
    assert L & (L-1) == 0 and N**t % L == 0 and 1 <= s <= k
    groups = N**t // L
    h = q + k * (N.bit_length()-1)
    w, H = h + (1 if M == 1 else 2), 2*L-1
    b = w*H
    suffixes = list(product(range(N), repeat=s))
    centers = [x for x in suffixes if sum(x) % half == 0]
    pairs = list(product(range(groups), centers))
    if M == 1:
        chosen = pairs[:1]
    else:
        chosen = rng.sample(pairs, min(M, len(pairs)))
    owner = {}
    for p, (g, center) in enumerate(chosen):
        for i, a in enumerate(center):
            if a >= half:
                continue
            for z in range(half, N):
                x = center[:i] + (z,) + center[i+1:]
                owner.setdefault((g, x), (p, i, z))
    variables = [(g, x, j) for g, x in owner for j in range(L)]
    if M == 1:
        assert len(variables) == s*half*L
    length = len(variables)
    assignments = product(range(2), repeat=length) if length <= 8 else (
        [0]*length, [1]*length, *[[rng.randrange(2) for _ in variables] for _ in range(6)])
    checked = 0
    for bits in assignments:
        target = dict(zip(variables, bits))
        local = defaultdict(int)
        for (g,x,j), v in target.items():
            local[owner[g,x]] += v << (w*(H-j))
        for g, j, x in product(range(groups),range(L),suffixes):
            Z = sum(prod(1 if a == y else local[p,i,y]
                         for i,(a,y) in enumerate(zip(c,x)))
                    for p,(g0,c) in enumerate(chosen) if g0 == g) << (j*w)
            readable(Z,b,h,q,target.get((g,x,j),0))
            checked += 1
    print(f"Star N={N} k={k} t={t} L={L} M={M} q={q} "
          f"positions={length} entry checks={checked}")
    return checked


def independent_solution(points, N, bits):
    """Row reduction over Q. Returns None if the fibre lacks full row rank."""
    s = len(points[0])
    width = s*N
    rows = [[Fraction(z == a) for a in x for z in range(N)] + [Fraction(bit)]
            for x,bit in zip(points,bits)]
    pivots = []
    for col in range(width):
        rank = len(pivots)
        pivot = next((i for i in range(rank,len(rows)) if rows[i][col]),None)
        if pivot is None:
            continue
        rows[pivot],rows[rank] = rows[rank],rows[pivot]
        rows[rank] = [x/rows[rank][col] for x in rows[rank]]
        for i, row in enumerate(rows):
            if i != rank and row[col]:
                rows[i] = [x-row[col]*y for x,y in zip(row,rows[rank])]
        pivots.append(col)
    if len(pivots) != len(points):
        return None
    c = [Fraction(0)]*width
    for i,j in enumerate(pivots):
        c[j] = rows[i][-1]
    # Add a kernel element to exercise non-dyadic rational rounding.
    for a in range(N):
        c[a] += Fraction(1,3)
        c[a+N] -= Fraction(1,3)
    assert all(sum(c[i*N+a] for i,a in enumerate(x)) == bit
               for x,bit in zip(points,bits))
    return c


def interp(N,k,q,weights):
    """Actual product of all local terms from Section 3, including cross terms."""
    assert len(weights)==k
    h=q+k*(N.bit_length()-1)
    f=h+(k-1).bit_length()+2
    w=2*f+q+1
    fibres = defaultdict(list)
    for x in product(range(N),repeat=k):
        j=sum(a*o for a,o in zip(x,weights))
        fibres[j].append(x)
    R=max(fibres)+1
    H=2*R-1
    b=w*H
    checked=0
    for run in range(6):
        local = [1]*(k*N)
        target={}
        for j,points in fibres.items():
            bits = [run if run<2 else rng.randrange(2) for _ in points]
            c=independent_solution(points,N,bits)
            if c is None:
                continue
            target.update(zip(points,bits))
            for i,v in enumerate(c):
                num = int((v % (1<<q))*(1<<f))
                local[i] += num << (w*(H-j)-f)
        for j,points in fibres.items():
            for x in points:
                Z = prod(local[i*N+a] for i,a in enumerate(x)) << (w*j)
                readable(Z,b,h,q,target.get(x,0))
                checked += 1
    print(f"Interpolation N={N} k={k} q={q} independent positions={len(target)} "
          f"total={N**k} entry checks={checked}")
    return checked


def checksum(Q,s):
    weights=[Q**i for i in range(s-1)]
    weights.append(sum(weights))
    seen=set()
    for digits in product(range(Q),repeat=s):
        v=sum(x*y for x,y in zip(digits,weights))
        assert v < 2*Q**(s-1)
        for i,x in enumerate(digits):
            tag=(v,i,x)
            assert tag not in seen
            seen.add(tag)
    return len(seen)


if __name__ == "__main__":
    for pair in [(2,2),(2,3),(2,4),(4,2)]:
        boxes(*pair)
    total = sum(star_case(*case) for case in [
        (2,3,1,2,1,1),(2,4,2,4,1,3),(2,4,1,2,3,1),
        (4,3,1,2,5,2),(4,4,1,4,17,3),(4,5,2,8,14,2),
        (8,3,1,4,6,1),(2,5,0,1,32,3)])
    total += sum(interp(*case) for case in [
        (2,4,2,[1,1,1,1]), (2,6,3,[2,4,8,1,3,5]),
        (2,8,2,[4,8,16,32,64,5,14,11]), (4,3,1,[1,3,1])])
    print(f"Total exact modular entry checks={total}")
    print("Unique digit-address pairs checked=",
          sum(checksum(Q,s) for Q in [2,4,8] for s in range(2,6)))
