"""Three-point determinant check using rational Fourier coefficients."""
from itertools import permutations, product
from fractions import Fraction as Q
from math import factorial, prod
from functools import lru_cache

# A labelled CUE ensemble with three points on a circle.
# Haar measure on each coordinate. Polynomials are Laurent dictionaries.
# The carrier 6 is larger than CUE bandwidth 2 plus both mask bandwidths.
n = 3
def multiply(*polys):
    a={0:Q(1)}
    for p in polys:
        b={}
        for j,x in a.items():
            for k,y in p.items():
                b[j+k]=b.get(j+k,0)+x*y
        a=b
    return a

def cosplus(a,b,k=1):
    return {0:Q(a),k:Q(b)/2,-k:Q(b)/2}

def parity(perm):
    return (-1)**sum(x>y for j,x in enumerate(perm) for y in perm[j+1:])

masks = [cosplus(Q(1,2),0), cosplus(Q(1,4),Q(1,4)),cosplus(Q(1,4),Q(-1,4))]
# Enumerate a padded group with three fair signs, tilted by 1+sgn(sum).
law = [v for v in product((-1,1),repeat=3) if sum(v)>0]
assert len(law)==4
def signs(labels):
    for a,b in product(law,repeat=2):
        its=[iter((0,)*3),iter(a),iter(b)]
        yield tuple(next(its[k]) for k in labels)

@lru_cache(None)
def moment(label, sign, secondary, test, freq):
    poly=multiply(masks[label], cosplus(1,sign,6),
                  cosplus(Q(1,2),Q(secondary,2)) if secondary else {0:1},
                  cosplus(0,1,6) if test else {0:1})
    return poly.get(freq,Q(0))

perms=[(a,parity(a)) for a in permutations(range(3))]
det=[(tuple(u-v for u,v in zip(a,b)),Q(sa*sb, factorial(n))) for a,sa in perms for b,sb in perms]
def integral(labels, sign, sec=(0,0,0), test=(0,0,0)):
    rows=[{d:moment(*data,d) for d in range(-2,3)} for data in zip(labels,sign,sec,test)]
    return sum(w*rows[0][f[0]]*rows[1][f[1]]*rows[2][f[2]] for f,w in det)

total=0
for labels in product(range(3),repeat=3):
    z=(0,)*3
    mass=integral(labels,z)
    total+=mass
    ss=list(signs(labels))
    for sec in [z]+list(product((-1,1),repeat=3)):
        target=integral(labels,z,sec)
        # Verify invariance even before averaging over labels and signs.
        for v in set(ss):
            assert integral(labels,v,sec)==target
    # Integrated first and second tests against cos(6x).
    first=sum(integral(labels,v,test=(1,0,0)) for v in ss)/len(ss)
    pair=sum(integral(labels,v,test=(1,1,0)) for v in ss)/len(ss)
    assert first==mass*(labels[0]!=0)/4
    assert pair==mass*int(set(labels[:2])=={1,2})/16
assert total==1
print("Exact CUE calculation checked all 27 label vectors and eight secondary-mark patterns.")
print("Total mass 1. First, same-group pair and distinct-group pair moments verified.")

# Independent check of the normalized third difference and weight constant.
for d in range(1,11):
    assert (Q(4,4+d*d))*(1+Q(d*d,4))==1
assert Q(1,4)*Q(2,100)*Q(1,2)*Q(1,2)*4==Q(1,200)
print("Multiplier and rational factor of the profile constant checked.")
