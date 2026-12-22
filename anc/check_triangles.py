"""Reproduce the counts and sample rational values. Python 3.9+, no dependencies."""
from math import gcd, isqrt, factorial as fac
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache

def triangles(H):
    for m in range(2, isqrt(H)+1):
        for n in range(1,m):
            B=m*m+n*n
            if B>H: break
            if (m-n)%2==0 or gcd(m,n)!=1: continue
            x,y=sorted((2*m*n,m*m-n*n))
            for g in range(1,H//B+1,2):
                u,v=g*x,g*y
                if v-u==1: u,v=v,u
                yield u,v,g*B

def indices(u,v,B):
    return (v-u+1)//2,(B+1)//2,(v+u+1)//2

def direct(H):
    # Enumerate indices independently, including the signed square at zero.
    for b in range(2,(H+1)//2+1):
        for a in range(b):
            if a==1: continue
            z=2*(2*b-1)**2-(2*a-1)**2
            C=isqrt(z)
            if C*C==z: yield a,b,(C+1)//2

def base(a,b,c):
    e=Counter()
    if b%2: e[b-1]=2
    for s in (a,c):
        if s%2: e[s]+=1
    return e

def residual(a,b,c,e):
    # Direct exponents of pi and odd zeta values, without using the weight.
    z=Counter()
    for s,t in ((a,1),(b,-2),(c,1)):
        z[0]+=t*(-(s//2) if s%2 else s//2)
        if s%2: z[s]+=t
    for n,t in e.items():
        for s,j in ((n+1,t),(n,-t)):
            if s%2: z[s]+=j
            else: z[0]+=s*j
    assert all(v==0 for s,v in z.items() if s)
    return z[0]

def row(u,v,B):
    for g,t,k in [(1,1,2),(3,1,6),(1,2,8)]:
        m=u//(2*g*t)
        if (u,v,B)==(2*g*m*t,g*(m*m-t*t),g*(m*m+t*t)): return k
    for g in (3,5):
        w=u//g
        if (2*u,2*v,2*B)==(2*g*w,g*(w*w-1),g*(w*w+1)): return g
    return None

@lru_cache(None)
def bern(n):
    from math import comb
    if not n: return F(1)
    return -sum(comb(n+1,i)*bern(i) for i in range(n))/(n+1)

def Z(s):
    return F(1) if s%2 else 2**(s-1)*abs(bern(s))/fac(s)

def X(s):
    if s==0: return F(1)
    j=s//2
    G=F(fac(2*j),4**j*fac(j)) if s%2 else fac(j-1)
    return s*(s-1)*G*Z(s)

def value(a,b,c,e):
    assert residual(a,b,c,e)==0
    x=X(a)*X(c)/X(b)**2
    for n,t in e.items(): x*=(Z(n+1)/Z(n))**t
    return x

def check(H):
    counts=Counter()
    for u,v,B in triangles(H):
        a,b,c=indices(u,v,B)
        assert a!=1 and 0<=a<b<c and (2*a-1)**2+(2*c-1)**2==2*B*B
        e=base(a,b,c)
        p=residual(a,b,c,e)
        good=p<=0 and p%2==0
        assert good==(B-v!=1),(u,v,B,a,b,c,p,e)
        assert p*2==sum((1 if n%2==0 else 3)*t for n,t in e.items())-(B-v)
        assert row(u,v,B)==(B-v if p==0 else None)
        if good:
            e[2]+=-p//2
            e[3]+=-p//2
            assert residual(a,b,c,e)==0
        counts['total']+=1
        counts['pass']+=good
        if p==0: counts[B-v]+=1
    print(H,*(counts[i] for i in ['total','pass',2,3,5,6,8]))

if __name__=='__main__':
    small=[indices(*tr) for tr in triangles(2001)]
    assert sorted(small)==sorted(direct(2001))
    print("B_max total pass k2 k3 k5 k6 k8")
    for H in (100,1000,10000,100000): check(H)
    for tr in [(4,3,5),(9,12,15),(24,45,51),(28,45,53),(15,20,25),(60,91,109)]:
        abc=indices(*tr)
        e=base(*abc)
        p=residual(*abc,e)
        assert p<=0 and p%2==0
        if p: e.update({2:-p//2,3:-p//2})
        print(tr,abc,dict(e),value(*abc,e))
