#!/usr/bin/env python3
"""Enclose both thermal observables and the lattice value with integers alone.
Only the Python standard library is used. Proof of remainders in S15.
"""
from fractions import Fraction as F
from math import lcm, factorial
from dataclasses import dataclass

def need(ok, msg):
    if not ok:
        raise ArithmeticError(msg)

D = 10**190
def ceil(n,d):
    return -((-n)//d)

@dataclass(frozen=True)
class I:
    lo: int
    hi: int

    def __post_init__(self):
        need(type(self.lo) is int and type(self.hi) is int and self.lo<=self.hi, 'interval')

    def __add__(self,y):
        y=box(y)
        return I(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__

    def __neg__(self):
        return I(-self.hi,-self.lo)

    def __sub__(self,y):
        return self+(-box(y))

    def __rsub__(self,y):
        return box(y)+(-self)

    def __mul__(self,y):
        y=box(y)
        p=[a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(min(p)//D,ceil(max(p),D))
    __rmul__=__mul__

    def __truediv__(self,y):
        y=box(y)
        need(y.lo>0,'denominator')
        p=[(a*D,b) for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(min(a//b for a,b in p),max(ceil(a,b) for a,b in p))

    def __pow__(self,n):
        need(type(n) is int and n>=0,'nonnegative power')
        x=box(1)
        for _ in range(n):
            x=x*self
        return x

    def overlaps(self,y):
        y=box(y)
        return max(self.lo,y.lo)<=min(self.hi,y.hi)

def box(a,b=None):
    if isinstance(a,I) and b is None:
        return a
    if b is None:
        b=a
    need(isinstance(a,(int,F)) and isinstance(b,(int,F)) and a<=b,'rational data')
    return I((a.numerator*D)//a.denominator,ceil(b.numerator*D,b.denominator))

def alternating(stride,p,N=600):
    # Sum (-1)^k/(1+stride*k)^p with a positive Euler transform.
    d=[1+stride*k for k in range(N)]
    L=lcm(*d)**p
    a=[L//i**p for i in d]
    A=0
    for _ in range(N):
        need(a[0]>0,'transformed term')
        A=2*A+a[0]
        a=[v-w for v,w in zip(a,a[1:])]
    l=F(A,L*2**N)
    return box(l,l+F(1,2**N))

def atan_reciprocal(k,N=140):
    need(k>1 and N%2==0,'arctan input')
    s=sum(F((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(N))
    return box(s,s+F(1,(2*N+1)*k**(2*N+1)))

def report(name,x,n=150):
    unit=D//10**n
    a,b=x.lo//unit,ceil(x.hi,unit)
    need((x.hi-x.lo)*10**160 < D and 0<b-a<=2,name+' width')
    print(name,'in',a,b,'units 10^-'+str(n))

def main():
    pi=16*atan_reciprocal(5)-4*atan_reciprocal(239)
    need(3*D<pi.lo and pi.hi<4*D,'pi range')
    q=box(1)
    for j in range(200,0,-1):
        q=1-pi*q/j
    q+=box(-F(4**201,factorial(201)),0)
    need(0<q.lo and 2*q.hi<D,'exponential range')
    G=alternating(2,2)
    zeta3=alternating(1,3)*4/3
    theta=1+2*sum(q**(j*j) for j in range(1,13))+I(0,(4*q**169).hi)
    lattice=G*theta**8
    s=3*zeta3
    v=6*zeta3
    for n in range(1,72):
        z=2*n*pi
        for k in range(1,71//n+1):
            w=2*q**(2*n*k)
            s+=w*(z**2/k+3*z/k**2+box(3)/k**3)
            v+=w*(z**3+3*z**2/k+6*z/k**2+box(6)/k**3)
    tail=I(0,(2400*72**4*q**144).hi)
    s=(s+tail)/(2*pi)
    v=(v+tail)/(2*pi)
    thermal=30*s*(2*v-3*s)/pi**2
    bulk=2*pi**2/45
    sub=30*(s-bulk)*(2*v-3*s-3*bulk)/pi**2
    need(s.overlaps(2*G/3) and v.overlaps(G+pi**2*theta**8/40),'fields')
    need(thermal.overlaps(lattice) and sub.hi<0,'normalisation')
    for name,x in [('s',s),('v',v),('v/s',v/s),('F_thermal',thermal),
                   ('F_lattice',lattice),('bulk_subtracted',sub)]:
        report(name,x)
    print('All integer enclosure checks passed.')
if __name__=='__main__':
    main()
