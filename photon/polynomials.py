"""Exact polynomial identities, coefficient signs, and cutoff checks with integer arithmetic.
Each key (i,j) stores the coefficient of p^i d^j. No numeric samples or CAS.
"""
from fractions import Fraction
from math import factorial

def need(b):
    if not b:
        raise ArithmeticError('invalid certificate')

class Poly(dict):
    def __init__(self,x):
        super().__init__({(0,0):x} if type(x)==int else x)
    def __add__(self,x):
        out=Poly(self)
        for k,v in Poly(x).items():
            out[k]=out.get(k,0)+v
        return out
    __radd__=__add__
    def __neg__(self):
        return Poly({k:-v for k,v in self.items()})
    def __sub__(self,x):
        return self+(-Poly(x))
    def __rsub__(self,x):
        return Poly(x)+(-self)
    def __mul__(self,x):
        out=Poly(0)
        for (i,j),v in self.items():
            for (u,w),b in Poly(x).items():
                key=(i+u,j+w)
                out[key]=out.get(key,0)+v*b
        return out
    __rmul__=__mul__
    def __pow__(self,n):
        need(type(n)==int and n>=0)
        r=Poly(1)
        for k in range(n):
            r=r*self
        return r

p=Poly({(1,0):1})
d=Poly({(0,1):1})
for h,c in [(9,4),(121,17),(144,17)]:
    y=p+h
    a=y+1
    m=(a-d)**2+4*y*d
    n=(a+8-d)**2+4*y*d
    # R=r/s and J=8j/(a*m).
    r=a**2*n
    s=(a+8)**2*m
    j=m-a*(a-d)
    need(not any((s-r-16*d*(3*y**2+y*d+10*y+5*d-9)).values()))
    need(not any((j-d*(3*y+d-1)).values()))
    # 2*d*A = 2*Y^3*a^2*m*n*(J+(1-1/R)/2 - 16*c*d/Y^3).
    lo=16*j*a*n*y**3+(r-s)*m*y**3-32*c*d*a**2*m*n
    # 2*d*B = 2*Y^3*a*(Y+9)^2*m*(320*d/Y^3-J-(R-1)/2).
    hi=640*d*a*s-16*j*(a+8)**2*y**3+(s-r)*a*y**3
    need(all(v==0 or (j>=1 and v%2==0) for f in (lo,hi) for (i,j),v in f.items()))
    need(all(v>=0 for v in hi.values()))
    need(all(v<=0 for (i,j),v in lo.items() if j>=2))
    need(all(i<=6 or v==0 for (i,j),v in lo.items()))
    coeff=[sum(v for (i,j),v in lo.items() if i==k)//2 for k in range(7)]
    need(all(v>0 for v in coeff))
    print('h =',h,'c =',c,'lower polynomial coefficients at d=1:',coeff)
# Bennett et al. applies at T = 11/2: log(15/pi) < 1.567, using pi > 3.14.
need(Fraction(1500,314) < sum(Fraction(1567,1000)**i/factorial(i) for i in range(12)))
print('All integer polynomial certificates passed.')
