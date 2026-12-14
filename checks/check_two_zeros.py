"""Independent integer interval check for the two-zeros paper. No Arb, zero table, or Lean.
Python >= 3.10. All rows and primitive nullvectors are generated here.
Optionally compare a checkout with python3 check_two_zeros.py checks/weights
Checks the finite arithmetic only. The analytic proof and RH input remain separate.
"""
import sys
from fractions import Fraction as F
from functools import cache
from math import factorial as fact, comb, gcd, prod
from pathlib import Path
if not __debug__: raise RuntimeError("Run without -O")
folder=Path(sys.argv[1]) if len(sys.argv)>1 else None
class I:
    """Closed rational intervals."""
    def __init__(self,a,b=None):
        self.lo,self.hi=F(a),F(a if b is None else b)
        assert self.lo<=self.hi
    def __add__(self,y):
        y=ival(y)
        return I(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,y):return self+-y
    def __rsub__(self,y):return -self+y
    def __mul__(self,y):
        y=ival(y)
        z=[a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(min(z),max(z))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=ival(y)
        assert y.lo>0
        return self*I(1/y.hi,1/y.lo)
def ival(x):return x if isinstance(x,I) else I(x)

bits=384
U=2**bits
def atanh2(x):
    """2 atanh(x) for 0 <= x <= 1/3. Rounded down in units 1/U.
    n=bits terms, tail <= 2 x^(2n+1)/(1-x*x) < 1/U."""
    assert 0<=x<=F(1,3)
    n=bits
    xl=x*U//1; xh=-(-x*U//1)
    a,b=xl,xh
    lo=hi=0
    for j in range(1,2*n,2):
        lo+=2*a//j
        hi+=-(-2*b//j)
        a=a*xl*xl//U**2
        b=-(-b*xh*xh//U**2)
    return I(F(lo,U),F(hi+1,U))
LN2=atanh2(F(1,3))
@cache
def ln(x):
    x=F(x); assert x>0
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**F(k): k-=1
    y=x/(2**F(k))
    assert 1<=y<2
    return atanh2((y-1)/(y+1))+k*LN2

@cache
def logzeta(s):
    """Euler-transform eta via the integral against (-log x)^(s-1)/(s-1)! on [0,1].
    1/(1+x)=sum_{j=0}^{bits-1} (1-x)^j/2^(j+1) + ((1-x)/2)^bits/(1+x).
    The positive tail is <=1/U. The coefficient of x^k times U in the partial sum
    is (-1)^k sum_{j>k} binom(bits,j). Each monomial integrates to 1/(k+1)^s.
    """
    assert s>=2
    c=U; lo=0
    for k in range(bits):
        c-=comb(bits,k)
        lo+=(-1)**k*c//(k+1)**s
    fac=1-F(1,2**(s-1))
    return I(ln(F(lo,U)/fac).lo,ln(F(lo+bits+1,U)/fac).hi)
# pi^2=6*zeta(2)
logpi=(ln(6)+logzeta(2))*F(1,2)
@cache
def logX(s):
    if s==0:return I(0)
    k=s//2
    g=F(fact(2*k),4**k*fact(k)) if s%2 else fact(k-1)
    return ln(s*(s-1)*g)-k*logpi+logzeta(s)

def plus(a,b):
    out=[0]*max(len(a),len(b))
    for arr in (a,b):
        for i,x in enumerate(arr):out[i]+=x
    while out and not out[-1]:out.pop()
    return out
def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out
def diff(a):return [k*x for k,x in enumerate(a)][1:]
def divroot(a,u):
    z=[]
    c=0
    for x in a[::-1]:
        c=x+c*u
        z.append(c)
    assert z.pop()==0
    return z[::-1]

def primitive_kernel(rows):
    # Clear each row and use fraction-free elimination with a free last variable.
    from math import lcm
    r=len(rows)
    M=[]
    for row in rows:
        d=lcm(*(F(x).denominator for x in row))
        M.append([int(F(x)*d) for x in row])
    prev=1
    for k in range(r):
        pivot=next(i for i in range(k,r) if M[i][k])
        M[pivot],M[k]=M[k],M[pivot]
        u=M[k][k]
        for i in range(k+1,r):
            for j in range(k+1,r+1):
                q,rem=divmod(M[i][j]*u-M[i][k]*M[k][j],prev)
                assert rem==0
                M[i][j]=q
            M[i][k]=0
        prev=u
    v=[F(0)]*r+[F(1)]
    for k in reversed(range(r)):
        v[k]=-sum(v[j]*M[k][j] for j in range(k+1,r+1))/M[k][k]
    d=lcm(*(x.denominator for x in v))
    return [int(x*d)*(1 if v[0]>0 else -1) for x in v]

def fullrank(rows):
    # a nonzero maximal minor mod p certifies rational rank at least m-1
    p=1000000007
    mat=[[F(x).numerator*pow(F(x).denominator,-1,p)%p for x in row] for row in rows]
    for i in range(len(mat)):
        j=next(j for j in range(i,len(mat)) if mat[j][i])
        mat[i],mat[j]=mat[j],mat[i]
        for j in range(i+1,len(mat)):
            f=mat[j][i]*pow(mat[i][i],-1,p)%p
            mat[j]=[(x-f*y)%p for x,y in zip(mat[j],mat[i])]

raw=[]
for r in range(1,12):
    n=2*r*r
    raw.append((n-2*r,n+1,n+2*r,n,2))
for j in range(1,10):
    a,b,c=3*j*j-1,3*j*(j+1)+2,3*(j+1)**2-1
    raw.append((a,b,c,a if a%2 else c,1))
raw.sort(key=lambda x:x[2])
if folder: assert [tuple(map(int,line.split(','))) for line in (folder/'rows.csv').read_text().splitlines()[1:]]==[(i,*r) for i,r in enumerate(raw,1)]
assert len(set(r[3] for r in raw))==16
abc=[[(2*s-1)**2 for s in row[:3]] for row in raw]
assert all(a+c==2*b and 0<a<b<c for a,b,c in abc)
loss=[2*logX(b)-logX(a)-logX(c) for a,b,c,_,_ in raw]
assert all(g.lo>0 for g in loss)

knots1=[4*j**2 for j in (24,32,46,67,100,150,225,330)]
knotsg=[799]+[4*j**2 for j in (30,44,64,96,160,240,346)]
knots2=[799]+[4*j**2 for j in (32,48,72,109,182,269,443)]
def verify(name,knots):
    m=19 if name.startswith('k') else 20
    t=abc[:m]
    rows=[[a**j+c**j-2*b**j for a,b,c in t] for j in range(2,m-15)]
    rows+=[[F(1,(a+u)**j)+F(1,(c+u)**j)-F(2,(b+u)**j) for a,b,c in t] for u in knots for j in (1,2)]
    w=primitive_kernel(rows)
    if folder: assert w==list(map(int,(folder/(name+'.txt')).read_text().splitlines()))
    assert len(w)==m and gcd(*w)==1 and all(w)
    assert len(rows)==m-1 and all(sum(x*y for x,y in zip(row,w))==0 for row in rows)
    fullrank(rows)
    # Construct each polynomial cofactor explicitly, without dividing by any possibly repeated shift.
    parts=[mul(mul([a,1],[b,1]),[c,1]) for a,b,c in t]
    D=[1];N=[]
    for j,(wi,(a,b,c)) in enumerate(zip(w,t)):
        D=mul(D,parts[j])
        term=[wi*(b-a)**2]
        for k,d in enumerate(parts):
            if j!=k:term=mul(term,d)
        N=plus(N,term)
    for u in knots:N=divroot(divroot(N,u),u)
    assert len(N)==2*m-1 and min(N)>0
    S=sum(wi*g for wi,g in zip(w,loss))
    assert S.lo>0
    def f(y):
        x=4*F(y)**2
        return sum(wi*ln((x+b)**2/((x+a)*(x+c))) for wi,(a,b,c) in zip(w,t))/S
    print(name,'nullity 1, degree',len(N)-1,'all coefficients positive')
    return f,N,D
def pair(j,knots):
    h,N,D=verify('h'+j,knots)
    k,M,E=verify('k'+j,knots)
    P,R=mul(N,E),mul(M,D)
    V=plus(mul(P,diff(R)),[-x for x in mul(diff(P),R)])
    assert len(V)==191 and min(V)>0
    print('pair',j,'convexity polynomial all 191 coefficients positive')
    return h,k
def check(margins,floors):
    for s,a in zip(margins,floors,strict=True):
        assert s.lo>F(a)
        assert s.hi-s.lo<F(1,10**40)
        print('margin (rounded for display) %.12g >'%float(s.lo),a)
h,k=pair('1',knots1)
l,u,v='14.134','14.135','20.70445'
check([h(l)-1,k(u)-F(1,2),1-k(u),k(u)+k(v)-1,1-h(u)-h(v)],
      ['1.3324e-4','4.9921e-1','7.8164e-4','7.2537e-8','5.4848e-8'])
g,_,_=verify('g2',knotsg)
h,k=pair('2',knots2)
L,T,V='20.88','21.15','24.22413'
check([g(L)+g(u)-1,1-k(l)-k(T),2*k(T)+k(u)-1,k(T)+k(V)+k(u)-1,1-h(l)-h(T)-h(V)],
      ['4.09e-5','2.16e-2','9.97e-2','1.43e-7','2.10e-7'])
print('PASS. All bounds tested on rational enclosures before decimal display.')
# Also check the one-product threshold in §1.1 via a log inequality.
x=F('12.71788815')**2+F(25,4)
assert loss[0].hi<ln(x*x/(x*x-36)).lo
print('PASS. One product alone gives gamma1 >12.71788815 under RH.')

# Recovery.tex §§1.4, 2.3. Degree 2^(ell+1)-1 has the same digit count as
# 2^(ell+1), a positive integer which is not a power of ten.
M=16
d=F(1,M*M)/((M+1)**2+F(25,4))**2
assert d==F(1,22316176)
ell=8/d**2
assert ell==3984093690103808
nd=(ell+1)*LN2/ln(10)
assert nd.lo//1+1==nd.hi//1+1==1199331706256845
print('PASS. Original recovery degree has',nd.lo//1+1,'decimal digits.')
r=2*9*4; n=2*(r+1)**2
assert (r,n)==(72,10658)
G=9**(n-2)
assert 10**10167<G//8<10**10168
n2=2*(1+128*(1+G))**2
assert 2*10**20341 < n2 < 3*10**20341
print('PASS. First two interpolation pivots.')
