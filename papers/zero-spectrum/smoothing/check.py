"""Exact checks. Use python3 check.py [--numerical] with assertions on."""
from fractions import Fraction as Q
from math import comb
import sys
# Platt's first twelve ordinates rounded to three decimal places
# https://www.lmfdb.org/zeros/zeta/list?N=1&limit=15
ords=[Q(x,1000) for x in (14135,21022,25011,30425,32935,37586,40919,
                           43327,48005,49774,52970,56446)]
x0=ords[0]
a,d,pi=Q('0.17328'),Q('0.001'),Q('3.14159')
finite=0
for t in ords+[-t for t in ords]:
    if t==x0:
        continue
    w=a*(t-x0)
    assert abs(round(w/pi))<=4
    dist=abs(w-round(w/pi)*pi)
    finite += Q('14.16')/(abs(t)-d)*(min(1,dist+2*d)/(a*(abs(t-x0)-2*d)))**2
remainder=Q(1,42)-sum(1/((t+d)**2+Q(1,4)) for t in ords)
assert remainder<Q('0.00961')
G=59
tail=Q('14.16')*Q('0.00961')/a**2*(G/(G-x0-d)**2+G/(G+x0-d)**2)
print('Bounds on first-frequency interference, rounded up to 6 decimals')
for name,val in [('finite',finite),('tail',tail),('combined',finite+tail)]:
    print(name,-((-val*10**6)//1)/10**6)
assert finite<Q('0.765') and tail<Q('0.184') and finite+tail<Q('0.95')

def node(n):
    return Q(4*n-1,2)
def weight(n,j):
    return Q((-1)**(n-j)*comb(2*n+2*j,n+j)*comb(n+j,2*j),4**n*(2*j-1))
for z in [Q(7,10),Q(-4,7),Q(10,3)]:
    p=1
    for n in range(1,201):
        a1=node(n)
        old=p
        p*= (a1+z)/(a1-z)
        assert p-old==2*z*p/(a1+z)
        if n>=2:
            a0=node(n-1)
            assert n*p/(a1+z)-(n-1)*old/(a0+z)==old*((2*n-1)*z-Q(1,2))/((a1-z)*(a0+z))
print('600 paired identities and 597 difference identities passed.')
# Complex numbers represented by rational pairs
for x in [Q(14135,1000),Q(4,5)]:
    re,im=Q(1),Q(0)
    older=0
    for n in range(1,65):
        a1=node(n)
        u,v=(a1*a1-x*x)/(a1*a1+x*x),2*a1*x/(a1*a1+x*x)
        newre,newim=re*u-im*v,re*v+im*u
        slope=sum(weight(n,j)*(-2*x)*(node(j)**2-Q(1,4))/
                  ((x*x+Q(1,4))*(node(j)**2+x*x)) for j in range(1,n+1))
        assert slope==2*(-1)**n*newim/(x*x+Q(1,4))
        if n>=2:
            assert (-1)**n*n*(slope+older)/2==2*n*x*(a1*re-x*im)/((x*x+Q(1,4))*(a1*a1+x*x))
        older,re,im=slope,newre,newim
print('128 single and 126 paired variation identities passed.')
if sys.argv[1:]==['--numerical']:
    from mpmath import mp
    mp.dps=1120
    c=(mp.euler-1-mp.log(mp.pi))/2
    logs=[mp.log(2*j*(2*j-1)*mp.factorial(j-1)*mp.zeta(2*j)/mp.pi**j)
          for j in range(1,1025)]
    def delta(n):
        return mp.fsum(mp.mpf(w.numerator)/w.denominator*h
                       for w,h in zip((weight(n,j) for j in range(1,n+1)),logs))-mp.log(n)-c
    from math import log, sin, fsum, pi, sqrt, isqrt
    limit=1_000_000
    sieve=bytearray(b'\1')*(limit+1)
    for k in range(2,isqrt(limit)+1):
        if sieve[k]:
            sieve[k*k::k]=b'\0'*((limit-k*k)//k+1)
    powers=[]
    for p in range(2,limit+1):
        if sieve[p]:
            q,j=p,1
            while q<=limit:
                powers.append((q,j))
                q,j=q*p,j+1
    tail2=log(pi*pi/6)-fsum(1/(q*q*j) for q,j in powers)
    # Gauss-Legendre rule on unit panels in u=2n/x and geometric panels near 0.
    with mp.workdps(35):
        nodes,weights=mp.gauss_quadrature(16,'legendre')
        gl=[(float((v+1)/2),float(w/2)) for v,w in zip(nodes,weights)]
    def transform(n):
        atomic=fsum(-2*sin(n/q)**2/j for q,j in powers)-2*n**2*tail2
        def panel(a,b):
            def f(u):
                return -4*n*(sin(u/2)/u)**2/log(2*n/u)
            return (b-a)*fsum(w*f(a+v*(b-a)) for v,w in gl)
        continuous=fsum(panel(k,k+1) for k in range(1,n))
        continuous+=fsum(panel(2.**(-k-1),2.**(-k)) for k in range(55))
        return (atomic-continuous)/(2*sqrt(pi*n))
    print('n    r_n      three-term residual    modulated corrected r_n    scaled Delta    difference')
    for n in [16,32,64,65,127,128,255,256,511,512,1023,1024]:
        A,B,C=[delta(n-i) for i in range(3)]
        pair=n*(A+B)/2-0.25
        lhs=(-1)**n*(pair-A/4)
        rhs=transform(n)
        print(n,*[mp.nstr(v,10) for v in (pair,n*(A+2*B+C)/4-0.25,lhs,mp.mpf(rhs),lhs-rhs)])
