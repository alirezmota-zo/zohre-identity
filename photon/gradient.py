#!/usr/bin/env python3
"""Exact certificate for Theorem 3. Only integer arithmetic and fractions.
Each bound covers a complete rectangle, not only a sampled point.
"""
from fractions import Fraction as Q
from sharp import bounds

def need(ok, reason):
    if not ok:
        raise ArithmeticError(reason)

def main():
    need(4*(Q(10,9)**4+Q(10,9)**2)<32,'mixed derivative')
    need(6*Q(8,9)**2>Q(8,9),'inverse convexity')
    L=[]
    for j in range(36):
        X,Y=Q(j,36),Q(j+1,36)
        p,q=1+X,1+Y
        a,b=2-2*Y,2-2*X+Q(1,9)
        e=b+Q(1,9)
        l,h=p*p,q*q+a/9+Q(1,81)
        need(0<=a<=b<=e and 1<=l<=h, 'endpoints')
        L.append(-(2*e+2*b)/(p*p*l*l)+2*a**3/(q*q*h**3)-32/l**3+48*a*a/h**4)
    m=[]
    for i in range(32):
        z=Q(i+1,32)
        need((1-z)/9+z==Q(i+5,36),'panel containment')
        m.append((10*min(L[:i+5]))//1)
    need(m==[92,62,39,22,8,-1,-8,-14,-17,-19]+[-21]*22,'panel minima')
    lower=sum(Q((63-2*i)*v,20480) for i,v in enumerate(m))
    need(lower==Q(19,640),'weighted sum')
    print('Floor vector =',m)
    print('Uniform lower bound on I_rr / lambda^2 =',lower)
    # Exact first derivatives of E at the edge Y=9 and d=1.
    Y=9
    M=Y*(Y+4)
    N=(Y+4)*(Y+16)
    Md=2*Y
    Nd=2*Y-16
    Jd=Q(8,M)+Q(8*Y*Md,M*M)
    Ed=(Q(Nd,N)-Q(Md,M))/2+Jd
    # Edge E(Y,1) = 24/((Y+1)(Y+4)) + (1/2)log((Y+1)^2(Y+16)/(Y(Y+9)^2))
    Ey=-Q(24*(2*Y+5),(Y+1)**2*(Y+4)**2)+(
        Q(2,Y+1)+Q(1,Y+16)-Q(1,Y)-Q(2,Y+9))/2
    need(Ed==Q(3392,38025) and Ey==-Q(904,38025),'endpoint derivatives')
    need(Q(9*729,16)*Ed==Q(154548,4225),'kappa intercept')
    need(Q(81*729,64)*Ey==-Q(741393,33800),'alpha intercept')
    C,D=bounds('1.5')
    for label,slope,intercept,decimal in [
        ('alpha',Q(27,4),-Q(741393,33800),'11.174052775210065117'),
        ('kappa',Q(9),-Q(154548,4225),'7.565600938938863943')]:
        lo,hi=slope*C+intercept,slope*D+intercept
        need(Q(decimal)<lo<hi<Q(decimal)+Q(1,10**18),label)
        print(label,'in',decimal,'+ (0, 10^-18)')
    print('All exact stability checks passed.')
if __name__=='__main__':
    main()
