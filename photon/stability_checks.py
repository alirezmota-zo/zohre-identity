"""Independent ball-arithmetic stress cases for the two refined inequalities.
The edge constants are differentiated in closed form. The left hand side
is computed as a complex factor, without using the rational kernel.
"""
from flint import arb,acb,ctx
ctx.dps=460
def need(b,msg):
    if not b: raise ArithmeticError(msg)
def derivatives(y,d,L):
    a=y+1-d
    b=a+4*L
    M=a*a+4*y*d
    N=b*b+4*y*d
    md=4*y-2*a
    nd=4*y-2*b
    my=2*a+4*d
    ny=2*b+4*d
    Ed=(nd/N-md/M)/2+4*L/M+4*L*a*md/M**2
    Ey=(ny/N-my/M)/2+1/(y+1)-1/(y+1+4*L)-4*L/(y+1)**2-4*L/M+4*L*a*my/M**2
    return Ed,Ey
def test():
    count=0
    for Hs in ['1.5','2','6','300','25000000']:
        H=arb(Hs)
        y=4*H**2
        h=1/H**2
        for L in [arb('1e-15'),arb(3)/4,arb(2),H**2-arb(1)/4]:
            R=(y+1)**2*((y+4*L)**2+4*y)/((y+1+4*L)**2*y*(y+4))
            E=12*L/((y+1)*(y+4))+R.log()/2
            Ed,Ey=derivatives(y,arb(1),L)
            alpha=y**2*(3*y**2*E+y**3*Ey)/64
            kappa=y**4*(E-Ed)/16
            C0=5*L**2
            C1=y**3*derivatives(y,arb(0),L)[0]/16
            C2=y**3*E/16
            need(0<C2<C1<C0 and alpha>0 and kappa>0,'bad ordering or slopes')
            for ai,factor in enumerate([arb(1),1+arb('1e-28'),arb(3),arb(100)]):
                t=factor*H
                v=1/t**2
                for di,D in enumerate([arb(1)/2,arb(1)/2-arb('1e-28'),arb(1)/16,arb('1e-30')]):
                    r=D**2*v
                    low=C2+alpha*(h-v)+kappa*(v/4-r)
                    high=C0-(C0-C1)/h*(v-4*r)-(C0-C2)/h*4*r
                    point=acb(arb(1)/2+D,t)
                    z=L/(point*(1-point))
                    u=L/(t*t+arb(1)/4)
                    observed=(abs((1+z)*(-z).exp()).log()-(u.log1p()-u))*t**6/(D*D)
                    if ai==0 and di==0:
                        need(observed.overlaps(C2) and low.overlaps(C2) and high.overlaps(C2),'endpoint')
                    else:
                        need(low<observed<high,'strict refined comparison')
                    count+=1
    print('Checked',count,'refined inequalities at 460 decimal digits, including near-edge cases.')
if __name__=='__main__':
    test()
