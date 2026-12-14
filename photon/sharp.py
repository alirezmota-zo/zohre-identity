"""Exact rational checks for the sharp comparison. Python standard library only."""
from fractions import Fraction as F

def need(ok, message):
    if not ok:
        raise ArithmeticError(message)

def bounds(T, m=24):
    """Enclose c(T) with rational bounds on atanh(z) at z = (1-R)/(1+R)."""
    T = F(T)
    y = 4*T*T
    need(y >= 9, 'wrong height')
    # Both unsimplified and simplified forms at d=1.
    M = y*y+4*y
    N = (y+8)**2+4*y
    R = (y+1)**2*(y+16)/(y*(y+9)**2)
    J = 24/((y+1)*(y+4))
    need(R == (y+1)**2*N/((y+9)**2*M), 'ratio identity')
    need(J == 8/(y+1)-8*y/M, 'adjustment identity')
    z = (1-R)/(1+R)
    need(0 < z < 1, 'atanh argument')
    a = sum(z**(2*k+1)/(2*k+1) for k in range(m))
    err = z**(2*m+1)/((2*m+1)*(1-z*z))
    return 4*T**6*(J-a-err),4*T**6*(J-a)

def check():
    c = F(64,3)*F(9,13)**6
    B = 2 - F(7,8)*c
    need(B == -F(266614,4826809) < 0, 'weighted derivative')
    print('Bound on derivative of weighted kernel =',B)
    previous=F(0)
    for T, floor in [('1.5','4.9050010247'),('5.5','17.2234354953'),
                     ('6','17.6245085588'),('300','19.9989500438'),
                     ('25000000','19.99999999999984879')]:
        lo,hi = bounds(T)
        need(previous < F(floor) < lo < hi < 20, 'lower or upper bound')
        need(hi-lo < F(1,10**43), 'excessive radius')
        n=27
        a,b = int(lo*10**n), int(hi*10**n)
        need(a==b, 'decimal rounding')
        print('T =',T,': c(T) lies strictly between',a,'and',a+1,'in units of 10^-'+str(n))
        previous=hi
    print('All exact checks for the sharp coefficients passed.')

if __name__ == '__main__':
    check()

# Exact low-height failure of unrestricted positivity (S9).
if __name__ == '__main__':
    y,d=F(4,25),F(1,25)
    M=(y+1-d)**2+4*y*d
    N=(y+9-d)**2+4*y*d
    R=(y+1)**2*N/((y+9)**2*M)
    J=8*d*(3*y+d-1)/((y+1)*M)
    need(R==F(54665,52441) and J==-F(3,29),'counterexample input')
    need((R-1)/2+J==-F(125075,1520789)<0,'counterexample sign')
    print('Exact counterexample passed.')
