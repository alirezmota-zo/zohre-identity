"""Optional diagnostics using mpmath. No zero table is used.

The numbers w below are artificial test points. The integrals are taken
along rays in the right half-plane, where the integrand is holomorphic.
These are finite precision comparisons, separate from the proof.
"""
from math import comb
from mpmath import mp

mp.dps = 90
def weight(n,j):
    return (mp.mpf((-1)**(n-j)*comb(2*n+2*j,n+j)*comb(n+j,2*j))
            / ((2*j-1)*4**n))

def residue(n,w):
    return mp.fsum(weight(n,j)*mp.log((w*w+(2*j-mp.mpf('0.5'))**2)
                                     /(w*w+mp.mpf('0.25')))
                   for j in range(1,n+1))

def phase_integral(n,w):
    def integrand(u):
        g = mp.mpc(1)
        for j in range(1,n+1):
            a = (2*j-mp.mpf('0.5'))*u
            g *= (mp.j*w+a)/(mp.j*w-a)
        return w*(1/g-g)/(mp.j*(w*w+u*u/4))
    return mp.quad(integrand,[0,mp.mpf('0.125'),mp.mpf('0.5'),1],
                   method='gauss-legendre')

def main():
    errors = []
    for n in (1,2,3,8,16):
        for w in (mp.mpc('6.51','0.49'),mp.mpc('14.2','0'),mp.mpc('38.9','-0.3')):
            error = abs(residue(n,w)-phase_integral(n,w))
            if error > mp.mpf('1e-62'):
                raise ArithmeticError((n,w,error))
            errors.append(error)
    print('Endpoint comparisons:', len(errors))
    print('Maximum absolute difference:',mp.nstr(max(errors),6))
    for n in (1,2,3,8,16):
        val = mp.fsum(weight(n,j)*mp.log(2*j*(2*j-1)*mp.factorial(j-1)
                                      *mp.zeta(2*j)/mp.pi**j)
                       for j in range(1,n+1))
        print('Lambda(%d) ='%n,mp.nstr(val,22))

if __name__ == '__main__':
    main()
