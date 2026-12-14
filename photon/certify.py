#!/usr/bin/env python3
"""Reproducible interval checks for the Zohre photon identity. Python 3 + python-flint 0.9.0.
Run without data files: python3 certify.py. No critical-line theorem is used.
Read the note for analytic inputs and the distinction between complete and projected products.
"""
from flint import arb, acb, acb_series, ctx, dirichlet_char
from math import comb, factorial
from pathlib import Path
import argparse

def need(b, why):
    if not b:
        raise ArithmeticError(why)

chi = dirichlet_char(4,3)
T = 300
M = 149
PLACES = 152
DPS = 205

def beta(z):
    # beta(s) = 4^(-s) [zeta(s, 1/4) - zeta(s, 3/4)].
    return (-(z*arb(4).log())).exp()*(z.zeta(arb(1)/4)-z.zeta(arb(3)/4))

def count(T):
    """Check the top horizontal segment, then compute its continuous argument."""
    ctx.dps=55
    t = arb(T)
    intervals = [(arb(1)/2, arb(2))]
    leaves = 0
    while intervals:
        a,b = intervals.pop()
        q = acb(a.union(b),t)
        # Check via two interfaces. Both are FLINT, not separate trusted kernels.
        if beta(q).real > 0 and chi.l_function(q).real > 0:
            leaves += 1
            continue
        need(b-a>arb(1)/2**18, 'top segment not resolved')
        mid = (b+a)/2
        intervals.extend([(a,mid),(mid,b)])
    arg = t/2*(4/arb.pi()).log()+acb(arb(3)/4,t/2).lgamma().imag+beta(acb(arb(1)/2,t)).arg()
    ratio = arg/arb.pi()
    n = ratio.unique_fmpz()
    need(n is not None and ratio.rad() < arb('1e-30'), 'ambiguous winding')
    print('Count at height',T,'=',int(n),'| positive-real top panels',leaves,'| winding',ratio.str(30),flush=True)
    return int(n)

def sign_enclosures(t):
    """Sign via the continuous phase times beta. Cross-check with FLINT Hardy Z."""
    w = acb(arb(1)/2,t)
    phase = t/2*(4/arb.pi()).log()+((w+1)/2).lgamma().imag
    b = beta(w)
    z = b*acb(0,phase).exp()
    h = chi.hardy_z(t)
    need(0 in z.imag and 0 in h.imag and z.real.overlaps(h.real), 'inconsistent Hardy values')
    need(z.real>0 or z.real<0, 'unresolved sign')
    return 1 if z.real>0 else -1

def find_candidates(n):
    # Nonrigorous search only. All returned decimal guesses are checked afterwards.
    ctx.dps = 26
    guesses = []
    for density in (8,16,32):
        a,fa = arb(0),chi.hardy_z(arb(0)).real.mid()
        coarse=[]
        for j in range(1,density*T+1):
            b = arb(j)/density
            fb = chi.hardy_z(b).real.mid()
            if fa*fb < 0:
                coarse.append((a,b))
            a,fa = b,fb
        if len(coarse)==n:
            break
    need(len(coarse)==n,'search did not find enough changes')
    print('Initial candidates',len(coarse),flush=True)
    for left,right in coarse:
        ctx.dps=23
        for i in range(9):
            mid = (left+right)/2
            if chi.hardy_z(left).real*chi.hardy_z(mid).real < 0:
                right = mid
            else:
                left = mid
        u = (left+right)/2
        for dig in (27,38,58,95,166,195,195):
            ctx.dps=dig
            p = acb_series([acb(arb(1)/2,u),acb(0,1)],2).dirichlet_l(chi)
            u=(u-(p[0]/p[1]).real).mid()
        guesses.append(u.str(PLACES+10,radius=False))
    return guesses

def certify(guesses,n,check_extra=True):
    ctx.dps=DPS
    need(len(guesses)==n, 'missing or extra entries')
    last = arb(6)
    rad = arb(1)/10**PLACES
    boxes=[]
    for i,guess in enumerate(guesses,1):
        v = arb(guess)
        a,b = (v-rad).lower(), (v+rad).upper()
        need(last<a and a<b and b<T, 'invalid ordering or range')
        need(sign_enclosures(a)!=sign_enclosures(b), 'no sign crossing at '+str(i))
        tb=a.union(b)
        need(last<tb.lower() and tb.upper()<T, 'overlapping or out-of-range hull')
        need(tb.rad() < 2*rad, 'excessive enlargement')
        if check_extra:
            need(0 in chi.l_function(acb(arb(1)/2,tb)), 'missing zero in ball')
        boxes.append(tb)
        last=tb.upper()
    print(n,'pairwise disjoint intervals with certified sign changes, max radius < 2e-'+str(PLACES))
    print('First and last',boxes[0].str(27),boxes[-1].str(27),flush=True)
    return boxes

def roots(read=None,write=None):
    need(chi.is_real() and chi.is_primitive() and chi.conductor()==4 and chi.parity()==1,'wrong character')
    need(count(6)==0, 'unexpected low zero')
    n=count(T)
    need(n==203,'unexpected count')
    seeds = Path(read).read_text().splitlines() if read else find_candidates(n)
    if write:
        Path(write).write_text('\n'.join(seeds)+'\n')
    return certify(seeds,n)

def spectral(boxes):
    """No restriction on zeros above T. The omitted q values can be nonreal."""
    ctx.dps=DPS
    pi=arb.pi()
    qs=[t*t+arb(1)/4 for t in boxes]
    samples=[((2/q).log1p()-2/q) for q in qs]
    # Cardinal polynomial interpolation with exact integer weights before conversion.
    grid=[2*j*(2*j+1) for j in range(1,M+1)]
    sec=[1]
    interp=arb(0)
    from math import prod
    for j,x in enumerate(grid,1):
        sec.append(-sum(comb(2*j,2*k)*sec[k] for k in range(j)))
        t=(arb(abs(sec[j])) * factorial(j)*pi**j / factorial(2*j)).log()
        h=(t-sum((x/q).log1p() for q in qs))/x
        a=prod(2-y for y in grid if y!=x)
        b=prod(-y for y in grid if y!=x)
        d=prod(x-y for y in grid if y!=x)
        interp += (arb(a-b)/d)*h
    partial=sum(samples)
    print('203 compensated factors, no tail',partial.exp().str(28))
    E=4*arb(factorial(2*M+1))/((M+1)*T**(2*M))
    need(E<arb('1.79e-128'),'analytic remainder')
    mid=partial+2*interp
    need(mid.rad()<arb('2.77e-153'),'numerical remainder')
    print('Logarithmic truncation bound',E.str(20),'| pre-tail radius',mid.rad().str(10))
    return (mid+arb(0,E.upper())).exp()

def thermo():
    """Oscillator integrals expanded as positive series with a geometric majorant."""
    ctx.dps=DPS
    pi=arb.pi()
    s=3*arb(3).zeta()
    v=2*s
    N=71
    for n in range(1,N+1):
        z=2*pi*n
        for k in range(1,N//n+1):
            w=2*(-k*z).exp()
            s+=w*(z**2/k+3*z/k**2+arb(3)/k**3)
            v+=w*(z**3+3*z**2/k+6*z/k**2+arb(6)/k**3)
    # At r=nk, z<7r. There are at most r pairs. The geometric ratio beyond N is <1/2.
    j=N+1
    e=2400*j**4*arb(-6*j).exp()
    err=arb(0,e.upper())
    s,v=(s+err)/(2*pi),(v+err)/(2*pi)
    F=30*s*(2*v-3*s)/pi**2
    unit=arb(2).rsqrt()
    # AGM(1, 1/sqrt(2)) = 1 / theta^2.
    theta8=1/arb(1).agm(unit)**4
    G=arb.const_catalan()
    lattice=G*theta8
    gaussian=1+2*sum((-pi*n*n).exp() for n in range(1,13))+arb(0,(4*arb(-3*169).exp()).upper())
    need((gaussian**8).overlaps(theta8),'Gaussian vs AGM')
    need(s.overlaps(2*G/3) and v.overlaps(G+pi**2*theta8/40),'individual factors')
    need(F.overlaps(lattice),'lattice comparison')
    for x in (s,v,F,lattice):
        need(x.rad()<arb('1e-170'),'thermal or lattice radius')
    print('s =',s.str(50),'v =',v.str(50))
    print('v/s =',(v/s).str(53))
    print('F =',F.str(135))
    print('Relative thermodynamic check',((F-lattice)/lattice).str(8))
    bulk=2*pi**2/45
    casimir=30*(s-bulk)*(2*v-3*s-3*bulk)/pi**2
    need(casimir<0, 'bulk control')
    print('Bulk-subtracted F =',casimir.str(24))
    return F,lattice

def tail(H):
    """Apply the published counting bound of Bennett et al. at heights >= H.
    No assumption on zeros above H. Calling with H=25 million uses Platt below H.
    """
    pi=arb.pi()
    L=(2*arb(H)/pi).log()
    ell=(2*arb(H+2)/pi).log()
    need(ell>2,'height for explicit counting error')
    # For both signs N(t), |error| <= 3 ell(t). For t>=H, ell(t)<=ell(H)+log(t/H).
    main=(L+arb(1)/5)/(2*pi*H**5)
    error=arb(15)/(2*H**6)*(2*ell+arb(1)/6)
    out=main+error
    print('Upper bound on log(D/P) if verified through',H,':',out.str(25))
    return out

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--read',help='Optional text file of candidate ordinates. All entries are checked.')
    parser.add_argument('--write',help='Save search guesses for later reuse.')
    args=parser.parse_args()
    boxes=roots(args.read,args.write)
    z=spectral(boxes)
    f,g=thermo()
    a,b=f*(-arb.const_euler()).exp(),g*(-arb.const_euler()).exp()
    need(a.overlaps(z) and b.overlaps(z),'spectral vs photon and lattice')
    hull=a.union(b).union(z)
    need(2*hull.rad()<arb('3.7e-128'),'total width')
    lo=(hull.lower()*10**132).floor().unique_fmpz()
    hi=(hull.upper()*10**132).ceil().unique_fmpz()
    need(lo is not None and hi is not None and 0<hi-lo<37000,'outward decimal endpoints')
    print('Each D value lies between these inclusive endpoints in units of 10^-132')
    print('  lo =',lo)
    print('  hi =',hi)
    print('Combined D enclosure width <=',(2*hull.rad()).str(10))
    e1=tail(T)
    e2=tail(25000000)
    need(e1<arb('4.68e-13') and e2<arb('2.74e-37'),'height check')
    print('All interval checks passed.')

if __name__=='__main__':
    main()
