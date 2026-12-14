"""Adversarial checks. Each mutation of the guesses must be rejected."""
from pathlib import Path
from certify import *
ctx.dps = DPS
seeds=Path('seeds.txt').read_text().splitlines()
need(len(seeds)==203, 'bad seed count')
for label, alt in [
    ('omitted',seeds[1:]),
    ('repeated',seeds[:1]+seeds[:1]+seeds[2:]),
    ('reversed',seeds[1::-1]+seeds[2:]),
    ('outside range',['5.5']+seeds[1:]),
    ('perturbed at depth 130',[(arb(seeds[0])+arb('1e-130')).str(165,radius=False)]+seeds[1:])]:
    try:
        certify(alt,203)
    except ArithmeticError as e:
        print('rejected:',label,'|',e)
    else:
        raise AssertionError(label+' accepted')
# Synthetic off-line factors and their conjugates; no claim these are actual zeros.
ctx.dps=DPS
n=0
for height in ['1.5','2','6','10','300','25000000','1e8']:
    t=arb(height)
    y=4*t*t
    R=(y+1)**2*(y+16)/(y*(y+9)**2)
    c=4*t**6*(24/((y+1)*(y+4))+R.log()/2)
    need(c<20 and c>20-378/y, 'rational estimate')
    zero=acb(arb(1)/2,t)
    wz=2/(zero*(1-zero))
    xx=8/(1+4*t*t)
    need(0 in abs((1+wz)*(-wz).exp()).log()-(xx.log1p()-xx),'line control')
    for shift in ['-0.5','-0.2','1e-45','0.01','0.49']:
        dv=arb(shift)
        z=acb(arb(1)/2+dv,t)
        w=2/(z*(1-z))
        x=8/(1+4*t*t)
        e=abs((1+w)*(-w).exp()).log()-(x.log1p()-x)
        lower=17 if t>=6 else 4
        mass=dv*dv/t**6
        need(lower*mass<e and e<20*mass,'synthetic gap comparison')
        need(abs(1+w)<1+x and w.real<x,'individual comparisons')
        if shift=='-0.5':
            need((c*mass).overlaps(e), 'sharp lower endpoint')
        else:
            need(c*mass<e, 'strict sharp lower comparison')
        r=acb(arb(1)/2-dv,t)
        need((r*(1-r)).overlaps((z*(1-z)).conjugate()),'reflected point')
        n+=1
print('Checked',n,'displaced factors and their reflections, 7 endpoint cases and 7 zero-displacement cases.')

# Theorem 2. Nonintegral shifts, small shifts, and the maximal permitted shift.
# The lower endpoint is computed from the explicit formula. The tested point
# is evaluated independently via complex arithmetic.
def gap(t,d,L):
    r=acb(arb(1)/2+d,t)
    v=L/(r*(1-r))
    u=L/(t*t+arb(1)/4)
    return abs((1+v)*(-v).exp()).log()-(u.log1p()-u)

count_cases=0
for Hs in ['1.5','2','6','300','25000000']:
    H=arb(Hs)
    y=4*H**2
    for L in [arb('1e-15'),arb(3)/4,arb(2),H**2-arb(1)/4]:
        R=(y+1)**2*((y+4*L)**2+4*y)/((y+1+4*L)**2*y*(y+4))
        c=4*H**6*(12*L/((y+1)*(y+4))+R.log()/2)
        need(0<c and c<5*L**2,'family endpoints')
        for a in [1,3,100]:
            t=a*H
            for d in [arb(1)/2,arb(1)/16,arb('1e-30')]:
                w=d*d/t**6
                E=gap(t,d,L)
                need(E<5*L**2*w,'family upper')
                if a==1 and d==arb(1)/2:
                    need(E.overlaps(c*w),'family endpoint')
                else:
                    need(E>c*w,'family strict lower')
                count_cases+=1
need(gap(arb(1)/5,arb(1)/10,2)<0,'small-height failure')
print('Checked',count_cases,'variable-shift cases and the small-height counterexample.')
