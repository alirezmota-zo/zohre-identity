"""Worked comparison at the lower height using exact rational enclosures."""
from fractions import Fraction as Q
from sharp import bounds

def need(ok):
    if not ok:raise ArithmeticError('failed example')
c,C=bounds('1.5')
# At Y=9, d=0 differentiate the logarithmic defect at zero.
Ed0= -Q(16,200)+Q(8,100)+Q(8*10*16,100**2)
b=Q(729,16)*Ed0
need(b==Q(729,125))
def lower(a):return a+(9*a-Q(154548,4225))/12
def upper(a):return (3*b+a)/4
need(Q('5.5354')<lower(c)<lower(C)<Q('5.5355'))
need(Q('5.6002')<upper(c)<upper(C)<Q('5.6003'))
need(Q(233)<(20-C)/(upper(C)-lower(c))<(20-c)/(upper(c)-lower(C))<Q('233.02'))
# Independent point value at d=1/4 and y=9.
d=Q(1,4);y=9
M=(y+1-d)**2+4*y*d
N=(y+9-d)**2+4*y*d
R=(y+1)**2*N/((y+9)**2*M)
J=8*d*(3*y+d-1)/((y+1)*M)
z=(1-R)/(1+R)
need(0<z<1)
p=sum(z**(2*k+1)/(2*k+1) for k in range(24))
top=y**3*(J-p)/(16*d)
bottom=top-y**3*z**49/(16*d*49*(1-z**2))
need(lower(C)<Q('5.58343736')<bottom<top<Q('5.58343737')<upper(c))
print('At shift 2, t = H = 3/2, |delta| = 1/4.')
print('C1 = 729/125, lower in (5.5354, 5.5355), upper in (5.6002, 5.6003).')
print('Normalised discrepancy in (5.58343736, 5.58343737).')
print('Original interval width / refined width in (233, 233.02).')
