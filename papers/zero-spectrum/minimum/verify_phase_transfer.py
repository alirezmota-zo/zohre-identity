"""Exact rational checks for the endpoint bounds in the Voros sign transfer.

Run with python3 verify_phase_transfer.py. Only the standard library is needed.
The analytic inequalities and Chourasiya--Simonic Corollary 1, Table 1
(arXiv:2507.15184v2, p. 2) are external inputs. This checks the numerical
inequalities, not the proofs of those inputs or any sequence of zeta zeros.
"""

from fractions import Fraction as Q


def require(statement, label):
    if not statement:
        raise ArithmeticError(label)


def exp_bounds(x):
    """Enclose exp(x) at rational x by Taylor expansion and a geometric tail."""
    x = Q(x)
    if x < 0:
        l, u = exp_bounds(-x)
        return 1 / u, 1 / l
    # Include degree 400. The ratios following degree 401 are <= x/402.
    require(x < 402, 'exponential input too large')
    term = total = Q(1)
    for j in range(1, 401):
        term *= x / j
        total += term
    tail = term * x / 401 / (1 - x / 402)
    return total, total + tail


def lo(x):
    return exp_bounds(x)[0]


def hi(x):
    return exp_bounds(x)[1]


def verify():
    # Main text. Assumes 3.14 < pi < 22/7. All decimals below are rationals.
    from math import gcd
    require(gcd(9239, 18480) == 1 and 9239 % 8 == 7, 'twist residue class')
    require(Q(3,42) + Q(7,50) < Q(1,4), 'first kernel terms')
    require(Q(21,44) - Q(21,100) > Q(13,50), 'trigamma')
    require(4*Q('1.01')*Q(5,3)/Q('0.99')**3 < 8, 'rational derivative')
    require(1 + Q(1,164) < Q('1.01')**2, 'endpoint length estimate')
    require(Q(1,164) < Q('0.01'), 'denominator estimate')
    require(Q(21,4)/Q(22,7) > Q(5,3), 'log argument')
    require(hi(Q(1,2)) < Q(5,3), 'log lower endpoint')
    require(hi(Q(7,24)) < Q(7,5), 'large ordinate loss')
    main = Q(1,12) + Q(13,75)
    require(main - Q(6,41) > Q(11,100), 'projected coefficient')
    margin = main - Q(37,205) - Q(3,40)
    require(margin == Q(29,24600) > 0, 'local sign estimate')
    require(Q(35,24)*Q(2,11) - Q(15,4)*Q(1,21) > Q(3,40), 'Lambda 2')
    require(Q(3,40) > Q(1,14), 'first coefficient gap')
    require(hi(Q(1,8)) < Q(8,7), 'imbalance factor')
    require(Q(3,2)*Q(164,165)*2*Q(14,614) > Q(3,50), 'first projection')
    require(Q(6,50) - Q(21,410) > Q(1,16), 'pair sum')
    require(Q(6,50) - (Q(21,10)+Q(16,7))/41 > Q(1,100), 'weighted inequality')
    print('Local sign margin above 3/40:', margin)
    print('Projected coefficient, adjacent pair and weighted bounds passed.')
    H = 3 * 10**12
    N = 10**59
    K = Q('1.04') * 29**2 / H**2
    R = Q('107.82')
    pref = Q('50.3')

    require(hi(28) < H < lo(29), '28 < log H < 29')
    require(H * 29 < lo(Q('32.1')), 'log(H log H) < 32.1')
    require(Q(28, 27) < Q('1.04'), 'convexity at a = 0')
    require(Q(56, 25) < Q('1.04') * lo(Q('0.8')), 'convexity at a = 1')
    require(10 + Q(168, 28) <= 16, 'additive term')

    # Real-phase estimates. Use 3 < pi < 22/7.
    z0 = Q(1,41)
    zh = Q(2,10**11)
    require((1 + Q(1,41))/42 == z0, 'mass multiplier')
    require(Q(2,H)*(29+1) <= zh, 'tail mass')
    require(lo(Q('8.57')) > 5248, 'log U0 < 8.57')
    u = Q(5248)
    d = Q('8.57')
    require(2*50*(d+Q('0.5'))/u < Q('0.18'), 'phase replacement')
    require(4*d/(50*u)+4*(1+d)/u < Q('0.01'), 'count replacement')
    require(Q('0.5') - Q('0.02')/3 > Q('0.493'), 'slope')
    require(lo(Q('5.76')) > Q(2200,7), 'log(100 pi) < 5.76')
    require(Q('2.88') + Q('0.18') + Q('0.01') + 4*z0 + zh
            < Q('3.2'), 'affine lower bound')
    require(1 + Q(2*512, H) < lo(1-Q(6,H)), 'left endpoint L < 1')
    require(hi(Q('0.5'))*K*(30*hi(33) + 16) < Q('0.00001'), 'left error')
    require(hi(6) < 512, 'log 512 > 6')
    require(Q('0.986')*6 - Q('3.2') - Q('0.00001') > 2, 'left margin')
    print('At n = 512 the excess is below 0.00001 and the margin exceeds 2.')

    require(1 + Q(2*N, H) < lo(R-Q(6,H)), 'right endpoint L < 107.82')
    require(2*K*hi(R/2) < pref, 'right prefactor')
    # (lower limit, upper limit, B, tangent point, strict upper bound)
    rows = [
        (Q(0), Q(1,32), 47, Q(1,64), Q('63.3')),
        (Q(1,32), Q(1,16), 36, Q(3,64), Q('30.8')),
        (Q(1,16), None, 30, Q(1,10), Q('25.9')),
    ]
    total = Q('7.5')
    require(pref*16/R < total, 'constant contribution')
    for j, (left,right,B,b,cap) in enumerate(rows,1):
        m = R - 99/(1+b)**2
        c = 99*b**2/(1+b)**2
        require(m > 0, 'exponential decay')
        # For the last row the upper limit is enlarged to infinity.
        diff = hi(c-m*left) - (lo(c-m*right) if right is not None else 0)
        value = pref*B*diff/m
        require(value < cap, 'integral row ' + str(j))
        total += cap
        print(f'Row {j} below {cap.numerator*10//cap.denominator}/10.')
    require(total == Q('127.5'), 'right error')
    require(hi(Q('2.3025')) < 10, 'log 10 > 2.3025')
    require(Q('0.986')*59*Q('2.3025') - Q('3.2') - total > 3, 'right margin')
    print('At n = 10^59 the excess is below 127.5 and the margin exceeds 3.')
    print('All rational endpoint checks passed.')


if __name__ == '__main__':
    verify()
