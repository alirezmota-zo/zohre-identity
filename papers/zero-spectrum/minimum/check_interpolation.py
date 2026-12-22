"""Exact rational spot checks for Sections 2, 3 and 6 of minimum.tex.

Python 3.9+, standard library only. The finite identities are tested
independently of floating-point quadrature and of any zero data.
"""
from fractions import Fraction as Q
from math import comb, prod


def node(j):
    return Q(4*j-1, 2)


def verify_moments_and_weights():
    S = T = Q(0)
    tests = 0
    for n in range(1, 33):
        S += node(n)
        T += node(n)**3
        if S != n*n+Q(n, 2) or T != S*(2*S-Q(3,4)):
            raise ArithmeticError(('node moment', n))
        for j in range(1, n+1):
            a = node(j)
            residue = 2*a*prod((a+node(k))/(a-node(k))
                               for k in range(1, n+1) if k != j)
            w = Q((-1)**(n-j)*comb(2*n+2*j,n+j)*comb(n+j,2*j),
                  4**n*(2*j-1))
            if residue/(a*a-Q(1,4)) != w:
                raise ArithmeticError(('residue', n, j))
            tests += 1
    print('First and third node moments checked through n = 32.')
    print('Residues against closed weights:', tests)


def verify_kernel():
    tests = 0
    # Include the interpolation nodes and points on either side of the line.
    for z in (Q(3,4), Q(-1,4), Q(5,6), Q(7,8), Q(0)):
        for s in (Q(1,10), Q(1,2), Q(4,5), Q(5,4), node(1), node(4),
                  Q(15,4), Q(3), Q(10), Q(113,5)):
            A = p = Q(1)
            rhs = Q(0)
            for n in range(1, 25):
                a = node(n)
                p_next = p*(a+z)/(a-z)
                rhs += A*(p_next+p)/(a+s)
                A *= (a-s)/(a+s)
                p = p_next
                if (1-A*p)/(s-z) != rhs:
                    raise ArithmeticError(('kernel', z, s, n))
                tests += 1
    print('Finite interpolation comparisons:', tests)
    if Q(6,50)-Q(21,410)-Q(1,16) != Q(103,16400):
        raise ArithmeticError('adjacent sum margin')
    if Q(6,50)-(Q(21,10)+Q(16,7))/41-Q(1,100) != Q(87,28700):
        raise ArithmeticError('weighted pair margin')
    print('Margins above the two stated pair bounds: 103/16400 and 87/28700.')


if __name__ == '__main__':
    verify_moments_and_weights()
    verify_kernel()
