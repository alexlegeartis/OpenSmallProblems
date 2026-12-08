#!/usr/bin/env python3
"""Exact rational check of the five-dimensional section counterexample."""
from fractions import Fraction as Q
from math import prod
n, r = 5, 5
# Zonal harmonic Y=X^2-6X/(n+4)+3/((n+2)(n+4)), X=u_1^2.
def mom(j, ell):
    return prod(Q(j+2*a, n+2*a) for a in range(ell))
def avg(j, a):
    return sum(t*mom(j, i) for i,t in enumerate(a))
def square(a):
    return [sum(a[i]*a[k-i] for i in range(len(a)) if 0 <= k-i < len(a))
            for k in range(2*len(a)-1)]
Y = [Q(3, (n+2)*(n+4)), Q(-6, n+4), Q(1)]
assert avg(1, Y) == 0
norm2 = avg(1, square(Y))
assert norm2 == Q(64, 24255)
def coeff(j):
    a = [j*Y[0], Y[1], Q(3,j+2)] # j R_j Y, as polynomial in q
    assert avg(j, a) == 0
    var = avg(j, square(a))/j
    return Q(j-1,2)*norm2 + Q(r-1,2)*var
assert coeff(3)-coeff(2) == Q(-4,40425)
print("5D central sections: exact quadratic log-ratio coefficient -4/40425")
