#!/usr/bin/env python3
"""Exact decimal check for the planar converse-plank constant (no dependencies)."""
from fractions import Fraction as Q
from math import factorial

def alternating(z, term, n):
    p = sum((-1)**k * term(z, k) for k in range(n))
    q = p + (-1)**n * term(z, n)
    return min(p, q), max(p, q)

def atan(z):
    return alternating(z, lambda z, k: z**(2*k+1)/(2*k+1), 24)
def sin(z):
    return alternating(z, lambda z, k: z**(2*k+1)/factorial(2*k+1), 15)
def cos(z):
    return alternating(z, lambda z, k: z**(2*k)/factorial(2*k), 15)

# Machin's identity, pi = 16 atan(1/5) - 4 atan(1/239).
a, b = atan(Q(1, 5)), atan(Q(1, 239))
p_lo, p_hi = 16*a[0] - 4*b[1], 16*a[1] - 4*b[0]
assert Q("3.14159265358979323846264338") < p_lo < p_hi < Q("3.14159265358979323846264339")
l, h = Q("0.8278585215111121"), Q("0.8278585215111123")
assert sin(l)[1] + l/p_lo < 1 < sin(h)[0] + h/p_hi
c_lo, c_hi = p_lo/cos(l)[1], p_hi/cos(h)[0]
assert Q("4.64420410702769") < c_lo < c_hi < Q("4.64420410702771")
print("4.64420410702769 < C* < 4.64420410702771 (exact rational check)")
