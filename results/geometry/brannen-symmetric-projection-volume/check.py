#!/usr/bin/env python3
"""Exact inclusion-exclusion evaluation of the Brannen counterexample."""
from fractions import Fraction as Q
from math import comb, factorial

def cut(m, v):
    return Q(sum((-1)**j * comb(m, j) * max(0, m+v-2*j)**m
                 for j in range(m+1)), factorial(m))

def values(n):
    volume = cut(n, 1) - cut(n, -1)
    axis_facet_area = cut(n-1, 0) - cut(n-1, -2)
    projection_volume = (n+1) * (2*axis_facet_area)**n
    return volume, axis_facet_area, projection_volume / volume**(n-1)

V5, a5, R5 = values(5)
V10, a10, R10 = values(10)
assert (V5, a5, R5) == (Q(88,5), Q(22,3), Q(6875,162))
assert (V10, a10, R10) == (
    Q(381773117,907200), Q(34706647,181440), Q(216916543750000,121541485527))
ratio = R5**2 / R10
assert ratio == Q(181561972207,179919258048) > 1
assert ratio.numerator - ratio.denominator == 1642714159
assert Q(2**10)*Q(9,8)**3 == 1458 < R10
print("PASS Brannen symmetric counterexample:", ratio, "=", float(ratio))

