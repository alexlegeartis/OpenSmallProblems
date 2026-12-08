#!/usr/bin/env python3
"""Exact scalar inequalities in the 320/227 circumscribed quadrilateral proof."""
from fractions import Fraction as F

M, L, Delta = F(227, 40), F(261, 100), F(363, 20000)
k, D, delta = F(19, 250), F(23, 200), F(7, 100)
half = F(1, 2)
h, S, P0 = half - 1/L, 1-M/8, F(1, 4)-(M-2)/16
J = P0 + (h-k)*(S-h)
s = k/(half+D)

assert 0 < L < M/2
assert L*L-M*L+8 == F(7, 20000) > 0
assert M-L == F(613, 200)
assert 0 < M-Delta and (M-Delta)**2 < 32 < M*M
assert 0 < k < h and 2*h < S
assert 0 < delta < D < half
assert 0 < 1 - 2/(M-L) < F(7, 20)
assert F(7, 20)/(half+delta) < F(2, 3)
assert 2*Delta/L < F(1, 50)
assert F(2, 3)*(half+delta+F(1, 50)) < 1
assert 2*s*D < 1
assert M/16 < 2/L

error = 2*Delta/L + (Delta/L)**2
gains = (
    k*D/(half+D),
    s*s*(1-4*D*D)/(1+s*s),
    h*delta/(half+delta),
    J*(half-delta)**2/((half+delta)**2+J),
)
assert error < F(7, 500) < min(gains)
assert F(8)/M == F(320, 227)
assert F(141, 100)-F(320, 227) == F(7, 22700)
print("PASS exact 320/227 scalar certificate")
print("cost bound:   ", error, float(error))
print("four savings:", [(g, float(g)) for g in gains])

