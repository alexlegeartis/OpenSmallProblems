"""Check the parameter table for the lens construction with rational bounds."""
from fractions import Fraction as Q
from math import isqrt

ROWS = [
    (9, 2360, 448, 66, 32, 99, 145),
    (10, 2335, 453, 71, 28, 83, 275),
    (11, 2316, 457, 71, 25, 72, 533),
    (12, 2299, 460, 70, 23, 63, 1047),
    (13, 2285, 463, 67, 21, 56, 2073),
    (14, 2283, 466, 64, 21, 51, 4123),
]

def root_enclosure(q):
    """Return rigorous lower and upper bounds on sqrt(q)."""
    denominator = 10**6
    f = isqrt(q.numerator * denominator**2 // q.denominator)
    low, high = Q(f, denominator), Q(f + 1, denominator)
    assert low**2 <= q < high**2
    return low, high

h = Q(707, 1000)
assert h*h < Q(1, 2)
for n, a_int, s_int, A_int, C_int, M_int, count in ROWS:
    a, s, A, C, M = (Q(v, 1000) for v in (a_int, s_int, A_int, C_int, M_int))
    m = n-1
    rho = Q(n, 2*(n+1))  # R squared
    R_lo, R_hi = root_enclosure(rho)
    ell = (m-3)/(a-1)
    assert 2 <= a <= Q(5, 2) and 1 <= ell < m-2
    x_sq = 1/(2+(a-2)**2)
    assert max(Q(0), (a-2)**2/(2+(a-2)**2), (2*ell-m+2)/(ell**2+m-1)) < A
    h_perp_hi = root_enclosure(1-h*h)[1]
    axis_cross_hi = root_enclosure(1-x_sq)[1]*h_perp_hi-h*root_enclosure(x_sq)[0]
    half_cross_hi = (h-(m-2-ell)*root_enclosure((1-h*h)/(m-1))[0])/root_enclosure(Q(m))[0]
    assert max(axis_cross_hi, half_cross_hi, Q(0)) < C
    assert 1-Q(1,m)-h*h > Q(9,25) and (1-Q(1,m))/2 > Q(9,25)
    assert max(1-2*h*h,h*(h+Q(1,m))/(m-2)) < M
    assert 0<rho-s*s<Q(1,4)
    B2=Q(n-1,2*n)
    b0_lo,b0_hi=(1-2*rho)/(2*R_hi),(1-2*rho)/(2*R_lo)
    assert min(B2,rho-s*s)>Q(4,25)
    assert 2*b0_lo-5*C*R_hi*s>0 and 2*s-5*C*R_hi*b0_hi>0
    F = 2*rho+2*s*b0_hi+2*C*root_enclosure(rho-s*s)[1]*root_enclosure(B2)[1]
    assert max(2*rho*(1+A),2*rho*(1+M),2*rho*(1+C),F)<1
    assert count==2**(m-1)+2*m+1
    print(f"n={n}: bound {count}; cross-distance margin > {float(1-F):.7f}")
