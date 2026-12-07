#!/usr/bin/env python3
"""Exact finite certificate for Ordowski -> Pomerance; no external dependencies."""
from math import isqrt

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

row = {
     3: (7, 13, 19, 31, 37, 43, 61, 67, 73),
     5: (11, 31, 41, 61, 71, 101, 131, 151, 181),
     7: (29, 43, 71, 113, 127, 197, 211, 239, 281),
    11: (23, 67, 89, 199, 331, 353, 397, 419, 463),
    13: (53, 79, 131, 157, 313, 443, 521, 547, 599),
    17: (103, 137, 239, 307, 409, 443, 613, 647, 919),
    19: (191, 229),
    23: (47, 139),
}
Q23 = tuple(q for q in range(3, 24) if prime(q))
Q17 = tuple(q for q in range(3, 18) if prime(q))
assert set(row) == set(Q23)
checks = 0
for q in Q23:
    for e in (3,):
        vals = row[q][:e - 1]
        assert len(vals) == e - 1 and len(set(vals)) == e - 1
        assert all(prime(p) and p % q == 1 and p < q**e for p in vals)
        checks += 1
for q in Q17:
    for e in range(4, 11):
        vals = row[q][:e - 1]
        assert len(vals) == e - 1 and len(set(vals)) == e - 1
        assert all(prime(p) and p % q == 1 and p < q**e for p in vals)
        checks += 1
assert checks == 50
assert 2**17 > 19**4
assert 3**9 > 140**2 and 3**3 < 2**5
print("PASS: 50 exact (q,e) residual cases and integer analytic anchors.")
