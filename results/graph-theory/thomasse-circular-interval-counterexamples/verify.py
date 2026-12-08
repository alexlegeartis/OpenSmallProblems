#!/usr/bin/env python3
"""Independent finite audit; the all-orders proof is in note.tex."""
from itertools import product

def check(k):
    n = 3*k+2
    s = set(range(1, k)) | {k+1}
    plus2 = {(a+b) % n for a,b in product(s, repeat=2)}
    assert 0 not in s | plus2
    assert not any((-a) % n in plus2 for a in s)
    gaps = set(range(1,n)) - s - {(-a) % n for a in s}
    assert gaps <= plus2
    assert k in gaps
    def kind(x,y):
        return int((y-x) % n in s) - int((x-y) % n in s)
    # Smallest module containing a pair, by iterative distinguishing vertices.
    for d in range(1,n//2+1):
        M = {0,d}
        while len(M) < n:
            extension = {x for x in range(n) if x not in M and
                         len({kind(x,y) for y in M}) > 1}
            if not extension:
                raise AssertionError((k,d,M))
            M |= extension

for k in range(3,65):
    check(k)
print("PASS: k=3,...,64, including all pair closures.")

