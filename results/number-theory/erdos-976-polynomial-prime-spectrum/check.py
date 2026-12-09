"""Checks residue weights and two finite distinct-prime counting routes."""
from fractions import Fraction as Q
from math import gcd, isqrt

f = lambda m: m*m+m+2
assert gcd(f(0), f(1)) == 2 and all(f(m) % 2 == 0 for m in range(100))
for e, admissible, weight in [(1,{0,3},Q(1)), (2,{1,6},Q(1,2))]:
    p = 2
    M = p**(e+1)
    residues = {a for a in range(M) if f(a) % p**e == 0 and f(a) % M}
    assert residues == admissible
    assert Q(len(residues), M)/Q(p-1,p) == weight
    assert all((f(a+M*j)//p**e) % p for a in residues for j in range(120))

def prime(v):
    return v >= 2 and all(v % d for d in range(2,isqrt(v)+1))

N = 450
for t in (Q(1,6), Q(1,4), Q(1,8), Q(1,19)):
    threshold = t*N*N
    by_divisors = set()
    for m in range(1,N+1):
        v = f(m)
        for d in range(1,isqrt(v)+1):
            if not v%d:
                by_divisors.update(p for p in (d,v//d) if p >= threshold and prime(p))
    by_cofactors = set()
    for m in range(1,N+1):
        v = f(m)
        for c in range(2,int(Q(v)/threshold)+1,2):
            if v%c == 0 and prime(v//c):
                by_cofactors.add(v//c)
    assert by_divisors == by_cofactors
    print(t, len(by_divisors))
print("Local factors and two finite counting routes agree.")
