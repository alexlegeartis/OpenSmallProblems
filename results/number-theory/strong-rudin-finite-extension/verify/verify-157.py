"""Replay the 2-isogeny local exclusions for the forced quartet at N=157."""
from math import isqrt

def signed_squarefree(primes):
    out = [1]
    for p in primes:
        assert p > 1 and all(p % d for d in range(2, isqrt(p) + 1))
        out += [p*d for d in out]
    return out + [-d for d in out]

def surviving_classes(a, b, primes, moduli):
    remaining = abs(b)
    for p in primes:
        assert remaining % p == 0
        while remaining % p == 0:
            remaining //= p
    assert remaining == 1
    classes = []
    for d in signed_squarefree(primes):
        if d < 0 and a <= 0 and b > 0:  # Every term is nonpositive over R.
            continue
        e = b // d
        for m in moduli:
            sq = {j*j % m for j in range(m)}
            # At least one of U,V is a unit at these prime-power moduli.
            if not any((d+a*x+e*x*x) % m in sq or
                       (e+a*x+d*x*x) % m in sq for x in sq):
                break
        else:
            classes.append(d)
    return sorted(classes)

a, b = 1+155**2, 155**2
assert surviving_classes(a,b,(5,31),(13,)) == [-155,-1,1,155]
assert surviving_classes(-2*a,a*a-4*b,(2,3,7,11,13),
                         (5,9,49,64,1024)) == [1]
hits = [j for j in range(157) if isqrt(24*j+1)**2 == 24*j+1]
assert len(hits) == 21 and hits[-1] == 155
print("Both descent bounds passed; Q(157;24,1)=21.")
