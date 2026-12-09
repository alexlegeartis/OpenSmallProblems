"""Independent finite-field check of the local extension probabilities."""
from itertools import product
from math import comb

def check(q, lam, d):
    k = len(lam)
    coeffs = [c for c in product(range(q), repeat=k)
              if sum(x*l**d for x,l in zip(c,lam))%q == 0
              and (d != 2 or any(c))]
    good_vandermonde = special = degenerate = calls = 0
    fixed_c = [0 for c in coeffs]
    for x in product(range(q), repeat=k):
        mu = [l*y%q for l,y in zip(lam,x)]
        nz = 0
        for n,c in enumerate(coeffs):
            polynomial = [sum(ci*comb(d,j)*li**(d-j)*mi**j
                              for ci,li,mi in zip(c,lam,mu))%q for j in range(d+1)]
            for g in range(q):
                b = polynomial[:-1]+[(polynomial[-1]+g)%q]
                calls += 1
                if not any(b):
                    nz += 1
                    fixed_c[n] += 1
                    continue
                roots = sum(sum(coef*a**(d-j) for j,coef in enumerate(b))%q==0 for a in range(q))
                roots += b[0] == 0  # the point [1:0]
                assert roots <= d
        if d==3 and len(set(x)) >= d:
            assert nz * q**(d-1) == len(coeffs)
            good_vandermonde += 1
        elif d==3:
            special += 1
        degenerate += nz
    if d == 2:
        assert set(fixed_c) == {q**(k-1)}
        assert calls == degenerate*q*q
    else:
        assert special <= q**2 * 2**k
    print(f'q={q}, k={k}, degree={d}: {calls} forms, {degenerate} zero, {good_vandermonde} full-rank ratio tuples')

for q,lam in [(5,(1,2,3)),(7,(2,3,5))]:
    for d in (2,3):
        check(q,lam,d)
