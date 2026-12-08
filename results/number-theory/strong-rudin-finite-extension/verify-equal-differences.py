"""Exact regression checks for the equal-difference proof, not an abc test."""
from collections import defaultdict
from itertools import combinations, product
from math import gcd, isqrt, prod


def primary(n):
    ans = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            v = 1
            while n % p == 0:
                n //= p
                v *= p
            ans.append((p, v))
        p += 1
    if n > 1:
        ans.append((n, n))
    return ans


def check(q, gap, rows):
    P = [v for p, v in primary(q) if p != 2 or v >= 8]
    Q = prod(P)
    covered = set()
    for swaps in (0, 6, 1, 7):  # 000, 110, 001, 111, with fourth row fixed
        st = [
            (y-x, y+x) if i < 3 and swaps >> (2-i) & 1 else (y+x, y-x)
            for i, (_, x, y) in enumerate(rows)
        ]
        # Unit for an odd prime, valuation one when v is a retained 2-power.
        labels = [[s % 4 == 2 if v % 2 == 0 else gcd(s, v) == 1 for v in P]
                  for s,t in st]
        J, W = {}, {}
        for i, j in combinations(range(4), 2):
            s,t = st[i]
            r,u = st[j]
            dm, dp = s*u-t*r, s*r-t*u
            assert dm*dp == 4*q*q*gap*(rows[i][0]-rows[j][0])
            V = prod(v for v,a,b in zip(P,labels[i],labels[j]) if a == b)
            assert dm % V**2 == dp % (Q//V)**2 == 0
            J[i,j], W[i,j] = dm//V**2, V
            assert abs((dm//V**2)*(dp//(Q//V)**2)) == 4*(q//Q)**2*gap*abs(rows[i][0]-rows[j][0])
        pp = [((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2))]
        cof = [J[a]*J[b] for a,b in pp]
        ws = [W[a]*W[b] for a,b in pp]
        H = gcd(*ws)
        base = [isqrt(v//H) for v in ws]
        assert all(b*b*H == v for b,v in zip(base, ws))
        assert all(gcd(a,b) == 1 for a,b in combinations(base,2))
        val = [c*b**4 for c,b in zip(cof,base)]
        assert val[0] - val[1] + val[2] == 0
        covered.update(v for v in P if any(b % v == 0 for b in base))
    assert set(P) == covered


if __name__ == "__main__":
    count, bins = 0, set()
    N = 1300
    for q in list(range(1, 160)) + [162, 168, 192, 216, 240, 288, 320, 384, 432, 480, 576, 640, 768, 960, 1152]:
        first = 1
        roots = [(x*x-first)//q for x in range(1, isqrt(first+q*(N-1))+1) if (x*x-first)%q == 0]
        gaps = defaultdict(list)
        for i,j in combinations(roots,2):
            gaps[j-i].append((i,isqrt(first+q*i),isqrt(first+q*j)))
        for d,g in gaps.items():
            if len(g) >= 4:
                check(q,d,g[:4])
                count += 1
                bins.add((q & -q).bit_length()-1)
    assert min(count, len(bins)) > 4
    print(f"{count} arithmetic quartets checked; 2-adic exponents {sorted(bins)}.")
