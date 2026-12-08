#!/usr/bin/env python3
"""Exact finite residual replay for the primitive Jesmanowicz abc(2) proof."""
from math import gcd, isqrt, prod

# Browkin (2008), p. 104, Table 1. Each factorization lists (prime, exponent).
TABLE = (
    (((2, 1),), ((3, 10), (109, 1)), ((23, 5),)),
    (((11, 2),), ((3, 2), (5, 6), (7, 3)), ((2, 21), (23, 1))),
    (((19, 1), (1307, 1)), ((7, 1), (29, 2), (31, 8)), ((2, 8), (3, 22), (5, 4))),
    (((283, 1),), ((5, 11), (13, 2)), ((2, 8), (3, 8), (17, 3))),
    ((), ((2, 1), (3, 7)), ((5, 4), (7, 1))),
    (((7, 3),), ((3, 10),), ((2, 11), (29, 1))),
    (((7, 2), (41, 2), (311, 3)), ((11, 16), (13, 2), (79, 1)), ((2, 1), (3, 3), (5, 23), (953, 1))),
    (((5, 3),), ((2, 9), (3, 17), (13, 2)), ((11, 5), (17, 1), (31, 3), (137, 1))),
    (((13, 1), (19, 6)), ((2, 30), (5, 1)), ((3, 13), (11, 2), (31, 1))),
    (((3, 18), (23, 1), (2269, 1)), ((17, 3), (29, 1), (31, 8)), ((2, 10), (5, 2), (7, 15))),
    (((13, 10), (37, 2)), ((3, 7), (19, 5), (71, 4), (223, 1)), ((2, 26), (5, 12), (1873, 1))),
    (((239, 1),), ((5, 8), (17, 3)), ((2, 10), (37, 4))),
)


def is_prime(n):
    return n > 1 and all(n % p for p in range(2, 1 + isqrt(n)))


def verify_table():
    for i, fs in enumerate(TABLE, start=1):
        ps = [p for factorization in fs for p, _ in factorization]
        assert len(set(ps)) == len(ps) and all(is_prime(p) for p in ps), i
        a, b, c = (prod(p**e for p, e in factorization) for factorization in fs)
        r = prod(ps)
        assert a + b == c and gcd(a, b) == 1, i
        assert c**4 < r**7, i
        assert (c**1000 > r**1627) if i == 1 else (c**1000 < r**1627), i
    print(f"Browkin Table 1: {len(TABLE)} exact factorizations, all qualities below 7/4")

CUTOFF = 2**17
SMALL_MAX = 160


def divisors(k):
    for d in range(1, isqrt(k) + 1):
        if k % d == 0:
            yield d
            if d*d != k:
                yield k//d


def eligible(m, n):
    return 0 < n < m and (m+n) % 2 == 1 and gcd(m, n) == 1


def triple(m, n):
    return m*m - n*n, 2*m*n, m*m + n*n


def no_solution(m, n, x, y):
    a, b, c = triple(m, n)
    assert a**x + b**y != c**5, (a, b, c, x, y, 5)


def verify():
    assert SMALL_MAX**7 > CUTOFF**3
    assert 27**7 < 2**34
    assert 2700**7 < 2**80
    assert 5*17**4 < 7*16**4
    small = []
    count = 0
    for m in range(2, 1 + isqrt(15)):
        for n in range(1,m):
            if not eligible(m,n) or m*m+n*n >= 17:
                continue
            a,b,c = triple(m,n)
            for z in range(1,6):
                for x in range(1,2*z):
                    for y in range(1,2*z):
                        count += 1
                        if a**x+b**y == c**z:
                            small.append((a,b,c,x,y,z))
    assert count == 330 and small == [(3,4,5,2,2,2),(5,12,13,2,2,2)]
    even7 = set()
    for n in range(1, SMALL_MAX):
        f = 4*n**4
        for d in divisors(f - 1):
            m = d+n
            if m >= CUTOFF or (f+1) % (m+n) or not eligible(m,n) or n**7 >= m**3:
                continue
            even7.add((m,n))
            for h in (1,2):
                no_solution(m,n,h,7)
    assert sorted(even7) == [(4,1),(11,2),(22,3),(37,4),(56,5),(79,6),(106,7),(137,8),(172,9)]
    odd7 = set()
    for d in range(1, SMALL_MAX, 2):
        f = d**4
        for m in divisors(f+1):
            n = m-d
            if not eligible(m,n) or m+n >= CUTOFF or (f-1) % n or d**7 >= (m+n)**3:
                continue
            odd7.add((m,n))
            for h in (1,2):
                no_solution(m,n,7,h)
    assert odd7 == {(2,1)}
    count8 = 0
    for m in range(2, 81):
        for n in range(1,m):
            if eligible(m,n) and n**4 < m:
                count8 += 1
                no_solution(m,n,1,8)
    assert count8 == 72
    print("330 small exponent cases: only the two trivial solutions")
    print("z=5, t=7: 9 even-leg and 1 odd-leg pairs x both h=1,2: no solution")
    print("z=5, t=8: 72 even-leg pairs: no solution")


def verify_extension():
    counts = [0, 0]
    for m in range(2,5):
        for n in range(1,m):
            if not eligible(m,n) or m*m+n*n >= 17:
                continue
            a,b,c = triple(m,n)
            for i,z in enumerate((6,7)):
                for x in range(1,2*z):
                    for y in range(1,2*z):
                        assert a**x + b**y != c**z
                        counts[i] += 1
    assert counts == [242,338]
    print("z=6 and z=7, c<17: 242 and 338 exact comparisons, no solution")


if __name__ == "__main__":
    verify_table()
    verify()
    verify_extension()

