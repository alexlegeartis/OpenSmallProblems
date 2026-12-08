from math import isqrt
P = 331914313984493
certs = [
    (4591, 11, {2:1, 3:3, 5:1, 17:1}),
    (68821, 14, {2:2, 3:1, 5:1, 31:1, 37:1}),
    (2242664283679, 3, {2:1, 3:1, 7:1, 13:2, 4591:1, 68821:1}),
    (P, 2, {2:2, 37:1, 2242664283679:1}),
]
primes = {n for n in range(2, 38)
          if all(n % j for j in range(2, isqrt(n)+1))}
for n, a, factors in certs:
    product = 1
    for q, e in factors.items():
        assert q in primes
        product *= q**e
    assert product == n-1 and pow(a, n-1, n) == 1
    assert all(pow(a, (n-1)//q, n) != 1 for q in factors)
    primes.add(n)
assert P in primes and P % 8 == 5
M, h = P*P, isqrt(P)
d, m, a = 1, 0, h
xm, x, ym, y = 0, 1, 1, 0
L = 0
while True:
    xm, x = x, (a*x+xm) % M
    ym, y = y, (a*y+ym) % M
    m = d*a-m
    w = P-m*m
    assert w > 0 and w % d == 0
    d = w//d
    a = (h+m)//d
    L += 1
    if (m, d) == (h, 1):
        assert a == 2*h
        break
    assert L < 5_000_000
assert L == 4453237  # odd
assert x == 24634175695078206642754831852
assert y == 28540459419470447329097039604
assert y == P*85987431746628 and 0 < y < M
assert (x*x - P*y*y) % M == M-1
print(L, x, y, y//P)
