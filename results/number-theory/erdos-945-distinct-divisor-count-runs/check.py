#!/usr/bin/env python3
"""Exact finite checks for odd-part tags; the asymptotic is proved in the note."""
from math import isqrt, prod

def factor(n):
    f = {}
    p = 2
    while p <= isqrt(n):
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        f[n] = 1
    return f

def odd(n):
    return n // (n & -n)

def crt(rules):
    a, m = 0, 1
    for r, b in rules:
        a += m * ((r-a) * pow(m, -1, b) % b)
        m *= b
    assert 0 <= a < m and all(a % b == r % b for r,b in rules)
    return a,m

def verify(wanted, markers, n, expected):
    # A small cutoff for fast examples.  The final factorization checks
    # squarefreeness directly rather than invoking the asymptotic sieve.
    k, W = len(wanted), 5 if all(p > 5 for _,p,_ in markers) else 3
    rules = []
    for p in range(2, W+1):
        if factor(p) == {p:1}:
            m = p
            while m <= k:
                m *= p
            rules.append((0,m))
    for i,p,q in markers:
        assert p > W and p > k and factor(p) == {p:1}
        assert factor(q) == {q:1} and q % 2 == 1
        rules.append((p**(q-1)-i,p**q))
    a,m = crt(rules)
    assert n % m == a and 0 <= n//m < 100*k*k*m
    values = []
    for i in range(1,k+1):
        f = factor(n+i)
        assert prod(p**e for p,e in f.items()) == n+i
        assert {p:e for p,e in f.items() if p <= W} == factor(i)
        forced = {p:q-1 for j,p,q in markers if j == i}
        assert all(f.get(p) == e for p,e in forced.items())
        assert all(e == 1 for p,e in f.items() if p > W and p not in forced)
        values.append(prod(e+1 for e in f.values()))
    assert values == expected and list(map(odd,values)) == wanted
    assert len(set(wanted)) == k
    print(n, values)

verify([1,3,5], [(2,5,3),(3,7,5)], 21011148, [4,48,20])
verify([5,1,3], [(1,5,5),(3,7,3)], 9825624, [20,8,12])
verify([3,5,1], [(1,5,3),(2,7,5)], 73533024, [12,20,4])

# Compare the partition count with an independent product enumeration.
S = 37
parts = [p for p in range(3,S+1,2) if factor(p) == {p:1}]
dp = [1]+[0]*S
for p in parts:
    for s in range(p,S+1):
        dp[s] += dp[s-p]

def products(s, j):
    if s == 0:
        yield 1
    for i in range(j,len(parts)):
        p = parts[i]
        if p > s:
            break
        for r in products(s-p,i):
            yield p*r

for s in range(S+1):
    seq = list(products(s,0))
    assert len(seq) == len(set(seq)) == dp[s]
print("Odd-prime product dictionary checked through weight", S)
