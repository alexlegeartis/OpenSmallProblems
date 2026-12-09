#!/usr/bin/env python3
"""Finite checks for the local-factor average and factorial window identity."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod
from random import Random

def local_average(p, slopes):
    r=len(slopes)
    numer=0
    for b in product(range(p),repeat=r):
        numer += sum(all((a*t+i)%p for a,i in zip(slopes,b)) for t in range(p))
    return Q(numer,p**(r+1))/Q((p-1)**r,p**r)

shapes=[(1,), (1, 2), (12,6,4), (12,4,3,2)]
for p in [2,3,5,7,11]:
    for slopes in shapes:
        assert local_average(p,slopes)==1
print("20 exact residue averages, including primes dividing leading coefficients.")

def sieve(n):
    z=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if z[p]==p:
            for m in range(p*p,n+1,p):
                z[m]=min(z[m],p)
    return z
N=6000
sp=sieve(N)
pr=[p for p in range(2,N+1) if sp[p]==p]
def vl(n,p):
    s=0
    while n:
        n//=p; s+=n
    return s
def fact(m):
    out={}
    while m>1:
        p=sp[m]
        out[p]=out.get(p,0)+1
        m//=p
    return out

rng=Random(420)
for _ in range(100):
    n=rng.randint(250,N-20)
    h=rng.randint(1,20)
    exact=prod(Q(vl(n+h,p)+1,vl(n,p)+1) for p in pr if p<=n+h)
    large=Q(1)
    rem=Q(1)
    for m in range(n+1,n+h+1):
        for p,e in fact(m).items():
            term=1+Q(e,vl(m-1,p)+1)
            if p*p>m:
                assert term==1+Q(1,m//p)
                large*=term
            else:
                rem*=term
    assert exact==large*rem and rem>=1
print("100 exact window decompositions.")
