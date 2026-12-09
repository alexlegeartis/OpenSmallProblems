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

# For compatible offsets, the affine-form determinant is exactly the
# offset difference times Q/(k*l). Check positive and negative differences.
from math import lcm
checks=0
for k,l in [(2,3),(3,6),(4,7),(9,6)]:
    M=lcm(k,l)
    for a in range(M):
        hist=[h for h in range(1,16) if (a+h)%k==0]
        aux=[h for h in range(1,23) if (a+h)%l==0]
        for v in hist:
            for w in aux:
                if v==w: continue
                u,z=M//k,M//l
                B,C=(a+v)//k,(a+w)//l
                assert u*C-z*B==Q(M*(w-v),k*l)
                checks+=1
print(checks,"affine determinant checks with mixed moduli.")

# Independent finite verification of the bounded-average divisor expansion.
# Here G(d)^M expands to products of ((1+C/p)^M-1) over squarefree divisors.
for J in [30,60,120]:
    for M in [2,5,9]:
        C=3
        brute=sum(prod((1+Q(C,p))**M for p in fact(d)) for d in range(1,J+1))
        rhs=Q(0)
        for d in range(1,J+1):
            fp=fact(d)
            if all(e==1 for e in fp.values()):
                rhs+=(J//d)*prod((1+Q(C,p))**M-1 for p in fp)
        assert brute==rhs
print("9 exact divisor-expansion checks for the mixed sieve average.")
