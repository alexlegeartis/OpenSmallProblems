"""Exact geometric and exponent checks for the proof's local inputs."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import prod

# Six-point example from https://computoergosum.com/en/principia/erdos-827-n4.html.
P = ((1,0),(-1,0),(1,1),(-1,-1),(2,3),(-2,-3))
def det(A,B,C):
    return (B[0]-A[0])*(C[1]-A[1])-(B[1]-A[1])*(C[0]-A[0])
def r2(tri):
    A,B,C = (P[i] for i in tri)
    d=det(A,B,C)
    assert d
    return Q(prod((a-c)**2+(b-e)**2 for (a,b),(c,e) in combinations((A,B,C),2)),4*d*d)
T = list(combinations(range(len(P)),3))
assert all(len({r2(t) for t in combinations(indices,3)})>1
           for indices in combinations(range(len(P)),4))
radius={t:r2(t) for t in T}
counts=Counter((pair,r) for t,r in radius.items() for pair in combinations(t,2))
assert max(counts.values())<=2
bad=Counter(len(set(t+u)) for t,u in combinations(T,2) if radius[t]==radius[u])
assert bad[6]>0
p=Q(-79,100); m=1+p
assert all(e<m for e in [3+4*p,4+5*p,*[10-j+(12-j)*p for j in range(2,6)],
                         *[4*l+5*l*p for l in (3,4)]])
assert 5+6*p-m==Q(1,20)
print("Exact radius classes, common-pair degrees and thinning exponents verified.",dict(bad))
