"""Exact squared-distance lists in Q(zeta_N), using integer polynomial division."""
from functools import cache
from math import lcm

def divide(a, b):
    a = list(a)
    q = [0] * (len(a)-len(b)+1)
    for j in range(len(q)-1,-1,-1):
        q[j] = a[j+len(b)-1]
        for i,x in enumerate(b):
            a[j+i] -= q[j]*x
    return tuple(q), tuple(a[:len(b)-1])

@cache
def phi(n):
    f = (-1,)+(0,)*(n-1)+(1,)
    for d in range(1,n):
        if n%d == 0:
            f,r = divide(f,phi(d))
            assert not any(r)
    return f

def check(N, levels):
    scale = lcm(*(den for _,_,den,_,_ in levels))
    polys = []
    for i,(z,r,d,m,s) in enumerate(levels):
        assert z*z+r*r == d*d and N%m == 0
        for j,(w,u,e,k,t) in enumerate(levels[i:], i):
            C = 2*(scale**2-z*w*(scale//d)*(scale//e))
            A = r*u*(scale//d)*(scale//e)
            order = lcm(m,k)
            scores = set()
            for step in range(int(i==j), order):
                a = [0]*N
                zeta = (s-t+step*N//order)%N
                a[0] = C
                a[zeta] -= A
                a[-zeta%N] -= A
                scores.add(divide(a,phi(N))[1])
            assert len(scores) >= (m//2 if i==j else (order+1)//2)
            polys.append(((C,A), scores))
    g = len({a for a,_ in polys})
    all_distances = set().union(*(s for _,s in polys))
    largest_overlap = max((len(s&t) for i,(a,s) in enumerate(polys)
                        for b,t in polys[:i] if a!=b), default=0)
    assert largest_overlap<=44
    return len(all_distances), g, largest_overlap

assert check(120, [(0,1,1,4,1),(3,4,5,6,5),(-3,4,5,8,13),(5,12,13,10,17),(8,15,17,12,22)]) == (217,13,0)
for s, expected in [(0,31),(1,45),(3,30),(6,31)]:
    assert check(180, [(3,4,5,30,0),(-3,4,5,30,s)]) == (expected,2,0)
assert check(22, [(0,1,1,11,0),(3,4,5,11,2),(-3,4,5,11,3),(5,12,13,11,4),
                  (-5,12,13,11,10),(8,15,17,11,19)]) == (104,15,0)
print("Exact mixed-order, phase, and rational-latitude examples passed.")
