#!/usr/bin/env python3
"""Exact quadratic-field checks for the unequal subdivision construction."""
from fractions import Fraction as Q
from itertools import combinations

def verify(k):
    w = k*(k+1)
    zero = (Q(0), Q(0))
    def add(a,b): return (a[0]+b[0],a[1]+b[1])
    def sub(a,b): return (a[0]-b[0],a[1]-b[1])
    def xy_prod(a,b):  # coordinates are a[0]*sqrt(k)+a[1]*sqrt(k+1)
        return (a[0]*b[0]*k+a[1]*b[1]*(k+1),a[0]*b[1]+a[1]*b[0])
    def sign(a,b,aa,bb):
        if not a: return (b>0)-(b<0)
        if not b or (a>0)==(b>0): return (a>0)-(a<0)
        return ((aa>bb)-(aa<bb))*((a>0)-(a<0))
    def z_sign(x):
        a,b = x
        return sign(a,b,a*a,b*b*w)
    def x_sign(x):
        a,b = x
        return sign(a,b,a*a*k,b*b*(k+1))
    def coord_abs(x):
        return x if x_sign(x)>=0 else (-x[0],-x[1])
    def det(a,b): return sub(xy_prod(a[0],b[1]),xy_prod(a[1],b[0]))
    def dot_sum(xs):
        a=zero
        for b in xs: a=add(a,b)
        return a
    corners = ((1,0),(0,1),(-1,0),(0,-1))
    edges=[]
    for j,m in enumerate((k,k+1,k,k+1)):
        x,y = corners[j]
        x1,y1 = corners[(j+1)%4]
        for i in range(m):
            u,v=Q((m-i)*x+i*x1,m),Q((m-i)*y+i*y1,m)
            low = bool(i and m==k)
            edges.append(((u,Q(0)),(v,Q(0))) if low else ((Q(0),u),(Q(0),v)))
    assert len(edges)==4*k+2
    pos = [(zero,zero)]
    for ex,ey in edges:
        px,py=pos[-1]
        pos.append((add(px,ex),add(py,ey)))
    assert pos.pop()==(zero,zero)
    total=(Q(2*(k-1)),Q(2*(k+2)))
    sums = [dot_sum(coord_abs(p[j]) for p in edges) for j in (0,1)]
    assert [add(z,z) for z in sums]==[total,total]
    for j in (0,1):
        wj=(Q(0),Q(0))
        for p,r in combinations(pos,2):
            z=coord_abs(sub(p[j],r[j]))
            if x_sign(sub(z,wj))>0: wj=z
        assert tuple(4*a for a in wj)==total
    dx = lambda a,b: (sub(a[0],b[0]),sub(a[1],b[1]))
    areas = [det(dx(b,a),dx(c,a)) for a,b,c in combinations(pos,3)]
    assert all(z_sign(sub(x,(Q(1),Q(0))))>=0 for x in areas)
    print(k, len(pos), len(areas), any(x==(Q(1),Q(0)) for x in areas))

if __name__=='__main__':
    for k in range(1,11): verify(k)

def verify_uniform(n):
    assert n>=16
    V=((1,0),(0,1),(-1,0),(0,-1))
    D=Q(4,n)
    ts=[i*D for i in range(n)]
    uv=[]
    for t in ts:
        j=t.numerator//t.denominator
        w=t-j
        uv.append(tuple((1-w)*u+w*v for u,v in zip(V[j],V[(j+1)%4])))
    det=lambda a,b:a[0]*b[1]-a[1]*b[0]
    sub=lambda a,b:(a[0]-b[0],a[1]-b[1])
    ad=lambda a,b:(a[0]+b[0],a[1]+b[1])
    mul=lambda a,s:(a[0]*s,a[1]*s)
    ell=[Q(1)]*n
    for i in range(n):
        t=ts[i-1] if i else ts[-1]-4
        q=det(uv[i-1],uv[i])
        if q<D:
            assert t.denominator!=1 and ts[i].denominator!=1
            ell[i]=1/(1-D/2)
        assert D-D*D/2<=q<=D
    w=tuple(sum(uv[i][j]*ell[i] for i in range(n)) for j in range(2))
    assert abs(w[0])+abs(w[1])<=12*D
    v=(-w[0],-w[1])
    inds=[round(Q(j,D))%n for j in range(4)]
    assert len(set(inds))==4
    for i,j in zip(inds,inds[1:]+inds[:1]):
        q=det(uv[i],uv[j]); assert q>=1-2*D>=Q(1,2)
        a,b=det(v,uv[j])/q,det(uv[i],v)/q
        if min(a,b)>=0:
            assert a+b<=48*D
            ell[i]+=a
            ell[j]+=b
            break
    else:
        raise AssertionError("axis cones do not cover vector")
    edges=[mul(d,s) for d,s in zip(uv,ell)]
    p=[(Q(0),Q(0))]
    for edge in edges: p.append(ad(p[-1],edge))
    assert p.pop()==p[0]
    span=max(max(pj)-min(pj) for pj in zip(*p))
    assert span<=Q(n,4)+28*D
    assert min(det(sub(b,a),sub(c,a)) for a,b,c in combinations(p,3))>=D

if __name__=='__main__':
    for n in range(16,36): verify_uniform(n)
    print("Exact rational closure, span and all triangle areas checked for n=16,…,35.")
