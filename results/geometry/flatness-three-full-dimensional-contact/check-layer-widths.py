#!/usr/bin/env python3
"""Exact simultaneous two-layer width caps for selected 3D blocking profiles.
Usage: python3 check-layer-widths.py contact-shapes.json
Input is the checked 62-profile stock of the flatness(3) full-contact theorem.
Only integer and rational arithmetic.
"""
import hashlib
import itertools as it
import json
import math
from fractions import Fraction as Q
from pathlib import Path
import sys

digest = '79a06f80bdcae89dd82e6fc1a76423328160e4b5ff40fb9b3ead33ab21e3c1ea'
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scl(k,a): return tuple(k*x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def det(a,b,c): return dot(a,cross(b,c))
def width(u,B): return max(dot(u,p) for p in B)-min(dot(u,p) for p in B)
def egcd(a,b):
    if not b: return abs(a),(1 if a>=0 else -1),0
    g,x,y=egcd(b,a%b)
    return g,y,x-(a//b)*y
def lift(u):
    d,x,y=egcd(u[0],u[1])
    g,z,w=egcd(d,u[2])
    assert g==1
    r=(x*z,y*z,w)
    assert dot(u,r)==1
    return r

def split_views(P):
    p=P[0]
    a,b,c=next(v for v in it.combinations([sub(q,p) for q in P[1:]],3) if det(*v))
    d=det(a,b,c)
    n1,n2,n3=cross(b,c),cross(c,a),cross(a,b)
    for x in it.product((-1,0,1),repeat=3):
        if x==(0,0,0) or x<scl(-1,x): continue
        n=add(add(scl(x[0],n1),scl(x[1],n2)),scl(x[2],n3))
        if any(k%d for k in n): continue
        u=tuple(k//d for k in n)
        h=tuple(dot(u,q) for q in P)
        if max(h)-min(h)==1:
            assert math.gcd(*u)==1
            yield u,tuple(q for q,k in zip(P,h) if k==min(h)),tuple(q for q,k in zip(P,h) if k==max(h))

def square_cap(b,c):
    if not b or not c: return Q(1)
    return min(Q(1),Q(1,b)+Q(1,c))

def triangle_cap(b,c,d):
    b,c,d=sorted((b,c,d))
    # An empty triangle, square or segment in unimodular coordinates.
    assert d==b+c or (b,c,d)==(1,1,1)
    return square_cap(b,c)

def cap(A,B,u):
    if len(A)<2 or len(B)<2: return Q(1)
    if len(A)==2:
        v=sub(A[1],A[0])
        w=cross(u,lift(v))
        r=lift(u)
        d=det(v,w,r); assert d==1
        u0,u1=cross(w,r),cross(r,v)
        a0,b0=width(u0,B),width(u1,B)
        if b0<=1: return Q(1)
        # Complementary third contact can be p+k v±w. Slanted directions
        # always have the form u0+k u1, with adjacent k for the three widths.
        # For an omitted adjacent pair both |k| are >=K. Its two slanted
        # widths are >=K b0-a0 >= a0+b0. Its cap is thus at most the k=0 cap.
        K=a0+2
        assert K*b0-a0>=a0+b0
        b=[width(add(u0,scl(k,u1)),B) for k in range(-K,K+1)]
        triangular=max(triangle_cap(b0,c,d) for c,d in zip(b,b[1:]))
        split=max(Q(1,c) if c else Q(1) for c in b)
        return min(Q(1),max(triangular,split))
    r0=B[0]
    p,v,w=next((p,sub(a,p),sub(b,p)) for p,a,b in it.permutations(A,3)
               if abs(det(sub(a,p),sub(b,p),sub(r0,p)))==1
               and (len(A)==3 or sub(add(a,b),p) in A))
    r=sub(r0,p); d=det(v,w,r)
    u0,u1=scl(d,cross(w,r)),scl(d,cross(r,v))
    b,c=width(u0,B),width(u1,B)
    if len(A)==4: return square_cap(b,c)
    assert len(A)==3
    return triangle_cap(b,c,width(add(u0,u1),B))

def bound(P):
    out=[]
    for u,A,B in split_views(P):
        s,t=cap(A,B,u),cap(B,A,u)
        if s<1 and t<1:
            out.append((1+s/(1-s)+t/(1-t),u,(len(A),len(B)),s,t))
    return min(out) if out else None

def below(t):
    return t<=2 or (t-2)**2<2

def run(fn):
    source=Path(fn).read_bytes()
    assert hashlib.sha256(source).hexdigest()==digest
    stock=json.loads(source)
    assert {k:len(v) for k,v in stock.items()}=={'spanning':53,'nonspanning':9}
    eliminated={}
    seven=Q(23,7); eleven=Q(31,11); twentyseven=Q(53,27)
    G=[{'spanning':(8,15,30,32,43,52),'nonspanning':(7,)},
       {'spanning':(16,18,31,41,46),'nonspanning':(8,)},
       {'spanning':(20,25,42,47,48),'nonspanning':(9,)}]
    expected={(group,i):h for h,row in zip((seven,eleven,twentyseven),G)
              for group,inds in row.items() for i in inds}
    for group,shapes in stock.items():
        for i,data in enumerate(shapes,1):
            P=tuple(map(tuple,data))
            h=bound(P)
            if h is not None and below(h[0]):
                if len(P)==5:
                    assert all(det(sub(b,a),sub(c,a),sub(d,a)) for a,b,c,d in it.combinations(P,4))
                eliminated[group,i]=h[0]
                print(group,i,'vertices',len(P),'height',h[0],'primitive normal',h[1],
                      'layers',h[2],'caps',h[3],h[4])
    assert eliminated==expected, (eliminated,expected)
    assert len(eliminated)==19
    print('PASS: 19 excluded contact profiles; 43 remain, including the separate square witness if needed.')

if __name__=='__main__':
    run(sys.argv[1])

