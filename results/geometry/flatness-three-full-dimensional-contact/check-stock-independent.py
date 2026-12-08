from itertools import product, permutations, combinations
from math import gcd
from collections import Counter, defaultdict

def area_cross(a,b): return a[0]*b[1]-a[1]*b[0]
def dif(a,b): return tuple(x-y for x,y in zip(a,b))
def summ(a,b): return tuple(x+y for x,y in zip(a,b))
def oriented(a,b,c): return area_cross(dif(b,a),dif(c,a))
def sides(raw):
    pts=sorted(set(raw))
    if len(pts)<3:return []
    edge=[]
    for a,b in permutations(pts,2):
      side=[oriented(a,b,c) for c in pts]
      if min(side)==0 and max(side)>0 and all(not(side[i]==0 and c!=a and c!=b and sum((x-y)*(z-y) for x,y,z in zip(a,c,b))>0) for i,c in enumerate(pts)):
        # Keep only maximal segments on each supporting line.
        if all(side[i] or sum((ca)*(cb) for ca,cb in zip(dif(c,a),dif(c,b)))<=0 for i,c in enumerate(pts)):
          edge.append((a,b))
    return edge
def area2(raw):return sum(area_cross(a,b) for a,b in sides(raw))
def diffpoints(A):return {dif(x,y) for x,y in product(A,repeat=2)}
def valid(A,B):
  D=diffpoints(A)|diffpoints(B)
  edges=sides(D)
  if not edges or 46*46*sum(area_cross(a,b) for a,b in edges)>8*125*125:return False
  M=[(46*max(abs(x[i]) for x in D))//125 for i in range(2)]
  return not any((x or y) and all(oriented(tuple(46*c for c in a),tuple(46*c for c in b),(125*x,125*y))>=0 for a,b in edges)
                 for x in range(-M[0],M[0]+1) for y in range(-M[1],M[1]+1))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b):return sum(i*j for i,j in zip(a,b))
def flag(points):
  for pos in permutations(points,4):
    p,a,b,c=pos
    a,b,c=dif(a,p),dif(b,p),dif(c,p)
    x,y,z=cross(b,c),cross(c,a),cross(a,b)
    D=dot(a,x)
    if D:yield p,(a,b,c),D,(x,y,z)
def key(P):
  best=None
  for p,B,d,C in flag(P):
    if abs(d)==1:
      z=tuple(sorted(tuple(dot(dif(q,p),c)//d for c in C) for q in P))
      best=z if best is None else min(best,z)
  return best
def same(P,Q):
  p,_,d,(l,m,n)=next(flag(P))
  for q,(A,B,C),D,_ in flag(Q):
    if abs(d)==abs(D) and all((i*x+j*y+k*z)%d==0 for i,j,k in zip(A,B,C) for x,y,z in zip(l,m,n)):return True
  return False
S,T,Q=((0,0),(1,0)),((0,0),(1,0),(0,1)),((0,0),(1,0),(0,1),(1,1))
O=((0,0),)
v=[(x,y) for x in range(-14,15) for y in range(-14,15) if gcd(x,y)==1]
B=defaultdict(list)
def offer(label,A,L):
    if valid(A,L):
      P=tuple(x+(0,) for x in A)+tuple(x+(1,) for x in L)
      b=area2(A)+area2(L)+area2({summ(a,c) for a,c in product(A,L)})
      assert b%2==0
      B[label].append((P,b//2))
for ty,A in [('T',T),('Q',Q)]:
    offer(ty+'+P',A,O)
    for a in v:
      offer(ty+'+S',A,O+(a,))
      for b in v:
        if abs(area_cross(a,b))==1:
          offer(ty+'+T',A,O+(a,b))
          if ty=='Q':offer('Q+Q',A,O+(a,b,summ(a,b)))
for b in range(1,15):
    for a in range(b):
      if gcd(a,b)==1:offer('S+S',S,O+((a,b),))
counts=[[lbl,len(P),max(z[1] for z in P)] for lbl,P in B.items()]
print(counts)
expected=[['T+P',1,1],['T+S',120,14],['T+T',696,15],['Q+P',1,2],['Q+S',80,15],['Q+T',456,16],['Q+Q',296,17],['S+S',20,13]]
assert counts==expected
spanned=set();other=[]
for rows in B.values():
  for P,_ in rows:
    k=key(P)
    if k is not None:spanned.add(k)
    elif not any(same(P,Q) for Q in other):other.append(P)
print('Canonical classes',len(spanned),len(other))
assert (len(spanned),len(other))==(53,9)
