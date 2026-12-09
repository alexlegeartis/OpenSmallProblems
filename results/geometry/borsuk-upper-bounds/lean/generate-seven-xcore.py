"""Recreate the kernel-checked BorsukSevenXCoreData.lean certificate."""
from math import isqrt
from pathlib import Path
import sys

D,H,T=100000,67200,850000000
root=(8500,40825,8500,44722)*2
def bounds(t):
    a,b,c,d=t
    u=min(H,isqrt(D*D-a*a-4*c*c)+1)
    L=isqrt(max(0,D*D-b*b-u*u-3*d*d))
    return u,L,max(L,c)-u
vars=['a','e','b','f']

def q(a): return f'({a}/100000)'
def data(Z):
    return '⟨'+','.join(q(a) for a in bounds(Z))+'⟩'
def gen(Z):
    a0,a1,e0,e1,b0,b1,f0,f1=Z
    _,_,J=bounds(Z[:4]); _,_,K=bounds(Z[4:])
    if a0*b0+min(x*y+y*J+x*K for x in (e0,e1) for y in (f0,f1))>=-T:
        return f'(.leaf {data(Z[:4])} {data(Z[4:])})'
    i=2*max(range(4),key=lambda i:Z[2*i+1]-Z[2*i])
    lo,hi=Z[i:i+2];m=(lo+hi)//2
    assert lo<m<hi
    Z1=Z[:i+1]+(m,)+Z[i+2:]
    Z2=Z[:i]+(m,)+Z[i+1:]
    return f'(.split .{vars[i//2]} {q(m)}\n{gen(Z1)}\n{gen(Z2)})'
s='''import BorsukSevenXCoreTree
namespace OSP.Borsuk
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def rootCoreBounds : CoreBounds :=
  ⟨⟨8500/100000,40825/100000⟩,⟨8500/100000,44722/100000⟩,
   ⟨8500/100000,40825/100000⟩,⟨8500/100000,44722/100000⟩⟩

def xCoreTree : CoreTree :=
'''+gen(root)+'''

theorem xCoreTree_valid : verifyCore rootCoreBounds xCoreTree=true := by
  decide +kernel

theorem certified_xcore_pair {a b e f u v r s : ℝ} (hX : XCoreScalar a e u v) (hY : XCoreScalar b f r s)
    (ha0 : 8500/100000 ≤ a) (ha1 : a ≤ 40825/100000) (hb0 : 8500/100000 ≤ b) (hb1 : b ≤ 40825/100000)
    (he0 : 8500/100000 ≤ e) (he1 : e ≤ 44722/100000) (hf0 : 8500/100000 ≤ f) (hf1 : f ≤ 44722/100000) :
    -(17/200:ℝ) ≤ a*b+e*f+f*(v-u)+e*(s-r) := by
  apply verifyCore_sound hX hY rootCoreBounds xCoreTree _ xCoreTree_valid
  unfold CoreBounds.holds CoreSegment.holds rootCoreBounds
  norm_num at *
  exact ⟨⟨ha0,ha1⟩,⟨he0,he1⟩,⟨hb0,hb1⟩,⟨hf0,hf1⟩⟩

#print axioms certified_xcore_pair
end OSP.Borsuk
'''
sys.stdout.write(s)
