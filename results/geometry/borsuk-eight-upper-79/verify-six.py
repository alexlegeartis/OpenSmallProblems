"""Exact rational diameter-bound checks for Theorem 3 (dimension six)."""
from fractions import Fraction as Q
from math import isqrt

def sqrt_bounds(x):
    d = 10**8
    k = isqrt(x.numerator*d*d//x.denominator)
    low, high = Q(k,d), Q(k+1,d)
    assert low**2 <= x < high**2
    return low, high

q, t, T, U, h, d = Q(547,500), Q(73,200), Q(53,125), Q(3,5), Q(7,10), Q(81,250)
A, C, rho = Q(897,10000), Q(77,1000), Q(3,7)
ell = 2/q
assert 1<q<2 and 1<ell<3
assert 0<t<T<U and U*U<rho
assert all(v<=q*q for v in (1,1+(q-1)**2,1+(q-1)**2/2,1+3*(q-1)**2))
assert max((q*q-1)/(q*q+1),(2*ell-3)/(ell*ell+4))<A
assert h*h<Q(1,2) and 4*d*d<1-h*h
assert h-q*sqrt_bounds(1-h*h)[1]+C*sqrt_bounds(1+q*q)[0]>0
assert (2-ell)*d+sqrt_bounds(1-h*h-3*d*d)[0]-h+C*sqrt_bounds(ell*ell+4)[0]>0
assert 2*h/sqrt_bounds(Q(5))[0]<Q(2,3) and 1/sqrt_bounds(Q(5))[0]<Q(2,3)
assert 1-2*h*h<Q(2,3)
Rlo,Rhi=sqrt_bounds(rho)
Blo,Bhi=sqrt_bounds(Q(5,12))
b0lo,b0hi=1/(14*Rhi),1/(14*Rlo)
def s(z):
    return sqrt_bounds(rho-z*z)

bounds={}
for V,mu,kind in ((t,A,'low/low'),(T,C,'low/middle')):
    assert b0lo>mu*V*Bhi/s(V)[0] and V>mu*b0hi*s(V)[1]/Blo
    bounds[kind]=max(2*rho*(1+mu),2*rho+2*V*b0hi+2*mu*s(V)[1]*Bhi)
bounds['original: low/upper']=2*rho+2*U*b0hi
bounds['original: above t']=2*(1+Q(2,3))*(rho-t*t)
bounds['extra: middle/middle']=2*(2-6*d*d)*(rho-t*t)
bounds['extra: middle/odd upper']=2*rho-2*T*t+2*sqrt_bounds(1-3*d*d)[1]*s(T)[1]*s(t)[1]
bounds['extra: middle/top']=2*rho-2*U*t+2*s(U)[1]*s(t)[1]
bounds['extra: above T']=4*(rho-T*T)
limits = [Q(99975,100000),Q(9994,10000),Q(99,100),Q(985,1000),Q(81,100),Q(997,1000),Q(705,1000),Q(996,1000)]
for (kind,value),limit in zip(bounds.items(),limits):
    assert value<limit<1, (kind, value, limit)
    print(f'{kind}: squared diameter < {float(limit):g}')
assert len(bounds)==len(limits)==8
