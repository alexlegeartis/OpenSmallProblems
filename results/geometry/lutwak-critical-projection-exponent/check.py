#!/usr/bin/env python3
"""Exact symbolic replay of the full projection-moment threshold. Requires SymPy."""
import sympy as s

n, j, m, k = s.symbols("n j m k", positive=True)
x, q, r = s.symbols("x q r")
A, B, C = q**2, -6*q/(n+4), 3/((n+2)*(n+4))
f = A*x**2+B*x+C
a, b = C-B*x-3*A*x**2, C+2*B+(12*A-3*B)*x-15*A*x**2

def eq(left, right):
    assert s.cancel(left-right) == 0, (left, right)

def choose(value, degree):
    if degree < 0:
        return 0
    return s.prod(value-u for u in range(degree))/s.factorial(degree)

def average(poly, var, num, den):
    # Exact x-moments or q-moments; sympify 1 to avoid Python float division.
    num, den = s.sympify(num), s.sympify(den)
    return s.factor(sum(c*s.prod((num+2*u)/(den+2*u) for u in range(d))
                        for (d,), c in s.Poly(poly, var).terms()))

def E(h):
    return average(h, q, j, n)

def curv_e(degree):
    if degree == 0:
        return 1
    return (choose(j-2, degree)*a**degree
            + choose(j-2, degree-1)*a**(degree-1)*b)

v = [None] + [average(curv_e(d)+f*curv_e(d-1), x, 1, j)
              for d in range(1, 4)]
eq(E(v[1]), 0)

S, T, z, u = s.symbols("S T z u")
S0, T0 = (m+2)*(k+2), m+k+4
D = (n+2)*(n+4)-S
norm2 = 24*(n-1)*(n+1)/(n*(n+2)**2*(n+4)**2*(n+6))
eq(average(f.subs(q,1)**2, x, 1, n), norm2)
Q_j = s.factor((E(v[2])-(r+1)*E(v[1]**2)/2)/j)
def difference(g):
    return g.subs(j,m)-g.subs(j,k)

rhs_quadratic = (3*(k-m)*norm2/(2*(n-1))
                 *(n+3-(r+1)/(n+1)*((n+2)*(n+4)/S0-1)))
eq(difference(Q_j), rhs_quadratic)
rc = (n+1)*(n+3)*S/D-1
eq(rhs_quadratic.subs(r,rc.subs(S,S0)),0)
print("quadratic formula and critical exponent: PASS", flush=True)

H = 7*n**2+45*n+74
D1 = (n+2)**3*(n+4)**4*(n+6)*(n+8)*(n+10)
U = (n-j)*(n-j+2)
B1 = 288*(j-2)*(j-1)*(n+1)*(n+3)*H/D1
B2 = -864*(j-1)*U*H/((j+2)*D1)
B3 = (-1728*U*((j**2-j*n)*(n**2-18*n-64)-8*n**3-28*n**2+8*n+64)
      /(n*(j+2)**2*D1))
for actual, closed in [(E(v[3])/j,B1),(E(v[1]*v[2])/j,B2),(E(v[1]**3)/j,B3)]:
    eq(actual,closed)

P = ((n-8)*T*S**3-(7*n**2+30*n+32)*T*S**2
     +(-n**4-n**3+46*n**2+184*n+192)*T*S
     +(6*n**4+84*n**3+432*n**2+960*n+768)*T
     +(-3*n**2+14*n+80)*S**3+(n**4+18*n**3+63*n**2+20*n-80)*S**2
     -(13*n**4+168*n**3+832*n**2+1872*n+1600)*S)
raw = (difference(B1)-(rc+1)*difference(B2)
       +(rc+1)*(rc+2)*difference(B3)/6)
cub_den = n*S*(n+2)*(n+4)**3*(n+6)*(n+8)*(n+10)*D**2
eq(raw.subs(S,S0),
   (288*(k-m)*(n+1)*(n+3)*P/cub_den).subs({S:S0,T:T0}))
eq(P.subs(n,S-2), S*(S-12)*(S+1)*(S+2)**2*(S-T+1))
print("cubic identity and critical dimension specialization: PASS", flush=True)

coef = s.Poly(P.subs(n,S-2+z),z)
for i in range(5):
    p_i=coef.nth(i)
    eq(s.diff(p_i,T,2),0)
    assert all(c > 0 for c in s.Poly(-s.diff(p_i,T).subs(S,20+u),u).all_coeffs())
    assert all(c > 0 for c in s.Poly(p_i.subs(T,S/4+4).subs(S,20+u),u).all_coeffs())
    assert all(c > 0 for c in s.Poly(p_i.subs({S:3*(u+7),T:u+10}),u).all_coeffs())

small = [-54*z*(z+2)*(z+8)*(z+10),
         -6*(z+12)*(7*z**3-67*z**2-3622*z-23120),
         -18*(z**4-125*z**3-6362*z**2-94416*z-456000)]
for kk,factor in enumerate(small,2):
    eq(coef.as_expr().subs({S:3*(kk+2),T:kk+5}),factor)
for poly, integer in [(small[1],30),(small[2],166)]:
    c=s.Poly(poly,z).all_coeffs()
    assert sum(bool(a*b < 0) for a,b in zip(c,c[1:]))==1 and all(c)
    assert poly.subs(z,integer)>0>poly.subs(z,integer+1)
print("ALL sign subfamilies: PASS (sole integer zero m=1,k=2,n=10)")
