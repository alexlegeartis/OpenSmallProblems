"""Independent exact checks for the Funk coefficient and the 3D witness."""
from fractions import Fraction as F
from math import comb, prod

P6 = {0:F(-5,16), 2:F(105,16), 4:F(-315,16), 6:F(231,16)}

# On an equator, u_3 = sqrt(1-v_3**2) cos(theta).
# E[cos(theta)**(2j)] = binom(2j,j)/4**j.
FUNKP6 = {}
for power,c in P6.items():
    j = power//2
    for a in range(j+1):
        FUNKP6[2*a] = FUNKP6.get(2*a,0)+c*F(comb(2*j,j),4**j)*comb(j,a)*(-1)**a
assert FUNKP6 == {i:F(-5,16)*v for i,v in P6.items()}
assert sum(c*d*F(2,i+j+1) for i,c in P6.items() for j,d in P6.items()) == F(2,13)


def eigen(m,k):
    return F((-1)**k*prod(range(1,2*k,2)),prod(m+2*j for j in range(k)))


def q(m,k):
    ell = 2*k
    L = ell*(ell+m-1)
    lam = eigen(m,k)
    return F(L,2)+m*(L-m)*lam+(m*lam)**2


assert q(2,3) == F(-231,64)
assert q(2,3)*F(4,13) == F(-231,208)
assert 2*abs(eigen(2,5)) == F(126,256) < F(1,2)
for m in range(2,50):
    assert q(m,0) == q(m,1) == 0
    assert [k for k in range(2,50) if q(m,k)<=0] == ([3] if m==2 else [])
    if m>=3:
        assert m*abs(eigen(m,3)) <= F(3,7)
print("Exact Funk identity, norm of P6, and Hessian coefficients verified.")
