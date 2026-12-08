from fractions import Fraction as Q
from math import isqrt
S = 10**26
class I:
    def __init__(self,a,b=None): self.a,self.b=Q(a),Q(a if b is None else b)
    def __add__(x,y):
        y=iv(y); return I(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x): return I(-x.b,-x.a)
    def __sub__(x,y): return x+-iv(y)
    def __rsub__(x,y): return iv(y)+-x
    def __mul__(x,y):
        y=iv(y); z=[s*t for s in [x.a,x.b] for t in [y.a,y.b]]; return I(min(z),max(z))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=iv(y); assert y.a>0; return x*I(1/y.b,1/y.a)
    def sq(x): return I(0 if x.a<=0<=x.b else min(x.a*x.a,x.b*x.b),max(x.a*x.a,x.b*x.b))
    def root(x):
        assert x.a>=0
        def floorq(f):
            z=f*S*S; return isqrt(z.numerator//z.denominator)
        i,j = floorq(x.a), floorq(x.b)
        return I(Q(i,S),Q(j+(Q(j,S)**2!=x.b),S))
    def pos(x): return imax(x,0)
def iv(v): return v if isinstance(v,I) else I(v)
def imin(x,y): x,y=iv(x),iv(y); return I(min(x.a,y.a),min(x.b,y.b))
def imax(x,y): x,y=iv(x),iv(y); return I(max(x.a,y.a),max(x.b,y.b))
q=Q;c=q(569,2500); emax=q(39,100); xmax=q(3249,20000)
D=3*c*I(3).root(); Amax=I(3).root()*D.sq()/4; vd=D*D.sq()/(6*I(2).root())
h=lambda z:D.sq()*(3-2*z-z.sq()).root()/4
def validate(e,x):
    lo=e/(2+e)
    if lo.a>x.b or x.a>(e/2).b: return None
    u=I(max(0,((1-e)*(e/2-x).pos()).a,(e.sq()/4-(2+e).sq()*(x-lo).pos()/(4*(1-e))).a))
    p=I(max(0,min(e.a,(4*u/e).a))) if e.a>0 else I(0)
    r=1-D*((3-x)/8).root()
    s=2*(Amax+h(e)); m=1-e/6
    F=I(max(0,(6*u-e.sq()/3).a)); m3=m*m*m
    Vh=vd*imin(m3,m3-m*F/2+F*F.root()/(3*I(6).root())).root()
    Vl=vd*((1-e)*(1+e/2)).root()
    H=D/I(2).root()*(m-2*u/(3*(1+e/2))).root()
    edge=3*Vl*(1-H).sq()/(H*(1+H))
    J=Vh*e*e.sq()/(8*(1-e).sq())
    def G(v,w): return v*(r-3*Vh*w/v).pos().sq()
    a,b=2*h((e-p).pos()),2*h(e); w=imin((1+x)/(2*(1+p)),a/(a+b))
    return (r*s/3 + q(19,27)*r*imax(G(s,1),G(a,w)+G(b,1-w))/Amax + imax(edge/3,(edge-J)/2)).a > c
stack=[(I(0,emax),I(0,xmax),0)]; counts=[0,0,0]; dmax=0
while stack:
    e,x,d=stack.pop(); counts[0]+=1; dmax=max(dmax,d)
    y=validate(e,x)
    if y is None: counts[1]+=1; continue
    if y: counts[2]+=1; continue
    assert d<48
    if e.b-e.a>=x.b-x.a:
        t=(e.a+e.b)/2; stack.extend([(I(e.a,t),x,d+1),(I(t,e.b),x,d+1)])
    else:
        t=(x.a+x.b)/2; stack.extend([(e,I(x.a,t),d+1),(e,I(t,x.b),d+1)])
print("PASS; visited, empty, accepted, depth:",counts,dmax)
