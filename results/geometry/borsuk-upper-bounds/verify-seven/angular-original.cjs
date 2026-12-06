
const lt=(a,b)=>a[0]*b[1]<b[0]*a[1], M=(a,b)=>[a[0]*b[0],a[1]*b[1]], A=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]], N=a=>[-a[0],a[1]], S=(a,b)=>A(a,N(b)), f=(p,q=1)=>[BigInt(p),BigInt(q)], sq=a=>M(a,a);
let n=0;const ck=(x,y,nm)=>{if(!lt(x,y))throw Error(nm);n++;};
const h=f(17,25), E1lo=f(36317,100000), E1hi=f(36319,100000), E2lo=f(30451,100000), E2hi=f(30453,100000), d1=f(1,10),Dlo=f(40824,100000),Dhi=f(40825,100000);
const e2=d=>M(f(1,4),S(S(f(1),sq(h)),d));
ck(sq(E1lo),e2(sq(d1)),'E1 lower');ck(e2(sq(d1)),sq(E1hi),'E1 upper');ck(sq(E2lo),e2(f(1,6)),'E2 lower');ck(e2(f(1,6)),sq(E2hi),'E2 upper');ck(sq(Dlo),f(1,6),'D lo');ck(f(1,6),sq(Dhi),'D hi');
const profile=(d,e,x,y)=>S(A(M(d,e),M(f(3),M(x,y))),M(h,A(x,y)));
ck(f(-89,1000),profile(d1,d1,E1lo,E1lo),'corner 1');ck(f(-82,1000),profile(d1,Dlo,E1lo,E2lo),'corner 2');ck(f(30,1000),profile(Dlo,Dlo,E2lo,E2lo),'corner 3');
ck(sq(f(725,1000)),S(S(f(1),sq(h)),sq(d1)),'signed slack .045');
ck(sq(f(448,1000)),f(1,4),'upper root sanity');ck(f(1,5),sq(f(448,1000)),'min tail');ck(M(f(448,1000),f(22,100)),f(1,10),'c1');ck(M(f(448,1000),f(1,10)),f(45,1000),'c2');
ck(sq(f(73,100)),f(54,100),'sqrt upper sanity');ck(S(S(f(1),sq(h)),sq(d1)),sq(f(73,100)),'axis root');
ck(A(f(1),M(f(5),sq(f(51,100)))),sq(f(152,100)),'g upper sqrt sanity');ck(sq(f(151,100)),A(f(1),M(f(5),sq(f(51,100)))),'g lower norm');
ck(f(28,39),f(718,1000),'T upper');ck(A(sq(f(718,1000)),M(f(3),sq(f(45,100)))),sq(f(106,100)),'small g');ck(A(sq(f(718,1000)),M(f(3),sq(f(51,100)))),sq(f(114,100)),'all g');ck(M(f(73,100),f(106,100)),A(h,d1),'X/Y low');ck(M(f(73,100),f(114,100)),A(A(h,M(d1,f(45,100))),f(14,100)),'X/Y high');ck(sq(f(14,10)),A(f(1),M(f(5),sq(f(45,100)))),'norm high g');
ck(A(sq(f(718,1000)),M(f(2),sq(f(51,100)))),f(104,100),'YY tail');ck(A(f(75,1000),f(35,3000)),d1,'Q tail');ck(f(175,1000),f(21,100),'P tail intercept enough');ck(sq(f(156,100)),A(f(1),sq(f(6,5))),'first y norm');ck(S(f(1),M(f(22,100),A(f(6,5),f(156,100)))),f(393,1000),'first T bound');
ck(A(f(1),M(f(2),sq(f(393,1000)))),sq(f(6,5)),'first odd YY');
ck(f(574592),f(585225),'Lassak mu');ck(f(1),sq(f(9,7)),'Lassak r sanity');
console.log(n+' exact rational inequalities PASS');

