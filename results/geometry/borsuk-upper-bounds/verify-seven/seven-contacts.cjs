/* Borsuk 7D: exact numerical core of the seven-contact theorem. Run with Node. */
const F=(a,b=1)=>[BigInt(a),BigInt(b)];
const add=(x,y)=>[x[0]*y[1]+y[0]*x[1],x[1]*y[1]];
const neg=x=>[-x[0],x[1]];
const sub=(x,y)=>add(x,neg(y));
const mul=(x,y)=>[x[0]*y[0],x[1]*y[1]];
const div=(x,y)=>{if(y[0]<=0)throw Error('nonpositive divisor');return[x[0]*y[1],x[1]*y[0]]};
const sq=x=>mul(x,x);
const lt=(x,y)=>x[0]*y[1]<y[0]*x[1];
const C=x=>{if(!x)throw Error('failed check '+n);++n};
let n=0;
const one=F(1),two=F(2),zero=F(0),T=F(39,100),U=F(227,500),R2=F(3,7),r0=F(651,1000);
const b=F(109109,1000000), B=F(645498,1000000), ST=F(525806,1000000), SU=F(471652,1000000);
const mu=F(17,200), gamma=F(17,250), eps=F(1,100000), target=F(143,200);
const ell=F(381,2500), lo=F(571,5000), ratio=F(98,125), bstar=F(549,10000);
C(lt(sub(one,mul(two,sq(r0))),ell));
C(lt(sq(lo),mul(ell,sub(one,mul(F(6),ell)))));
C(lt(F(1,84),sq(b))); C(lt(F(5,12),sq(B)));
C(lt(sub(R2,sq(T)),sq(ST))); C(lt(sub(R2,sq(U)),sq(SU)));
C(lt(add(add(mul(two,R2),mul(two,mul(T,b))),mul(two,mul(mu,mul(B,ST)))),sub(one,eps)));
C(lt(add(add(mul(two,R2),mul(two,mul(U,b))),mul(two,mul(gamma,mul(B,SU)))),one));
C(lt(add(sub(mul(two,R2),mul(two,mul(T,U))),mul(two,mul(ST,SU))),one));
C(lt(mul(two,mul(sub(R2,sq(T)),add(one,sub(mul(two,sq(target)),one)))),one));
C(lt(mul(two,mul(R2,add(one,mu))),one));
C(lt(mul(two,mul(R2,add(one,gamma))),one));
C(lt(sub(div(one,mul(two,r0)),r0),F(1171,10000)));
C(lt(add(sq(F(1171,10000)),sq(F(549,10000))),sq(F(647,5000))));
C(lt(F(405,1000),sq(F(637,1000))));
C(lt(add(add(F(405,1000),R2),mul(two,mul(F(637,1000),F(647,5000)))),sub(one,eps)));
C(lt(sq(F(445,1000)),sub(F(405,1000),sq(U))));
C(lt(div(U,mul(two,mul(r0,F(445,1000)))),ratio));
C(lt(add(mul(mu,B),div(eps,mul(two,F(445,1000)))),bstar));
C(lt(F(5,4),sq(F(111804,100000))));
C(lt(sq(F(699,1000)),sub(one,sq(target))));
C(lt(sub(mul(F(111804,100000),target),F(699,1000)),mul(F(3,2),gamma)));
// Mixed bounds: monotonicity of the opposite-height distance through the rim.
C(lt(div(mul(mul(mu,B),U),F(466,1000)),F(109,1000)));
C(lt(sq(F(466,1000)),sub(sq(r0),sq(U))));
C(lt(sq(F(109,1000)),F(1,84)));
C(lt(sq(F(64,100)),sub(sq(r0),sq(F(1171,10000)))));
C(lt(R2,sq(F(655,1000))));
C(lt(div(mul(mul(mu,F(655,1000)),F(1171,10000)),F(64,100)),F(1,50)));
C(lt(add(add(mul(two,R2),mul(mul(two,F(1,50)),F(1171,10000))),mul(two,mul(mu,R2))),one));
C(lt(mul(mul(two,U),add(one,div(one,mul(two,sq(r0))))),mul(F(4),r0)));
// P_H contractivity certificate over q=lambda_min, q in [0.1142,1/7].
for(let a=571;a<715;++a){
 const ql=F(a,5000),qh=F(a+1,5000);
 const A=div(add(div(F(5),ql),one),F(6));
 const V=mul(ratio,sub(F(1,6),div(sub(F(1,6),ell),qh)));
 const g=sub(two,div(ell,ql));
 C(lt(zero,V)); C(lt(zero,g));
 for(const u of [zero,bstar])for(const delta of [zero,add(mul(A,u),V)])for(const j of [0,1,2]){
  const z=[zero,add(neg(u),delta),neg(u),neg(u),neg(u),neg(u),neg(u)];
  if(j)z[j]=sub(z[j],V); // no deficit, at slack index, or away from it
  const zz=sub(z.map(sq).reduce(add,zero),div(sq(z.reduce(add,zero)),F(7)));
  C(lt(mul(two,zz),mul(sq(target),g)));
 }
}
console.log(n+' exact rational checks passed');

