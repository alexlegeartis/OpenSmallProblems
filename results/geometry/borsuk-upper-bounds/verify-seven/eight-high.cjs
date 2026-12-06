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
const one=F(1),zero=F(0),two=F(2),mu=F(17,200),eps=F(1,100000);
const R2=F(7,16),r0=F(411,625),U=F(4331,10000),ell=F(1081,8000),qmin=F(171,2000),ratio=F(177,250),bstar=F(557,10000);
const bcap=F(103,1000),B=F(654655,1000000),lowerS=F(466,1000);
C(lt(sub(one,mul(two,sq(r0))),ell));
C(lt(sq(qmin),mul(ell,sub(one,mul(F(7),ell)))));
C(lt(sub(R2,F(1,4)),sq(U)));
C(lt(sub(div(one,mul(two,r0)),r0),bcap));
C(lt(F(3,7),sq(B)));
C(lt(add(sq(bcap),sq(bstar)),sq(F(118,1000))));
C(lt(F(405,1000),sq(F(637,1000))));
C(lt(add(add(F(405,1000),R2),mul(two,mul(F(637,1000),F(118,1000)))),sub(one,eps)));
C(lt(sq(lowerS),sub(F(405,1000),sq(U))));
C(lt(div(U,mul(two,mul(r0,lowerS))),ratio));
C(lt(add(mul(mu,B),div(eps,mul(two,lowerS))),bstar));
C(lt(mul(two,mul(R2,add(one,mu))),one));
C(lt(sq(F(649,1000)),sub(sq(r0),sq(bcap))));
C(lt(R2,sq(F(662,1000))));
C(lt(div(mul(mul(mu,F(662,1000)),bcap),F(649,1000)),F(1,50)));
C(lt(add(add(mul(two,R2),mul(mul(two,F(1,50)),bcap)),mul(two,mul(mu,R2))),one));
const min=(a,b)=>lt(a,b)?a:b,max=(a,b)=>lt(a,b)?b:a;
// q in [171/2000,.125], p in [.125,ell]. Steps 1/5000, with exact ends.
let boxes=0;for(let i=0;i<198;++i){
 const ql=add(qmin,F(i,5000)),qh=min(F(1,8),add(ql,F(1,5000)));
 if(!lt(ql,F(1,8)))continue;
 for(let j=625;j<=675;++j){
  const ph=min(ell,F(j+1,5000)),pl=max(F(j,5000),div(sub(one,qh),F(7)));
  if(lt(ph,pl))continue;
  const q2=max(ql,sub(sub(one,qh),mul(F(6),ph)));
  if(lt(ell,q2))continue;
  const A=div(sub(one,pl),ql),V=mul(ratio,div(sub(ell,pl),ql));
  const spec=mul(div(sub(ell,ql),ql),div(sub(ell,q2),q2));
  ++boxes;
  for(const u of [zero,bstar])for(const delta of [zero,add(mul(A,u),V)])for(const k of [0,1,2]){
    const z=[zero,add(neg(u),delta),neg(u),neg(u),neg(u),neg(u),neg(u),neg(u)];
    if(k)z[k]=sub(z[k],V);
    const zz=sub(z.map(sq).reduce(add,zero),div(sq(z.reduce(add,zero)),F(8)));
    const residual=sub(one,mul(two,zz));
    C(lt(zero,residual)); C(lt(spec,sq(residual)));
  }
 }
}
console.log(boxes+' boxes; '+n+' exact rational checks passed');
