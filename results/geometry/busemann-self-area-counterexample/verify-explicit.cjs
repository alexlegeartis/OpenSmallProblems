'use strict';
// Rational interval certificate for the radial unit ball
// rho(z)=(405-105 z^2+315 z^4-231 z^6)/400, z in [-1,1].
const assert = require('node:assert/strict');
const D=1n<<50n, N=1024n;
function floor(x,y){return x>=0n?x/y:-((-x+y-1n)/y);}
function ceil(x,y){return -floor(-x,y);}
const min=(...z)=>z.reduce((x,y)=>x<y?x:y);
const max=(...z)=>z.reduce((x,y)=>x>y?x:y);
const abs=x=>x<0n?-x:x;
const rat=(x,y=1n)=>[floor(x*D,y),ceil(x*D,y)];
const ia=([a,b],[c,d])=>[a+c,b+d], inn=([a,b])=>[-b,-a];
const im=([a,b],[c,d])=>{const p=[a*c,a*d,b*c,b*d];return [floor(min(...p),D),ceil(max(...p),D)];};
const ir=([a,b])=>{assert(a>0n,'nonpositive reciprocal interval');return [floor(D*D,b),ceil(D*D,a)];};
const zero=rat(0n),one=rat(1n);
const cs=a=>[a,zero,zero];
const it=(x,y)=>x.map((a,i)=>ia(a,y[i]));
const neg=x=>x.map(inn), sub=(x,y)=>it(x,neg(y));
const prod=(x,y)=>[im(x[0],y[0]),ia(im(x[0],y[1]),im(x[1],y[0])),
  ia(ia(im(x[0],y[2]),im(x[1],y[1])),im(x[2],y[0]))];
function rec(x){
 const a=ir(x[0]),b=inn(im(x[1],im(a,a))),c=inn(im(a,ia(im(x[1],b),im(x[2],a))));
 return [a,b,c];
}
const quo=(x,y)=>prod(x,rec(y)), sq=x=>prod(x,x);
const poly=(co,z)=>co.reduceRight((v,c)=>it(cs(c),prod(z,v)),cs(zero));
const R=[405n,-105n,315n,-231n];
const coeff=R.map(x=>rat(x,400n));
const coeff1=[-210n,1260n,-1386n].map(x=>rat(x,400n));
const coeff2=[-210n,3780n,-6930n].map(x=>rat(x,400n));
const tol=Array(7).fill(0n); 
for(let i=0;i<4;i++)for(let j=0;j<4;j++)tol[i+j]+=R[i]*R[j];
function binom(n,k){let s=1n;for(let i=1n;i<=k;i++)s=s*(n-i+1n)/i;return s;}
const tco=tol.map((a,i)=>rat(a*binom(2n*BigInt(i),BigInt(i)),160000n*(4n**BigInt(i))));
function values(zInterval) {
 const z=[zInterval,one,zero], z2=sq(z), om=sub(cs(one),z2);
 const r=poly(coeff,z2), rp=prod(z,poly(coeff1,z2)), rpp=poly(coeff2,z2);
 const G=prod(om,sq(rp)), r2=sq(r), U=it(r2,G);
 const V=it(r,prod(z,rp)), W=prod(om,sq(V));
 const den=poly(tco,quo(W,U));
 const num=it(r2,prod(cs(rat(1n,2n)),G));
 const trans=prod(r,V);
 const mer=sub(it(r2,prod(cs(rat(2n)),G)),prod(r,sub(prod(om,rpp),prod(z,rp))));
 return {r,trans,mer,den,F:quo(num,den)};
}
let pointSum=0n,errorSum=0n,rLo=D,transLo=10n*D,merLo=10n*D,denLo=10n*D;
for(let i=0n;i<N;i++){
 const a=values([rat(i,N)[0],rat(i+1n,N)[1]]);
 const b=values(rat(2n*i+1n,2n*N));
 rLo=min(rLo,a.r[0][0]);transLo=min(transLo,a.trans[0][0]);merLo=min(merLo,a.mer[0][0]);denLo=min(denLo,a.den[0][0]);
 assert(a.r[0][0]>0n&&a.trans[0][0]>0n&&a.mer[0][0]>0n);
 pointSum+=b.F[0][1];errorSum+=max(abs(a.F[2][0]),abs(a.F[2][1]));
}
const num=12n*N*N*pointSum+errorSum, den=12n*N*N*N*D;
assert(num*10000n<9997n*den);
console.log(JSON.stringify({grid:N.toString(),D:D.toString(),rLo:rLo.toString(),transLo:transLo.toString(),
 merLo:merLo.toString(),sectionDenLo:denLo.toString(),upperNumerator:num.toString(),upperDenominator:den.toString(),
 upper:Number(num)/Number(den)}));
