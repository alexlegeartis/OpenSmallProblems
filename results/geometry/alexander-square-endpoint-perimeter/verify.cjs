'use strict';
// Integer enclosures: every reported lower bound is rounded down.
const Q=10n**24n,N=300n;
const ck=(b,m)=>{if(!b)throw Error(m)};
const divUp=(a,b)=>{ck(a>=0n&&b>0n,"positive ceil");return(a+b-1n)/b;};
function floorSqrt(x){
 ck(x>=0n,"sqrt");
 let a=0n,b=1n;
 while(b*b<=x)b*=2n;
 while(b-a>1n){let c=(a+b)/2n;if(c*c<=x)a=c;else b=c;}
 return a;
}
function asin(x) {
 ck(x>=0n&&x<Q,"scaled argument in [0,1)");
 let num=x,den=1n,b=1n,d=1n,lo=0n,hi=0n;
 for(let j=0n;j<N;j++){
  const p=b*num,q=d*(2n*j+1n)*den;
  lo+=p/q;hi+=divUp(p,q);
  num*=x*x;den*=Q*Q;b*=2n*j+1n;d*=2n*j+2n;
 }
 // Remaining arcsin coefficients are positive and <=1. num/den = Q*(x/Q)^(2N+1).
 hi+=divUp(num*Q*Q,den*(Q*Q-x*x));
 return [lo,hi];
}
const H=asin(Q/2n),PI=[6n*H[0],6n*H[1]];
const scaled=(a,b=1)=>Q*BigInt(a)/BigInt(b);
function cBounds(k){const c=floorSqrt(Q*Q-k*k);return[c,c+1n];}
function Dlo(r,k) {
 const pRlo=floorSqrt(r*r/2n),cHi=cBounds(k)[1],cRHi=divUp(r*cHi,Q);
 const T=asin(pRlo)[0]*8n - divUp(r*(PI[1]+2n*asin(k)[1]),Q) - 2n*asin(cRHi)[1];
 return T;
}
const a=Dlo(scaled(9,10),scaled(2,5)),b=Dlo(scaled(99,100),scaled(9,20));
ck(a>scaled(1,100),".4 at R=.9 arbitrary cardinality");
ck(b>scaled(8,100000),".45 at R=.99 arbitrary cardinality");
const r2=floorSqrt(2n*Q*Q); // r2 is a scaled lower bound for sqrt(2).
const k0=scaled(29,100),c0=cBounds(k0)[1];
ck(4n*r2>PI[1]+2n*asin(k0)[1]+2n*c0,".29 all-R cap slope");
function nearUnit(k){
 const [cLo,cHi]=cBounds(k),A=asin(k);
 return [PI[0]+2n*A[0]+(2n*cLo*Q)/k,PI[1]+2n*A[1]+divUp(2n*cHi*Q,k)];
}
ck(nearUnit(scaled(4550,10000))[0]>8n*Q&&nearUnit(scaled(4551,10000))[1]<8n*Q,
   "method near-unit threshold lies in (.4550,.4551)");
// Simple rational checks for the one-inner finite cap, k=.4.
const cLo=scaled(916,1000),cHi=scaled(917,1000),dHi=scaled(476,1000);
const k1=scaled(2,5);
ck(cBounds(k1)[0]>cLo&&cBounds(k1)[1]<cHi,"c at k=.4");
const e=scaled(496,1000);
ck(PI[1]+2n*asin(k1)[1]<8n*e,"(pi+2asin k)/8<.496");
const sh=e-e**3n/(6n*Q*Q)+divUp(e**5n,120n*Q**4n);
ck(sh<dHi,"sin(L/8)<.476");
ck(4n*r2>2n*cHi+8n*dHi,"initial slope positive");
ck(cLo**3n*(cLo*cLo-Q*Q/2n)>2n*dHi**3n*Q*Q,"curvature-ratio derivative sign");
console.log("PASS .29 all-R, .40 / .90, .45 / .99, and .40 single-site at all R");
console.log("Scaled lower margins D(.9,.4), D(.99,.45): ",String(a),String(b));
