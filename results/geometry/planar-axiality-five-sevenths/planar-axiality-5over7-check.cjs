// Exact, standalone certificate for the two-variable Case 3 of planar axiality >= 5/7.
// Usage: node planar-axiality-5over7-check.cjs
// Every interval endpoint is an integer multiple of 10^(-12). The only nonexact-looking
// operations (division and square root) are rounded outwards with BigInt. No floating
// arithmetic is used by an acceptance decision. Number occurs only in diagnostics.
// Prune types: 1 = insufficient possible total cap area; 2 = insufficient bottom cap;
//              3 = impossible t interval; 4 = insufficient left-lower cap;
//              5 = one explicit perpendicular-axis overlap defeats the trial bound.

"use strict";
const Q=10n**12n, floor=(a,b)=>{if(b<0n){a=-a;b=-b}const q=a/b;return a<0n&&a%b!==0n?q-1n:q}, ceil=(a,b)=>-floor(-a,b);
const min=(...v)=>v.reduce((a,b)=>a<b?a:b),max=(...v)=>v.reduce((a,b)=>a>b?a:b);
const point=(x)=>[x,x], cn=(a,b=1)=>[floor(BigInt(a)*Q,BigInt(b)),ceil(BigInt(a)*Q,BigInt(b))];
const add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-b,-a], sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>{const v=[a*c,a*d,b*c,b*d];return [floor(min(...v),Q),ceil(max(...v),Q)]};
const div=([a,b],[c,d])=>{if(c<=0n)throw Error("nonpositive denominator");const v=[[a,c],[a,d],[b,c],[b,d]];return [min(...v.map(([x,y])=>floor(x*Q,y))),max(...v.map(([x,y])=>ceil(x*Q,y)))]};
const times=(a,k)=>mul(a,cn(k)), half=(a)=>div(a,cn(2));
const sqrrootfloor=(n)=>{if(n<0n)throw Error("sqrt");let a=0n,b=2n*Q+1n;while(b-a>1n){const m=(a+b)/2n;if(m*m<=n)a=m;else b=m}return a;};
const sqrt=([a,b])=>{const p=sqrrootfloor(a*Q),q=sqrrootfloor(b*Q);return [p,q*q===b*Q?q:q+1n]};
const C0=cn(0),C1=cn(1),C2=cn(2),C3=cn(3),C4=cn(4),C6=cn(6);
const target=cn(5,7), base=sub(times(sqrt(C2),3),C4);
const tmin=sub(div(C1,target),C1), Emin=sub(div(C6,target),cn(8));
const amp=mul(target,cn(3,2)), fall=sub(C1,amp), coeff=sub(C2,times(target,3));
const cap=(S,z)=>div(sub(C1,z),add(sub(C1,z),mul(S,z)));
function capD(S,z){return mul(S,cap(S,z))}
function capW(S,z){return div(add(add(sub(C2,S),capD(S,z)),z),C6)}
function triangleK(S){const b1=div(times(sub(C2,S),2),sub(C4,S)), b2=div(C2,add(C1,sqrt(sub(C2,S)))), b3=div(C2,sub(C3,S));
return max(base[0],sub(mul(cn(3,2),point(max(b3[0],min(b1[0],b2[0])))),C1)[0]);}
function pc(a,b){ // integral of the positive part of the affine interpolant, for two exact endpoint grid points.
 if(a<=0n&&b<=0n)return C0;if(a>=0n&&b>=0n)return half(point(a+b));
 const x=max(a,b);return div(mul(point(x),point(x)),times(point(x-min(a,b)),2));}
function pplus(a,b){return [pc(a[0],b[0])[0],pc(a[1],b[1])[1]];}
function ov(w0,w1,d0,d1){return sub(sub(sub(add(pplus(sub(w0,d0),sub(w1,d1)),pplus(add(w0,d0),add(w1,d1))),half(add(w0,w1))),pplus(d0,d1)),pplus(neg(d0),neg(d1)));}
function geo(S,z,al,c){ // Exact enclosure of normalized Q overlap across x=c.
 const u=sub(C1,al),w0=sub(C2,mul(sub(C1,S),al)),w1=sub(C3,S);
 const d0=sub(sub(sub(C1,S),al),times(c,2)), d1=sub(sub(C2,S),times(c,2));
 const a=mul(add(C1,al),ov(w0,w1,d0,d1));
 const be=sub(sub(C2,S),div(C1,z));const b=mul(add(z,u),ov(C0,add(C1,div(u,z)),sub(sub(C1,mul(sub(C2,S),z)),times(c,2)),sub(mul(be,u),times(c,2))));
 return div(add(a,b),C3);
}
function test(S,z){
 const SL=point(S[0]),SH=point(S[1]),zL=point(z[0]),zH=point(z[1]),k=point(triangleK(S));
 const alpha=[cap(SH,zH)[0],cap(SL,zL)[1]], Du=point(capD(SH,zL)[1]), Wu=point(capW(SL,zH)[1]);
 if(Wu[0]<tmin[0])return 1;
 if(z[1]<add(Emin,sub(SL,Du))[0])return 2;
 const gap=point(max(0n,sub(add(SL,C1),add(times(Du,2),zH))[0]));
 const dual=div(sub(sub(sub(times(target,5),C3),k),div(gap,C3)),sub(C4,times(target,5)));
 const tmax=point(min(cn(2,3)[1],dual[1],sub(div(Wu,sub(C1,target)),C1)[1]));
 if(tmax[0]<tmin[0])return 3;
 const dmin=times(add(mul(fall,add(C1,tmax)),half(k)),6);
 if(Du[0]<dmin[0])return 4;
 const lossUpper=sub(times(Wu,2),mul(coeff,add(C1,tmax)))[1];
 for(const c of [cn(1,4),cn(7,32),cn(9,32),cn(3,16),cn(5,16)])
  if(geo(S,z,alpha,c)[0]>lossUpper)return 5;
 return 0;
}
function replay(){
 // d>13/1000 in sixfold units whenever lambda <= 5/7, since t<=2/3 and k>=3sqrt(2)-4.
 // Actual z >= Emin > 39/100 follows from W=t-m and a+d<=1/3.
 const d0=times(add(mul(fall,cn(5,3)),half(base)),6);
 if(d0[0]<=cn(13,1000)[1]||Emin[0]<=cn(39,100)[1])throw Error("initial box");
 const boxes=[[[cn(13,1000)[0],Q],[cn(39,100)[0],Q],0]], count=[0,0,0,0,0,0];
 let visits=0,depth=0;
 while(boxes.length){
  const [S,z,d]=boxes.pop();if(++visits>1000000)throw Error("unfinished");depth=Math.max(depth,d);
  const k=test(S,z);if(k){++count[k];continue;}
  if(d>=64)throw Error(JSON.stringify({visits,depth,S:S.map(Number),z:z.map(Number),count}));
  const r=S[1]-S[0]>=z[1]-z[0],I=r?S:z,mid=(I[0]+I[1])/2n;
  const L=[I[0],mid],H=[mid,I[1]];
  if(r)boxes.push([L,z,d+1],[H,z,d+1]);else boxes.push([S,L,d+1],[S,H,d+1]);
 }
 const leaves=count.reduce((a,b)=>a+b,0);
 if(visits!==2*leaves-1)throw Error("coverage accounting");
 return {visits,depth,count,leaves};
}

const result = replay();
console.log(JSON.stringify(result));

