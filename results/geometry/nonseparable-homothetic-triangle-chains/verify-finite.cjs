"use strict";
const assert=require("node:assert/strict");
const S=10n**34n;
const fd=(x,y)=>{if(y<0n){x=-x;y=-y} if(!y)throw Error("zero divisor");let q=x/y;return x%y<0n?q-1n:q;};
const cd=(x,y)=>-fd(-x,y);
const B=(a,b=1n)=>[fd(BigInt(a)*S,BigInt(b)),cd(BigInt(a)*S,BigInt(b))];
const plus=(X,Y)=>[X[0]+Y[0],X[1]+Y[1]];
const minus=(X,Y)=>[X[0]-Y[1],X[1]-Y[0]];
const times=(X,Y)=>{const a=X.flatMap(x=>Y.map(y=>x*y)); return [fd(a.reduce((x,y)=>x<y?x:y),S),cd(a.reduce((x,y)=>x>y?x:y),S)];};
const divide=(X,Y)=>{assert(Y[1]<0n||Y[0]>0n,"bad divisor");const a=X.flatMap(x=>Y.map(y=>fd(S*x,y))),b=X.flatMap(x=>Y.map(y=>cd(S*x,y)));return [a.reduce((x,y)=>x<y?x:y),b.reduce((x,y)=>x>y?x:y)];};
const pow=(X,n)=>{let Y=B(1);while(n>0){if(n%2)Y=times(Y,X);n=Math.floor(n/2);if(n)X=times(X,X);}return Y;};
const fmt=(x)=>{let m=x<0n?"-":"";if(x<0n)x=-x;return m+(x/S).toString()+"."+(x%S).toString().padStart(34,"0")};
const strict=(cond,label)=>assert(cond,label);
const gt=(X,Y,label)=>strict(X[0]>Y[1],label);
const neg=(X,label)=>strict(X[1]<0n,label);
const O=B(1),Z=B(0);
const m=3000,d=B(415868,1000000),tau=B(673753,1000000);
const v=divide(plus(minus(O,d),times(d,tau)),plus(plus(O,tau),times(tau,tau)));
const u=times(tau,v),k=minus(minus(O,u),v),D=minus(v,d);
const Ef=plus(times(k,minus(v,u)),times(D,minus(v,k)));
const run=(s,full)=>{
 const h=divide(s,B(m)),a=plus(O,times(D,h)),b=minus(O,times(k,h));
 const A=pow(a,m),beta=pow(b,m),E0=times(divide(times(d,Ef),v),beta);
 const c=divide(minus(times(d,plus(k,D)),E0),k);
 const G=minus(times(minus(v,c),A),times(times(d,minus(O,tau)),beta));
 let total;
 if(full){
  gt(h,Z,"h>0");gt(b,Z,"h<1/k");gt(a,Z,"step X positive");
  gt(u,Z,"u>0");gt(v,u,"v>u");gt(d,v,"d>v");gt(minus(O,u),d,"d<1-u");gt(plus(u,v),d,"u+v>d");
  gt(c,Z,"c>0");gt(v,c,"c<v");gt(minus(O,u),plus(c,d),"A0>0");
  gt(times(d,plus(k,D)),times(k,c),"E0>0");gt(v,k,"distinctness k<v");
  let R=divide(minus(v,c),E0),Y=divide(d,E0),sum=Z;
  for(let i=0;i<m;i++){
   R=times(R,a);Y=times(Y,b);
   const E=divide(times(D,k),minus(plus(times(k,R),times(D,Y)),O));
   gt(E,Z,"E positive "+i);
   sum=plus(sum,times(h,E));
  }
  total=times(B(3),plus(minus(minus(O,c),d),sum));
 }
 return {G,c,total};
};
const low=B(111356316356n,100000000000n), high=B(111356316358n,100000000000n);
const L=run(low,false),H=run(high,false);
strict((L.G[0]>0n&&H.G[1]<0n)||(L.G[1]<0n&&H.G[0]>0n),"endpoint sign change");
const enclosure=run([low[0],high[1]],true);
gt(B(100000000,106330361),enclosure.total,"strict factor >1.06330361");
gt(B(235141779,250000000),enclosure.total,"strict improvement vs 303-family source");
console.log(JSON.stringify({m,N:3*(m+1),Glo:L.G.map(fmt),Ghi:H.G.map(fmt),c:enclosure.c.map(fmt),S:enclosure.total.map(fmt),factor:divide(O,enclosure.total).map(fmt)}));