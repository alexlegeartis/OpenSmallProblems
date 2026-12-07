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
const zero=Z,one=O;
const abs=(X)=>[0n,[-X[0],X[1]].reduce((x,y)=>x>y?x:y)];
function log(X){
 const w=divide(minus(X,O),plus(X,O));gt(B(1,4),abs(w),"log series domain");
 const w2=times(w,w);let t=w,z=Z;
 for(let i=0;i<=27;i++){z=plus(z,divide(t,B(2*i+1)));t=times(t,w2);}
 return plus(times(B(2),z),[-1n,1n]); // uniform tail < 10^-34 for |w| <= 1/4, m=27
}
function exp(X){
 gt(B(1,1000),abs(X),"exp series domain");
 let t=O,z=O;
 for(let i=1;i<=12;i++){t=divide(times(t,X),B(i));z=plus(z,t);}
 return plus(z,[-1n,1n]); // tail < 10^-34 for |X| <= 10^-3, m=12
}
const d=B(415868,1000000),n=4096;
function setup(t){
 const N=plus(minus(O,d),times(d,t)),L=plus(plus(O,t),times(t,t));
 const v=divide(N,L),u=times(t,v),k=minus(minus(O,u),v),D=minus(v,d),c=plus(k,D);
 const E0=times(c,minus(d,k)),Ef=plus(times(k,minus(v,u)),times(D,minus(v,k)));
 const R0=divide(O,c),Y0=divide(d,E0),Rf=divide(minus(v,u),Ef),Yf=divide(v,Ef);
 const ellY=log(divide(Y0,Yf)),s=divide(ellY,k),G=minus(log(divide(Rf,R0)),times(D,s));
 return {N,L,v,u,k,D,c,E0,Ef,R0,Y0,Rf,Yf,ellY,s,G,t};
}
const lo=B(6737624841402n,10000000000000n),hi=B(6737624841405n,10000000000000n);
const L=setup(lo),U=setup(hi);gt(L.G,Z,"left sign");neg(U.G,"right sign");
const Q=setup([lo[0],hi[1]]),{N,L:LL,v,u,k,D,c,E0,Ef,R0,Y0,ellY,s,t}=Q;
gt(u,Z,"u>0");gt(v,u,"v>u");gt(d,v,"d>v");gt(minus(O,u),d,"d<1-u");gt(plus(u,v),d,"u+v>d");
gt(c,Z,"c>0");gt(v,c,"c<v");gt(E0,Z,"E0>0");gt(v,k,"distinctness");gt(s,Z,"positive time");gt(k,Z,"k>0");gt(plus(D,k),Z,"k+D>0");
const vp=divide(minus(times(d,LL),times(N,plus(O,times(B(2),t)))),times(LL,LL)),
      up=plus(v,times(t,vp)),kp=minus(Z,plus(up,vp)),Dp=vp,cp=plus(kp,Dp),
      E0p=minus(times(cp,minus(d,k)),times(c,kp)),
      Efp=plus(plus(times(kp,minus(v,u)),times(k,minus(vp,up))),plus(times(Dp,minus(v,k)),times(D,minus(vp,kp))));
const ellRp=minus(plus(divide(minus(vp,up),minus(v,u)),divide(cp,c)),divide(Efp,Ef));
const ellYp=minus(minus(divide(Efp,Ef),divide(E0p,E0)),divide(vp,v));
const sp=divide(minus(ellYp,times(s,kp)),k);
const Gp=minus(minus(ellRp,times(Dp,s)),times(D,sp));neg(Gp,"simple root derivative");
const h=divide(s,B(n)),a=exp(times(D,h)),b=exp(minus(Z,times(k,h)));
const Rn=times(R0,pow(a,n)),Yn=times(Y0,pow(b,n));
const RR=[Rn[0],R0[1]],YY=[Yn[0],Y0[1]];
const Den=(R,Y)=>minus(plus(times(k,R),times(D,Y)),O);
const DD=Den(RR,YY);neg(DD,"denominator negative over whole time interval");
const dd1=times(times(k,D),minus(RR,YY)),dd2=times(times(k,D),plus(times(D,RR),times(k,YY)));
const absDen=[-DD[1],-DD[0]];
const E2=times(abs(times(D,k)),plus(divide(times(B(2),pow(abs(dd1),2)),pow(absDen,3)),divide(abs(dd2),pow(absDen,2))));
let R=R0,Y=Y0,sum=divide(E0,B(2));
for(let j=1;j<=n;j++){R=times(R,a);Y=times(Y,b);const e=divide(times(D,k),Den(R,Y));gt(e,Z,"positive E");sum=plus(sum,j===n?divide(e,B(2)):e);}
const err=divide(times(pow(s,3),E2),B(12*n*n));
const integ=plus(times(h,sum),[-err[1],err[1]]);
const Sc=times(B(3),plus(minus(minus(O,c),d),integ));
gt(B(100000000,106330832),Sc,"strict continuum > 1.06330832");
console.log(JSON.stringify({tau:[fmt(lo[0]),fmt(hi[1])],Glo:L.G.map(fmt),Ghi:U.G.map(fmt),Gp:Gp.map(fmt),s:s.map(fmt),denominator:DD.map(fmt),E2:E2.map(fmt),trapezoidError:err.map(fmt),total:Sc.map(fmt),factor:divide(O,Sc).map(fmt)}));