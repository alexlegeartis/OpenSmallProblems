"use strict";
// Deterministic continuum certificate for 449/200; node triangle-bm-check.cjs.
// The optional argument is the target scaled by 1,000,000 (never infer success from a truncated run).
// Coordinate box endpoints are integers scaled by S. Centers are half-integral.
// Determinants have at most denominator 4 and magnitude < 2^44,
// so their Number operations are all exact. BigInt replays every accepted rescue.
// The Number filter for rescue only avoids redundant work; it certifies nothing.

const S=2**20;
const T=[[0,0],[0,0],[S,0],[0,0],[0,S],[0,0]], cyc=[0,1,2,3,4,5];
const fix=[0,2,4], vars=[1,3,5];
const dt=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
const trip=[];
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++)if([i,j,k].filter(i=>i%2).length>=2)trip.push([i,j,k]);
trip.sort((a,b)=>a.filter(i=>i%2).length-b.filter(i=>i%2).length);
function outer(L,U){ const A=[[L[1],-U[0]],[U[1],-U[0]],[L[1],-L[0]],[U[1],-L[0]]], E=[[L[2],L[3]],[U[2],L[3]],[L[2],U[3]],[U[2],U[3]]], F=[[-U[4],L[5]],[-L[4],L[5]],[-U[4],U[5]],[-L[4],U[5]]];return [[T[0]],A,[T[2]],E,[T[4]],F] }
function detrej(P){
  const Q=P.map(A=>[A.reduce((a,b)=>a+b[0],0)/A.length,A.reduce((a,b)=>a+b[1],0)/A.length]);
  for(const [i,j,k] of trip){const init=dt(Q[i],Q[j],Q[k]);if (init>=0&&init<=S*S) continue;let mn=init,mx=init;
    seek:for(const a of P[i])for(const b of P[j])for(const c of P[k]){const v=dt(a,b,c); if(v<mn)mn=v;if(v>mx)mx=v;if(mn<=S*S&&mx>=0)break seek}
    if(mn>S*S||mx<0)return true
  }
  return false
}
const F=(n,d=1n)=>[n,d], fsub=([a,b],[c,d])=>[a*d-b*c,b*d], fadd=([a,b],[c,d])=>[a*d+b*c,b*d], femax=(A,B)=>A[0]*B[1]>=B[0]*A[1]?A:B;
function exactRescue(L,U,m,t){
 const [p,a,v,h,r,w]=L.map(BigInt),[P,A,V,H,R,W]=U.map(BigInt),Z=BigInt(S);
 const dlo=fsub(F(v,H),F(Z-a,p)),dhi=fsub(F(V,h),F(Z-A,P)),clo=fsub(F(Z-V,H),F(R+A,w+p)),chi=fsub(F(Z-v,h),F(r+a,W+P));
 
 const fmul=(k,[a,b])=>[k*a,64n*b], k=BigInt(t),blend=(x,y)=>fadd(fmul(k,x),fmul(64n-k,y));
 const cclo=fsub(blend(clo,fsub(F(Z-V,H),F(A,Z+p))),F(0n));
 const cchi=blend(chi,fsub(F(Z-v,h),F(a,Z+P)));
 const b1=femax(dhi,F(-P*dlo[0],Z*dlo[1])),b2=femax(cchi,F(-P*cclo[0],Z*cclo[1]));
 const sa=blend(F(Z*Z+A*W-r*p,Z*(w+p)),F(Z+A,Z+p));
 const s=[F(P,h),F(Z-p,p),sa,b1,b2].reduce(fadd);
 return s[0]*1000000n<BigInt(m)*s[1];
}
function rescue(L,U,threshold,m){
 const l=L.map(x=>x/S),u=U.map(x=>x/S);
 const [p,a,v,h,r,w]=l,[P,A,V,H,R,W]=u;if(!(p>0&&h>0&&w+p>0))return false;
 const ratio1=P/h,ratio2=(1-p)/p,ratio3=(1+A*W-r*p)/(w+p);
 const dlo=v/H-(1-a)/p,dhi=V/h-(1-A)/P;
 const clo=(1-V)/H-(R+A)/(w+p),chi=(1-v)/h-(r+a)/(W+P);
 
 const Vlo=(1-V)/H, Vhi=(1-v)/h, Glo=a/(1+P), Ghi=A/(1+p);
 const gLo=Vlo-Ghi,gHi=Vhi-Glo,alt=(1+A)/(1+p);
 const thetaHat=(gLo+gHi)/(gLo+gHi-clo-chi);
 const tt=Math.max(0,Math.min(64,Math.round(64*thetaHat)||0));
 for(const t of [tt,64]){
  const th=t/64; const c2lo=th*clo+(1-th)*gLo,c2hi=th*chi+(1-th)*gHi;
  if(ratio1+ratio2+th*ratio3+(1-th)*alt+Math.max(dhi,-P*dlo)+Math.max(c2hi,-P*c2lo)<threshold-1e-12 && exactRescue(L,U,m,t)) return true;
 } return false;
}
function go(m,limit,tmax=55000){ const threshold=m/1000000, DS=Number(BigInt(m)*BigInt(S)/1000000n);
 const s=threshold-1,stack=[[[0,0,0,0,0,0],[S,S,S,S,S,S],0]],ct=[0,0,0,0,0],first=Date.now(), leaves={},tops=[];
 while(stack.length&&ct[0]<limit&&Date.now()-first<tmax){
  const [L,U,depth]=stack.pop();ct[0]++;
  let last=false;for(let rep=0;rep<3;rep++){
   // p≤u, r≤w; q=v+h−1, r≤q≤p, p+q+r≥s
   L[1]=Math.max(L[1],L[0]);U[0]=Math.min(U[0],U[1]);L[5]=Math.max(L[5],L[4]);U[4]=Math.min(U[4],U[5]);
   for(const i of [0,2,3,4]){
    let a=0,b=0;for(const j of [0,2,3,4])if(j!==i){a+=L[j];b+=U[j];}
    U[i]=Math.min(U[i],9*S/4-a);L[i]=Math.max(L[i],DS-b);
   }
   const lb=Math.max(S+L[4],DS-U[0]-U[4]); const ub=S+U[0];
   L[2]=Math.max(L[2],lb-U[3]); L[3]=Math.max(L[3],lb-U[2]); U[2]=Math.min(U[2],ub-L[3]);U[3]=Math.min(U[3],ub-L[2]); 
   L[0]=Math.max(L[0],L[2]+L[3]-S,DS-U[4]-U[2]-U[3]); L[4]=Math.max(L[4],DS-U[0]-U[2]-U[3]); U[4]=Math.min(U[4],U[2]+U[3]-S);
   if(L.some((a,i)=>a>U[i])){last=true;break}
  }
  if(last){ct[1]++;continue}
  if(detrej(outer(L,U))){ct[2]++;continue}
  if(rescue(L,U,threshold,m)){ct[3]++;leaves[depth]=(leaves[depth]??0)+1;continue}
  const w=U.map((x,i)=>x-L[i]);let ii=w.indexOf(Math.max(...w));
  if(w[ii]<=32){ct[4]++;tops.push([L.map(x=>x/S),U.map(x=>x/S)]);break}
  const mid=(L[ii]+U[ii])>>1,X=L.slice(),Y=U.slice(); X[ii]=mid;Y[ii]=mid;
  stack.push([X,U.slice(),depth+1],[L.slice(),Y,depth+1]);
 }
 return {threshold,ct,left:stack.length,t:Date.now()-first,leaves,tops}
}

const m=process.argv[2]===undefined ? 2245000 : Number(process.argv[2]);
if(!Number.isSafeInteger(m)||m<=2000000||m>=2250000)throw Error("Invalid target");
const z=go(m,100000000,3600000);delete z.leaves;
console.log(JSON.stringify(z));
if(z.left||z.ct[4])throw Error("Unresolved boxes: not a certificate");
if(z.ct[0]!==2*(z.ct[1]+z.ct[2]+z.ct[3])-1)throw Error("Incomplete binary coverage accounting");

