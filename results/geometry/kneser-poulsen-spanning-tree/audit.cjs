'use strict';
const A = require('node:assert/strict');
// Directed unit steps (a,b,sign) = (sign*(10000−a²−b²),200a,200b)/(10000+a²+b²)
const data = [
 [[-4,-30,1],[-13,8,1],[15,1,1],[15,-24,1],[-4,3,1],[13,18,1],[12,7,1],[29,-16,1]],
 [[-30,-38,1],[14,-16,-1],[-6,31,1],[19,25,-1],[20,24,1],[-10,-12,-1],[-33,-40,1],[-28,9,-1]]
].map(X=>X.map(Y=>Y.map(BigInt)));
const denom=(a,b)=>10000n+a*a+b*b;
const S=data.flat().reduce((x,[a,b])=>x*denom(a,b),1n);
function sum(v,w){return v.map((x,i)=>x+w[i]);}
function sub(v,w){return v.map((x,i)=>x-w[i]);}
function norm(v){return v.reduce((s,x)=>s+x*x,0n);}
function cumulative(X) {const V=[[0n,0n,0n]]; for(const [a,b,s] of X){
 const d=denom(a,b),f=S/d; V.push(sum(V.at(-1),[s*(10000n-a*a-b*b)*f,200n*a*f,200n*b*f]));
 } return V; }
const [P,Q]=data.map(cumulative);
for(let k=0;k<8;k++)A(5n*(P[k+1][0]-P[k][0])>4n*S);
for(let k=0;k<7;k++)A(25n*norm(sub(Q[k+2],Q[k]))<36n*S*S);
let exact=0,short=0;
for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){
 const dp=norm(sub(P[i],P[j])),dq=norm(sub(Q[i],Q[j]));
 if(j===i+1){A.equal(dp,S*S);A.equal(dq,S*S);exact++;}
 else {A(dp>dq && dq>0n);short++;}
}
function det(M){
 M=M.map(r=>r.slice()); let prev=1n,sgn=1n;
 for(let k=0;k<M.length-1;k++){
   const u=M.findIndex((r,j)=>j>=k&&r[k]!==0n); if(u<0)return 0n;
   if(u!==k){[M[u],M[k]]=[M[k],M[u]];sgn=-sgn;}
   for(let i=k+1;i<M.length;i++)for(let j=k+1;j<M.length;j++){
     const e=M[i][j]*M[k][k]-M[i][k]*M[k][j]; A.equal(e%prev,0n); M[i][j]=e/prev;
   }
   prev=M[k][k]; for(let i=k+1;i<M.length;i++) M[i][k]=0n;
 }
 return sgn*M.at(-1).at(-1);
}
const idx=[0,1,2,3,4,5,6,7,8], i=1,j=6,a=4,b=8, B=idx.filter(k=>k!==i&&k!==j);
const E=P.map((v,k)=>[1n,...v,...Q[k]]);
const basis=B.map(k=>E[k]); const de=det(basis); A(de!==0n);
const G=idx.map(k=>k===i?[de,0n]:k===j?[0n,de]:[i,j].map(label=>-det(basis.map((z,r)=>B[r]===k?E[label]:z))));
for(let k=0;k<7;k++)for(let h=0;h<2;h++)A.equal(idx.reduce((s,l)=>s+G[l][h]*E[l][k],0n),0n);
const cross=(v,w)=>v[0]*w[1]-v[1]*w[0];
const sign=x=>x<0n?-1n:x>0n?1n:0n;
const abs=x=>x<0n?-x:x;
const d=cross(G[a],G[b]);A(d!==0n);
for(const l of B){
 const u=sign(d)*cross(G[l],G[b]),v=sign(d)*cross(G[a],G[l]);
 A(u>=0n && v>=0n && u+v>0n);
 if(l!==a && l!==b)A(u>0n&&v>0n);
}
function between(n,den,lo,hi){
  if(den<0n){den=-den;n=-n}
  A(BigInt(lo)*den<1000n*n&&1000n*n<BigInt(hi)*den);
}
for(const [k,a0,b0] of [[0,409,1050],[2,105,1276],[3,673,145],[5,113,1899],[7,493,174]]){
  between(cross(G[k],G[b]),d,a0,a0+1);
  between(cross(G[a],G[k]),d,b0,b0+1);
}
const moment=X=>[0,1].map(h=>idx.reduce((s,l)=>s+G[l][h]*norm(X[l]),0n));
const p=moment(P),q=moment(Q),v=sub(q,p);
const da=cross(v,G[b]),db=cross(G[a],v);A(da*db<0n);
between(da,d*S*S,3744,3745);between(db,d*S*S,-6140,-6139);
const pa=cross(p,G[b]),pb=cross(G[a],p);
for(const e of [1n,-1n]){
 const ta=sign(e*da*d)>0n?1n:3n,tb=4n-ta; // endpoints as quarters
 const ca=sign(d)*(4n*pa+ta*da),cb=sign(d)*(4n*pb+tb*db),D=4n*abs(d)*S*S;
 const common=D+abs(ca)+abs(cb);
 const r=idx.map(k=>common+(k===a?ca:k===b?cb:0n)); A(r.every(x=>x>0n));
 const rm=[0,1].map(h=>idx.reduce((s,k)=>s+G[k][h]*r[k],0n));
 const u=sub(p.map(x=>x*4n*abs(d)),rm);
 A.equal(cross(u,G[b])*S*S*4n,-da*D*ta);
 A.equal(cross(G[a],u)*S*S*4n,-db*D*tb);
 console.log(e>0n?'nearest':'farthest','times a,b over four:',ta.toString(),tb.toString(),
 'three squared radii (~):',...[common,r[a],r[b]].map(x=>Number(x*1_000_000n/D)/1_000_000));
}
console.log('PASS',exact,'exact unit path edges,',short,'strict others, affine rank six, Gale identities and cone facets, strictly opposite slopes, and positive exact radii');

