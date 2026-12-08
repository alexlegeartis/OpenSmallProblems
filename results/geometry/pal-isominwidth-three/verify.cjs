'use strict';
// Verify the three-dimensional Paal contact-chord volume certificate.
// Run using Node 18+ with no dependencies: node FILE.cjs
const a=59n,b=200n, ellN=4671n,ellD=5000n, cn=1591n,cd=10000n;
const S=10000n*(1n<<26n),Q=S*S;
const low=157n*S/1000n, R=a*S/b, A=a*a,B=b*b, Qd=Q*A;
const max=(a,b)=>a>b?a:b, min=(a,b)=>a<b?a:b, abs=a=>a<0n?-a:a;
function ok(b,m){if(!b) throw Error(m);}
ok((S/4n-low)**2n*16n*B>Q*3n*(12n*A-B),'initial lambda lower');
ok(ellN**2n*4n*A < ellD**2n*(B-8n*A),'length lower');
ok(cn**2n*12n*B < cd**2n*(B-8n*A),'mixed denominator lower');
ok(12n*A*Q-4n*B*low*low<B*Q,'chord barycentric signs');
const tops=[[2,3],[2,3],[1,3],[1,2]];
const ps=[[0,1,2,3],[0,2,1,3],[0,3,1,2]];
const todo=[[[low,low,low],[R,R,R],0]];
let tested=0,empty=0,accepted=0,maxDepth=0;
while(todo.length){
 let [l,h,d]=todo.pop(); ++tested;
 l=l.concat(max(l[2],S-h[0]-h[1]-h[2]));
 h=h.concat(min(R,S-l[0]-l[1]-l[2]));
 for(let i=1;i<4;i++)l[i]=max(l[i],l[i-1]);
 for(let i=2;i>=0;i--)h[i]=min(h[i],h[i+1]);
 if(l.some((v,i)=>v>h[i])){++empty;continue;}
 let s0=0n;
 for(let i=0;i<4;i++){const u=l[i]-S/4n,v=h[i]-S/4n;if(u*v>0n)s0+=min(u*u,v*v);}
 if(4n*B*s0>Q*(12n*A-B)){++empty;continue;}
 const ln=(Q/4n+s0)*B-2n*Qd;
 const mn=(Qd-ln)*ellD, md=Qd*(ellN+ellD);
 ok(ln>0n&&mn>=0n,'interval lambda variance admissibility');
 const l2=l.map(x=>x*x),h2=h.map(x=>x*x);
 // B_ij = (1+M)/2 + max(0,lambda_j^2-lambda_i^2)/C.
 const ed=2n*md*Q*cn, ec=(md+mn)*Q*cn, fm=2n*md*cd;
 const fden=a*S*ed*ed;
 let fnum=0n;
 for(let i=0;i<4;i++){
   const [j,k]=tops[i], en=a*S-b*l[i];
   fnum+=en*(ec+fm*max(0n,h2[j]-l2[i]))*(ec+fm*max(0n,h2[k]-l2[i]));
 }
 const bn=(md-mn)*fden-md*fnum, bd=md*fden;
 let sq=0n, pr=1n;
 for(const [i,j,k,v] of ps) {
   const lo=l2[i]+l2[j]-h2[k]-h2[v],hi=h2[i]+h2[j]-l2[k]-l2[v];
   if(lo*hi>0n)sq+=min(lo*lo,hi*hi);
   pr*=max(abs(lo),abs(hi));
 }
 const dd=Qd*4n*A*A*Q*Q*Q;
 const dn=min(dd,dd-ln*B*B*sq*Q+432n*pr*Qd*4n*A*A);
 if(dn<=0n){++empty;continue;}
 if(bn>0n&&bn*bn*dd*3n*B>bd*bd*dn*16n*A){
   ++accepted;maxDepth=Math.max(maxDepth,d);continue;
 }
 let k=0;for(let i=1;i<3;i++)if(h[i]-l[i]>h[k]-l[k])k=i;
 ok(d<50&&h[k]-l[k]>1n,'unresolved feasible box');
 const m=(l[k]+h[k])/2n, l0=l.slice(0,3),h0=h.slice(0,3),l1=l0.slice(),h1=h0.slice();
 l1[k]=m;h1[k]=m;
 todo.push([l0,h1,d+1],[l1,h0,d+1]);
}
ok(tested===2*(empty+accepted)-1,'complete binary subdivision');
console.log(JSON.stringify({status:'PASS',tested,empty,accepted,maxDepth,bound:'59/(150*sqrt(3))'}));
