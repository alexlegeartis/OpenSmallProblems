'use strict';
// Standalone Node (BigInt). Arguments: --constants or --one for shorter replays; --verbose logs all 90 nodes.

function grid(m){let map=new Map(),pms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]], ct=0;
for(let a=0;a<m;a++)for(let b=a;b<m;b++)for(let c=b;c<m;c++)for(const pm of pms){let p=[a,b,c];const pp=[p.slice()];for(const i of pm){p[i]++;pp.push(p.slice());}if(!pp.every(p=>p[0]<=p[1]&&p[1]<=p[2]))continue;ct++;for(const q of pp){const k=q.join(',');let v=map.get(k);if(!v)map.set(k,v={b:[q[0],q[1]-q[0],q[2]-q[1],m-q[2]],w:0});v.w++;}}if(ct!==m**3)throw Error('grid');return [...map.values()];}
const tets=[[0,1,2,3],[1,4,2,3],[1,4,5,3]];

const gcd=(a,b)=>b?gcd(b,a%b):a;
const lcm=(a,b)=>a/gcd(a,b)*b;
const ceil=(p,q)=>p>0n? (p+q-1n)/q:p/q;
const AB=x=>x<0n?-x:x;
const S2=x=>x*x;
const SCALE=1n<<16n, TINY=1n<<12n;
function ea4Lo(a,b,c,d) {
  // floor(SCALE times exact sign-split integral of the absolute affine form).
  const sum=a+b+c+d;
  let p=[],n=[];for(const x of [a,b,c,d])(x>0n?p:n).push(x);
  if(!p.length)return -sum*SCALE/4n;
  if(p.length===4)return sum*SCALE/4n;
  if(p.length===3){[a,b,c]=p;d=n[0];if(d===0n)return sum*SCALE/4n;
    const q=(a-d)*(b-d)*(c-d);return SCALE*(sum*q+2n*d**4n)/(4n*q);}
  if(p.length===1){a=p[0];[b,c,d]=n;const q=(a-b)*(a-c)*(a-d);return SCALE*(-sum*q+2n*a**4n)/(4n*q);}
  [a,b]=p;[c,d]=n;
  const q=(a-c)*(a-d)*(b-c)*(b-d);
  const e=a*a*b*b*(a+b)-(c+d)*a*b*(a*a+a*b+b*b)+c*d*(a+b)*(a*a+b*b);
  return SCALE*(-sum*q+2n*e)/(4n*q);
}


const pms=[[0,0],[0,1],[0,2],[1,1],[1,2],[2,2]],code=(q)=>q.reduce((x,j)=>x+5**j,0);
const ids=[...new Set(pms.flatMap(a=>pms.map(b=>code([...a,...b]))))].sort((a,b)=>a-b);
const idx=new Map(ids.map((c,i)=>[c,i]));
const deg4=new Map(ids.map(c=>{const a=c%5,b=Math.floor(c/5)%5,d=Math.floor(c/25);const fact=[1n,1n,2n,6n,24n];return [c,fact[a]*fact[b]*fact[d]];}));
function makeShape(R1,R2,U,V,T){
 const [r,s,u,v,t]=[R1,R2,U,V,T].map(BigInt),D=t*t;
 const vs=[[0n,0n,0n],[D,0n,0n],[0n,D,0n],[0n,0n,D],[u*t,D-r*u,0n],[v*t,0n,D-s*v]];
 const W=[D**3n,D*D*(t-r)*u,D*(t-s)*v*(D-r*u)],L=W.reduce((x,y)=>x+y);
 return {vs,W,L,key:[R1,R2,U,V,T].join(',')};
}
function purePoly(A,m,n){
 const {vs,L}=A,M=BigInt(m),N=BigInt(n),ms=vs.map(x=>x.map(y=>y*M));
 const ns=[];for(let i=0;i<4;i++)for(let j=0n;j<N;j++)ns.push(i===0?[N,j]:i===1?[N-j,N]:i===2?[-j,N]:[-N,N-j]);
 const angle=ns.map(([x,y],i)=>{const j=(i+1)%ns.length; const [a,b]=j===0?[-ns[0][0],-ns[0][1]]:ns[j];
 const dot=x*a+y*b,c0=x*x+y*y,c1=a*a+b*b,d=x*b-y*a;if(dot<0n||d<=0n)throw Error('normal');
 return [dot*c1,dot*c0,2n*c0*c1,2n*c0*c1*d];});
 let map=new Map();
 for(let t=0;t<3;t++)for(const {b,w} of grid(m)){
  const q=[0n,0n,0n];
  for(let s=0;s<4;s++){const vi=vs[tets[t][s]],z=BigInt(b[s]);for(let k=0;k<3;k++)q[k]+=z*vi[k];}
  const ky=q.join(',');if(!map.has(ky))map.set(ky,[q,[0n,0n,0n]]);
  map.get(ky)[1][t]+=BigInt(w);
 }
 const mass=4n*M**3n,rows=[...map.values()];
 for(let j=0;j<3;j++)if(rows.reduce((a,b)=>a+b[1][j],0n)!==mass)throw Error('pure mass');
 let acc=Array(ids.length).fill(0n);const join=pms.map(a=>pms.map(b=>idx.get(code([...a,...b]))));
 for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++){
  const [P,aw]=rows[i],[Q,bw]=rows[j];
  const w=pms.map(([a,b])=>a===b?aw[a]*bw[b]:aw[a]*bw[b]+aw[b]*bw[a]),d=Q.map((q,k)=>q-P[k]);let s=0;
  if(AB(d[1])>AB(d[s]))s=1;if(AB(d[2])>AB(d[s]))s=2;
  const y=(s+1)%3,z=(s+2)%3;
  const vv=ms.map(X=>[d[s]*(X[y]-P[y])-d[y]*(X[s]-P[s]),d[s]*(X[z]-P[z])-d[z]*(X[s]-P[s])]);
  const h=ns.map(([a,b])=>{
   const [f0,f1,f2,f3,f4,f5]=vv.map(([u,v])=>a*u+b*v);
   return [ea4Lo(f0,f1,f2,f3),ea4Lo(f1,f4,f2,f3),ea4Lo(f1,f4,f5,f3)];
  });
  const g=Array(6).fill(0n);
  for(let k=0;k<h.length;k++){
   const x=h[k],y=h[(k+1)%h.length], [a,b,c,den]=angle[k];
   for(let p=0;p<6;p++){const [i,j]=pms[p];
    const num=i===j?c*(x[i]+1n)*(y[i]+1n)-a*x[i]*x[i]-b*y[i]*y[i]:
     c*((x[i]+1n)*(y[j]+1n)+(x[j]+1n)*(y[i]+1n))-2n*a*x[i]*x[j]-2n*b*y[i]*y[j];
    g[p]+=ceil(num,den);}
  }
  if(g.some(z=>z<0n))throw Error('pure mixed area');
  for(let p=0;p<6;p++){const a=2n*ceil(g[p]*TINY,AB(d[s]));for(let q=0;q<6;q++)acc[join[p][q]]+=a*w[q];}
 }
 return [acc,mass**2n*M**3n*L*SCALE**2n*TINY];
}
const cmp=(x,y)=>x===y?0:x<y?-1:1;
function probHull(rows){
 const u=rows.slice().sort((a,b)=>cmp(a.W[0]*b.L,b.W[0]*a.L)||cmp(a.W[1]*b.L,b.W[1]*a.L))
  .filter((a,i,ls)=>i===0||a.W[0]*ls[i-1].L!==ls[i-1].W[0]*a.L||a.W[1]*ls[i-1].L!==ls[i-1].W[1]*a.L);
 if(u.length<2)return u;
 const cross=(p,q,r)=>(q.W[0]*p.L-p.W[0]*q.L)*(r.W[1]*p.L-p.W[1]*r.L)-(q.W[1]*p.L-p.W[1]*q.L)*(r.W[0]*p.L-p.W[0]*r.L);
 const f=a=>{let s=[];for(const x of a){while(s.length>=2&&cross(s.at(-2),s.at(-1),x)<=0n)s.pop();s.push(x);}s.pop();return s};
 return [...f(u),...f(u.reverse())];
}
function prepol(rows){
 const H=probHull(rows),k=H.length,pol=[];
 for(let a=0;a<k;a++)for(let b=a;b<k;b++)for(let c=b;c<k;c++)for(let d=c;d<k;d++){
 const inds=[a,b,c,d],s=inds.map(i=>H[i]),L=s.reduce((a,b)=>a*b.L,1n);
 let w=new Map([[0,1n]]);
 for(const row of s){const f=new Map();for(const [j,m] of w)for(let a=0;a<3;a++){const i=j+5**a;f.set(i,(f.get(i)||0n)+m*row.W[a]);}w=f;}
 pol.push([ids.map(i=>(w.get(i)||0n)*deg4.get(i)),24n*L,inds]);
 }
 return [H,pol];
}
function score([z,D],p){
 let a=0n,b=1n,trace;for(const [w,L,tag] of p){
 const u=z.reduce((a,b,j)=>a+w[j]*b,0n),v=D*L;
 if(u*b>a*v){a=u;b=v;trace=tag;}}
 const g=gcd(a,b);return [a/g,b/g,trace];
}

function joint(rows,polys){
 const N=rows.length,norm=polys[0][1]/rows[0].L;
 if(polys.some((p,i)=>p[1]!==norm*rows[i].L))throw Error('constant geometry units');
 const pre=new Map();
 for(let a=0;a<N;a++)for(let b=a;b<N;b++)for(let c=b;c<N;c++)for(let d=c;d<N;d++){
  const inds=[a,b,c,d];let w=new Map([[0,1n]]);
  for(const i of inds){const f=new Map();for(const [j,m] of w)for(let t=0;t<3;t++){const k=j+5**t;f.set(k,(f.get(k)||0n)+m*rows[i].W[t]);}w=f;}
  pre.set(inds.join(','),ids.map(i=>(w.get(i)||0n)*deg4.get(i)));
 }
 let bestA=0n,bestD=1n,worst=[],tests=0;
 for(let a=0;a<N;a++)for(let b=a;b<N;b++)for(let c=b;c<N;c++)for(let d=c;d<N;d++)for(let e=d;e<N;e++){
  const tag=[a,b,c,d,e],L=tag.reduce((s,i)=>s*rows[i].L,1n);let J=0n;
  for(let i=0;i<5;i++){
   const w=pre.get(tag.filter((a,j)=>j!==i).join(',')),z=polys[tag[i]][0];
   J+=z.reduce((s,a,j)=>s+a*w[j],0n);
  }
  const D=120n*norm*L;
  if(J*bestD>bestA*D){bestA=J;bestD=D;worst=tag;}
  tests++;
 }
 const d=gcd(bestA,bestD);return {q:[bestA/d,bestD/d],worst:worst.map(i=>rows[i].key),tests};
}


const deg=[10,5,5],fac=[1n,1n,2n,6n,24n,120n,720n,5040n,40320n,362880n,3628800n];
const C=(n,k)=>fac[n]/(fac[k]*fac[n-k]);
const it=(i,j,k)=>(i*6+j)*6+k;
const gt=(a,b,c,d)=>a*d>b*c;
const Rat=(a,b)=>{const g=gcd(a<0n?-a:a,b);return [a/g,b/g];};
const factorCounts=(K)=>{
 let mul=120n,counts=new Map();for(const i of K)counts.set(i,(counts.get(i)||0)+1);
 for(const j of counts.values())mul/=fac[j];return mul;
};
function powerIndex(tag){
 let r=0,u=0,v=0;for(const i of tag){r+=(i>>3)+((i>>2)&1);u+=(i>>1)&1;v+=i&1;}return it(r,u,v);
}
function tensorJoint(rows,polys){
 const N=rows.length,norm=polys[0][1]/rows[0].L;
 if(N!==16||polys.some((p,i)=>p[1]!==norm*rows[i].L))throw Error('constant geometry units');
 const pre=new Map();
 for(let a=0;a<N;a++)for(let b=a;b<N;b++)for(let c=b;c<N;c++)for(let d=c;d<N;d++){
  const inds=[a,b,c,d];let w=new Map([[0,1n]]);
  for(const i of inds){const f=new Map();for(const [j,m] of w)for(let t=0;t<3;t++){const k=j+5**t;f.set(k,(f.get(k)||0n)+m*rows[i].W[t]);}w=f;}
  pre.set(inds.join(','),ids.map(i=>(w.get(i)||0n)*deg4.get(i)));
 }
 const pn=Array(396).fill(0n),pd=Array(396).fill(0n);
 let bestA=0n,bestD=1n,worst=[],tests=0;
 for(let a=0;a<N;a++)for(let b=a;b<N;b++)for(let c=b;c<N;c++)for(let d=c;d<N;d++)for(let e=d;e<N;e++){
  const tag=[a,b,c,d,e],L=tag.reduce((s,i)=>s*rows[i].L,1n);let J=0n;
  for(let i=0;i<5;i++){
   const w=pre.get(tag.filter((a,j)=>j!==i).join(',')),z=polys[tag[i]][0];
   J+=z.reduce((s,a,j)=>s+a*w[j],0n);
  }
  const D=120n*norm*L,k=powerIndex(tag),M=factorCounts(tag);
  pn[k]+=M*J;pd[k]+=M*D;
  if(J*bestD>bestA*D){bestA=J;bestD=D;worst=tag;}
  tests++;
 }
 let common=1n;
 for(let i=0;i<=10;i++)for(let j=0;j<=5;j++)for(let k=0;k<=5;k++){const f=C(10,i)*C(5,j)*C(5,k);common=lcm(common,f);}
 for(let i=0;i<=10;i++)for(let j=0;j<=5;j++)for(let k=0;k<=5;k++){const p=it(i,j,k),f=common/(C(10,i)*C(5,j)*C(5,k));pn[p]*=f;pd[p]*=f;if(pd[p]<=0n)throw Error('denom control');}
 return {pn,pd,raw:[bestA,bestD],worst:worst.map(i=>rows[i].key),tests,pure:120n*norm*rows[0].W[0]**5n*common};
}

function stats(N,D){let a=-1,d=-1;for(let k=0;k<N.length;k++){
 if(D[k]===0n){if(N[k]!==0n)throw Error('nonzero numerator at zero denominator');continue;}
 if(D[k]<0n)throw Error('negative denominator');if(a<0||gt(N[k],D[k],N[a],D[a]))a=k;if(d<0||gt(N[d],D[d],N[k],D[k]))d=k;
}return a<0?{max:[0n,1n],min:[0n,1n],i:-1}:{max:[N[a],D[a]],min:[N[d],D[d]],i:a};}
function split1(v,axis){
 const n=deg[axis],L=v.slice(),R=v.slice();
 for(let x=0;x<=deg[(axis+1)%3];x++)for(let y=0;y<=deg[(axis+2)%3];y++){
   const tup=[0,0,0];tup[(axis+1)%3]=x;tup[(axis+2)%3]=y;
   const pos=s=>{tup[axis]=s;return it(...tup);};
   let row=Array.from({length:n+1},(_,s)=>v[pos(s)]);
   L[pos(0)]=row[0]<<BigInt(n);R[pos(n)]=row[n]<<BigInt(n);
   for(let k=1;k<=n;k++){row=row.slice(0,-1).map((x,i)=>x+row[i+1]);const s=BigInt(n-k);L[pos(k)]=row[0]<<s;R[pos(n-k)]=row.at(-1)<<s;}
 }
 return [L,R];
}
function pivot(tn,td,ns,ds,maxDepth=18,maxNodes=30000){
 let todo=[{N:ns,D:ds,p:[]}],leaves=0,done=0,max=-1n,maxD=1n,deep=0;
 while(todo.length){
  const {N,D,p}=todo.pop();done++;deep=Math.max(deep,p.length);
  if(done>maxNodes)return {status:'budget',done,leaves,deep};
  const st=stats(N,D);
  if(!gt(...st.max,tn,td)){
   leaves++;if(gt(...st.max,max,maxD)){[max,maxD]=st.max;}continue;}
  if(gt(...st.min,tn,td))return {status:'envelope-failure',w:p,min:Rat(...st.min),max:Rat(...st.max),done,leaves,deep};
  if(p.length>=maxDepth)return {status:'depth',w:p,min:Rat(...st.min),max:Rat(...st.max),done,leaves,deep};
  const ax=p.length%3,[N0,N1]=split1(N,ax),[D0,D1]=split1(D,ax);
  todo.push({N:N1,D:D1,p:[...p,1]},{N:N0,D:D0,p:[...p,0]});
 }
 return {status:'certified',done,leaves,deep,max:Rat(max,maxD)};
}
const bc=(A)=>A.map(x=>typeof x==='bigint'?x.toString():x);
function boxRows(R,U,V,T){const out=[];for(const a of R)for(const b of R)for(const u of U)for(const v of V)out.push(makeShape(a,b,u,v,T));return out;}
function testTensor(x){
 const S=stats(x.pn,x.pd), t=pivot(8699n,500000n,x.pn,x.pd);
 return {raw:Rat(...x.raw).map(String),rawWorst:x.worst,tied:Rat(...S.max).map(String),tiedI:S.i,reach:t,tests:x.tests};
}

function stripped(rows,p){
 const x=tensorJoint(rows,p.map(([c,d])=>{const a=c.slice();a[idx.get(4)]=0n;return[a,d];}));
 const P=x.pn,D=x.pd.map(d=>d-x.pure);
 if(D.some((u,i)=>u<0n||(u===0n&&P[i]!==0n)))throw Error('nonnegative deflated controls');
 return {P,D,pure:x.pure,whole:x.pd};
}
function ratioDef(A,D){
 let a=0n,b=1n,at=-1,zero=0;
 for(let i=0;i<A.length;i++){if(D[i]===0n){if(A[i]!==0n)throw Error('nonzero over zero');zero++;continue;}
 if(A[i]*b>a*D[i]){[a,b]=[A[i],D[i]];at=i;}}
 return {max:Rat(a,b),at,zero};
}
function actualDefBound(P,D,PD){
 // A(P+J_upper*pure)/L^5 bound; meaningful even when D=0.
 let a=0n,b=1n,at=-1;
 for(let i=0;i<P.length;i++){const n=5000n*P[i]+87n*(PD[i]-D[i]),d=5000n*PD[i];if(n*b>a*d){[a,b]=[n,d];at=i;}}
 return {max:Rat(a,b),at};
}

function facetRepeated(g,j){
 const B=new Set();for(const k of tets[j]){const t=[1,2,3].find(i=>g.vs[i].every((x,s)=>x===g.vs[k][s]));
 if(t===undefined)return false;B.add(t);}return B.size===3;
}
function faceStripped(rows,p){
 const exact=[],rest=[],cases=[];
 for(let i=0;i<rows.length;i++){
  const g=rows[i],[ar,d]=p[i],v=ar.slice(),e=ar.map(()=>0n);
  if(d%g.L)throw Error('normalization');
  const w=rows[0].W[0]*(d/g.L);
  e[idx.get(4)]=w;v[idx.get(4)]=0n;const I=[];
  for(let j=1;j<3;j++)if(facetRepeated(g,j)){
   const q=idx.get(j===1?8:28);e[q]=5n*w;v[q]=0n;I.push(j);}
  if(I.length)cases.push([g.key,I]);
  exact.push([e,d]);rest.push([v,d]);
 }
 const a=tensorJoint(rows,rest),e=tensorJoint(rows,exact);
 const P=a.pn,D=a.pd.map((x,j)=>x-e.pn[j]);
 if(D.some((n,j)=>n<0n||(n===0n&&P[j]!==0n)))throw Error('facet controls');
 return {P,D,whole:a.pd,cases};
}

function physicalGuard(lo,hi,T){
 return p=>{
  const m=[0n,0n,0n],d=[1n,1n,1n];
  for(let j=0;j<p.length;j++){const i=j%3;m[i]=2n*m[i]+BigInt(p[j]);d[i]*=2n;}
  const a=lo.map((z,i)=>BigInt(z)*d[i]+BigInt(hi[i]-z)*m[i]);
  const b=hi.map((z,i)=>a[i]+BigInt(z-lo[i]));
  const U=d.map(x=>BigInt(T)*x), prod=100n*a[0]*(U[1]*U[2]+a[1]*U[2]+a[2]*U[1]);
  if(prod>=171n*U[0]*U[1]*U[2])return 'tilted';
  if(18000n*a[0]>=17999n*U[0])return 'high';
  if(10n*b[1]<=U[1]&&10n*b[2]<=U[2])return 'side';
  return '';
 };
}
function guardAudit(N0,D0,guard,maxDepth=15,maxNodes=300000){
 const P=[],A=[],X=[],U=[],todo=[{N:N0,D:D0,p:[]}];let nodes=0,deep=0;
 while(todo.length){
  const {N,D,p}=todo.pop();nodes++;deep=Math.max(deep,p.length);
  if(nodes>maxNodes)return {budget:true,nodes,deep};
  const g=guard(p);if(g){A.push([p.join(''),g]);continue;}
  const st=stats(N,D);
  if(!gt(...st.max,8699n,500000n)){P.push(p.join(''));continue;}
  if(gt(...st.min,87n,5000n)){X.push(p.join(''));continue;}
  if(p.length>=maxDepth){U.push(p.join(''));continue;}
  const ax=p.length%3,[N0,N1]=split1(N,ax),[D0,D1]=split1(D,ax);
  todo.push({N:N1,D:D1,p:[...p,1]},{N:N0,D:D0,p:[...p,0]});
 }
 const mu=a=>a.reduce((s,k)=>s+(1n<<BigInt(maxDepth-k.length)),0n).toString();
 return {P,A,X,U,maxDepth,nodes,deep,counts:[P.length,A.length,X.length,U.length],volumes:[P,A.map(z=>z[0]),X,U].map(mu)};
}

function capOnly(A,m,n){
 const {vs,L}=A,M=BigInt(m),N=BigInt(n),ms=vs.map(x=>x.map(y=>y*M));
 const ns=[];for(let i=0;i<4;i++)for(let j=0n;j<N;j++)ns.push(i===0?[N,j]:i===1?[N-j,N]:i===2?[-j,N]:[-N,N-j]);
 const angle=ns.map(([x,y],i)=>{const j=(i+1)%ns.length,[a,b]=j===0?[-ns[0][0],-ns[0][1]]:ns[j];
 const dot=x*a+y*b,c0=x*x+y*y,c1=a*a+b*b,d=x*b-y*a;if(dot<0n||d<=0n)throw Error('normal');
 return [dot*c1,dot*c0,2n*c0*c1,2n*c0*c1*d];});
 const mass=4n*M**3n,rows=grid(m).map(({b,w})=>{const q=[0n,0n,0n];for(let s=0;s<4;s++)for(let k=0;k<3;k++)q[k]+=BigInt(b[s])*vs[s][k];return[q,BigInt(w)];});
 if(rows.reduce((a,b)=>a+b[1],0n)!==mass)throw Error('cap mass');
 let acc=[0n,0n];
 for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++){
  const [P,aw]=rows[i],[Q,bw]=rows[j];const d=Q.map((q,k)=>q-P[k]);let s=0;
  if(AB(d[1])>AB(d[s]))s=1;if(AB(d[2])>AB(d[s]))s=2;
  const y=(s+1)%3,z=(s+2)%3;
  const vv=ms.map(X=>[d[s]*(X[y]-P[y])-d[y]*(X[s]-P[s]),d[s]*(X[z]-P[z])-d[z]*(X[s]-P[s])]);
  const h=ns.map(([a,b])=>{
   const [f0,f1,f2,f3,f4,f5]=vv.map(([u,v])=>a*u+b*v);
   return [ea4Lo(f0,f1,f2,f3),ea4Lo(f1,f4,f2,f3),ea4Lo(f1,f4,f5,f3)];
  });
  const g=[0n,0n];
  for(let k=0;k<h.length;k++){
   const x=h[k],y=h[(k+1)%h.length], [a,b,c,den]=angle[k];
   for(let t=1;t<=2;t++)g[t-1]+=ceil(c*((x[0]+1n)*(y[t]+1n)+(x[t]+1n)*(y[0]+1n))-2n*a*x[0]*x[t]-2n*b*y[0]*y[t],den);
  }
  if(g.some(z=>z<0n))throw Error('cap mixed area');
  for(let t=0;t<2;t++)acc[t]+=4n*aw*bw*ceil(g[t]*TINY,AB(d[s]));
 }
 return [acc,mass**2n*M**3n*L*SCALE**2n*TINY];
}
function upgradePoly(rows,p,updates){
 let H=1n;for(let i=0;i<rows.length;i++){H=lcm(H,p[i][1]/rows[i].L);if(updates[i])H=lcm(H,updates[i][1]/rows[i].L);}
 return rows.map((r,i)=>{
  const L=H*r.L,[g,d]=p[i],v=g.map(x=>x*(L/d));
  if(updates[i])for(let t=0;t<2;t++){
   const a=updates[i][0][t]*(L/updates[i][1]),j=idx.get(t===0?8:28);
   if(a<v[j])v[j]=a;
  }
  return [v,L];
 });
}


function midG(k,Q,s,d){
 const q=BigInt(Q),p=BigInt(k),a=BigInt(s),b=BigInt(d),D=b*q;
 const vs=[[0n,0n,0n],[D,0n,0n],[0n,D,0n],[0n,0n,D],[a*(q+p),(b-a)*(q+p),0n],[0n,0n,D]],W=[D**3n,(D**3n)*p/q,0n];
 return {vs,W,L:W[0]+W[1],key:[k,Q].join(',')};
}
function midCoeff(x,y,p,q){
 const [z,d]=p,[w,e]=q,H=lcm(d*y.W[0],e*x.W[0]),m=[z,w],V=[H*x.L/(d*x.W[0]),H*y.L/(e*y.W[0])];
 const t=BigInt(x.key.split(',')[1]),a=BigInt(x.key.split(',')[0]),b=BigInt(y.key.split(',')[0]);
 const num=Array(6).fill(0n),den=Array(6).fill(0n);
 for(let side=0;side<2;side++)for(let j=1;j<=4;j++){
 const co=m[side][idx.get(4+4*j)]*V[side]*t**BigInt(5-j);
 for(let k=0;k<=j;k++){
  const p=co*C(j,k)*a**BigInt(j-k)*b**BigInt(k);
  for(let l=0;l<=4-j;l++)num[k+l+side]+=p*C(4-j,l);
 }}
 for(let i=0;i<=5;i++)den[i]=H*C(5,i)*((t+a)**BigInt(5-i)*(t+b)**BigInt(i)-t**5n);
 return {num,den,control:ratioDef(num,den)};
}


function shoreStripped(rows,p){
 const x=tensorJoint(rows,p.map(([c,d],i)=>{
  const v=c.map((z,j)=>ids[j]>=25?z:0n); // label 2 (third tetra) is present iff base-five monomial code >=25.
  if(facetRepeated(rows[i],2))v[idx.get(28)]=0n;
  return [v,d];
 }));
 const e=tensorJoint(rows,p.map(([c,d],i)=>{
  const v=c.map(()=>0n);
  if(facetRepeated(rows[i],2))v[idx.get(28)]=5n*rows[i].W[0]*(d/rows[i].L);
  return [v,d];
 }));
 const D=tensorJoint(rows.map(r=>({...r,W:[r.W[0],r.W[1],0n],L:r.W[0]+r.W[1]})),
                         rows.map((r,i)=>[p[i][0].map(()=>0n),p[i][1]/r.L*(r.W[0]+r.W[1])])).pd;
 const t=x.pd.map((h,i)=>h-D[i]-e.pn[i]);
 if(t.some((h,i)=>h<0n||(h===0n&&x.pn[i]!==0n)))throw Error('invalid shore deflation');
 return {P:x.pn,D:t,scale:x.pure};
}
const push=(m,i,h)=>m.set(i,(m.get(i)||0n)+h);
function mulUV(a,b){
 const m=new Map();
 for(const [i,x] of a)for(const [j,y] of b)push(m,i+j,x*y);
 return m;
}
function gapControls(Cf,scale){
 // Key 8*i+j; i,j are local powers, <=4 each. Degree (10,5,5) elevated coefficients.
 const [R0,R1]=Cf.R.map(BigInt),[U0,U1]=Cf.U.map(BigInt),T=BigInt(Cf.D),t=T*T;
 const r=new Map([[0,R0],[8,R1-R0]]),u=new Map([[0,U0],[1,U1-U0]]);
 const a=new Map([[0,T-R0],[8,R0-R1]]),l=mulUV(a,u),l2=mulUV(l,l),l3=mulUV(l,l2);
 const lm=new Map();for(const [i,x] of l)push(lm,i,x*t*t);for(const [i,x] of l2)push(lm,i,x*t);for(const [i,x] of l3)push(lm,i,x);
 const bu=new Map([...u].map(([i,x])=>[i,x*T])),bx=new Map([[0,t]]);
 for(const [i,x] of mulUV(r,u))push(bx,i,-x);
 return [bu,bx].map(p=>{
  const q=mulUV(p,lm),o=[];
  for(let i=0;i<=10;i++)for(let j=0;j<=5;j++)for(let k=0;k<=5;k++){
   let h=0n;
   for(const [ij,x] of q){
    const s=ij>>3,tv=ij&7;if(i<s||j<tv)continue;
    const denom=T**8n*C(10,s)*C(5,tv);
    if(scale%denom!==0n)throw Error('noninteger weight');
    h+=x*(scale/denom)*C(i,s)*C(j,tv);
   }
   o.push(10n*h);
  }
  return o;
 });
}
function sig(P,D){return P.map((v,i)=>8699n*D[i]-500000n*v);}
function shrink(Cf,rows,p,base){
 const M=shoreStripped(rows,p),N=sig(M.P,M.D);
 const [a,b]=gapControls(Cf,M.scale).map(z=>z.map((v,i)=>12500n*N[i]+500000n*9n*v));
 return [sig(base.P,base.D),a,b];
}
function compound(ctrls,guard,depth=15,maxnodes=300000){
 const ok=a=>a.every(x=>x>=0n);
 let stack=[{ctrls,s:''}],A=[],B=[],P=[],X=[],U=[],n=0;
 while(stack.length){
  let {ctrls,s}=stack.pop();
  if(++n>maxnodes)throw Error('node cap');
  if(guard([...s].map(Number))){A.push(s);continue;}
  if(ok(ctrls[0])){P.push(s);continue;}
  if(ok(ctrls[1])&&ok(ctrls[2])){B.push(s);continue;}
  if(s.length>=depth){U.push(s);continue;}
  if(ctrls[0].every(x=>x<0n)&&(ctrls[1].every(x=>x<0n)||ctrls[2].every(x=>x<0n))&&guard.impossible?.([...s].map(Number))){X.push(s);continue;}
  const k=s.length%3,a=ctrls.map(t=>split1(t,k));
  stack.push({ctrls:a.map(p=>p[1]),s:s+'1'},{ctrls:a.map(p=>p[0]),s:s+'0'});
 }
 const W=z=>z.reduce((h,s)=>h+2**(depth-s.length),0);
 return {depth,n,P,A,B,X,U,counts:[P,A,B,X,U].map(z=>z.length),volumes:[P,A,B,X,U].map(W)};
}

function splitRat(v,axis,a,b){
 a=BigInt(a); b=BigInt(b);
 if(a<0||a>b||b<=0)throw Error('split point');
 const n=deg[axis],L=v.slice(),R=v.slice();
 for(let x=0;x<=deg[(axis+1)%3];x++)for(let y=0;y<=deg[(axis+2)%3];y++){
   const tup=[0,0,0];tup[(axis+1)%3]=x;tup[(axis+2)%3]=y;
   const pos=s=>{tup[axis]=s;return it(...tup);};
   let row=Array.from({length:n+1},(_,s)=>v[pos(s)]);
   L[pos(0)]=row[0]*b**BigInt(n);R[pos(n)]=row[n]*b**BigInt(n);
   for(let k=1;k<=n;k++){row=row.slice(0,-1).map((x,i)=>(b-a)*x+a*row[i+1]);const s=b**BigInt(n-k);L[pos(k)]=row[0]*s;R[pos(n-k)]=row.at(-1)*s;}
 }
 return [L,R];
}
function trim(conds,V,newC){
 // all boxes use integer denominators, no roundoff.
 const keys=['R','U','V'],a=BigInt(V.D),b=BigInt(newC.D);
 let k=conds;
 for(let i=0;i<3;i++){
  const kx=keys[i],lo=BigInt(V[kx][0])*b,hi=BigInt(V[kx][1])*b,ln=BigInt(newC[kx][0])*a,hn=BigInt(newC[kx][1])*a;
  if(lo>ln||hi<hn||ln>=hn)throw Error('trim shape');
  if(hn<hi)k=k.map(q=>splitRat(q,i,hn-lo,hi-lo)[0]);
  if(lo<ln)k=k.map(q=>splitRat(q,i,ln-lo,hn-lo)[1]);
 }
 return k;
}
function boxGuard(Cf){
 const [lo,hi]=[0,1].map(i=>[Cf.R[i],Cf.U[i],Cf.V[i]]),T=BigInt(Cf.D);
 const xx=p=>{
  const m=[0n,0n,0n],d=[1n,1n,1n];
  for(let j=0;j<p.length;j++){const i=j%3;m[i]=2n*m[i]+BigInt(p[j]);d[i]*=2n;}
  const a=lo.map((z,i)=>BigInt(z)*d[i]+BigInt(hi[i]-z)*m[i]);
  const b=hi.map((z,i)=>a[i]+BigInt(z-lo[i]));
  const u=d.map(x=>T*x);
  return [a,b,u];
 };
 const gt=(a,u)=>100n*a[0]*(u[1]*u[2]+a[1]*u[2]+a[2]*u[1])>=171n*u[0]*u[1]*u[2];
 const f=p=>{
  const [a,b,u]=xx(p);
  if(gt(a,u))return 'tilt';
  if(8n*b[1]<=u[1]&&8n*b[2]<=u[2])return 'side';
  return '';
 };
 f.impossible=p=>{const [a,b,u]=xx(p);return !gt(b,u)&&(8n*a[1]>u[1]||8n*a[2]>u[2]);};
 return f;
}
function transCtrl(ctr){
 return ctr.map(c=>c.map((x,i)=>{const r=Math.floor(i/36),u=Math.floor(i/6)%6,v=i%6;return c[it(r,v,u)];}));
}
function covBox(rows,tag){
 const C=tag.cfg,p=tag.p.map(([a,b])=>[a.map(BigInt),BigInt(b)]);
 const e=tag.facet?faceStripped(rows,p):stripped(rows,p);
 return shrink(C,rows,p,e);
}

const fs=require('node:fs'),path=require('node:path');
const newPrefix='2026-12-07-1422Z-sylvester-';
const oldPrefix='2026-12-07-1352Z-sylvester-';
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
const fmt=x=>x.map(String).join('/');
const assert=(c,label)=>{if(!c)throw Error(label);};

const r0=[8699n,500000n];
function tetra(piNum,piDen){
 const a=BigInt(piNum),b=BigInt(piDen);
 return [13n*15015n*b*b-720n*a*a,720n*15015n*b*b];
}
assert(gt(...tetra(355,113),...r0)&&gt(87n,5000n,...tetra(333,106)),'tetrahedron bracket');


function convA(A,B){
 const v=new Map();
 for(const [a,x] of A)for(const [b,y] of B){
  const k=a+b;v.set(k,(v.get(k)||0n)+x*y);
 }
 return v;
}
function addA(A,B){
 for(const [a,x] of B)A.set(a,(A.get(a)||0n)+x);
}
const ucode=i=>((i>>3)+((i>>2)&1))*36+((i>>1)&1)*6+(i&1);
function ft(rows,c){
 const P=new Map();
 for(const [i,g] of rows.entries()){const k=ucode(i);P.set(k,(P.get(k)||0n)+c(g,i));}return P;
}
function independentTest(rows,p){
 const y=tensorJoint(rows,p);
 const W=[0,1,2].map(j=>ft(rows,g=>g.W[j]));
 const norm=p[0][1]/rows[0].L;
 for(let i=0;i<rows.length;i++)assert(p[i][1]===norm*rows[i].L,'raw matching uses single H');
 let result=new Map();
 for(let k=0;k<ids.length;k++){
  const j=ids[k],z=[j%5,Math.floor(j/5)%5,Math.floor(j/25)];
  let q=ft(rows,(g,i)=>p[i][0][k]);
  for(let h=0;h<3;h++)for(let r=0;r<z[h];r++)q=convA(q,W[h]); 
  addA(result,q);
 }
 let L=ft(rows,g=>g.L),D=L;
 for(let i=1;i<5;i++)D=convA(D,L);
 let common=1n;
 for(let i=0;i<=10;i++)for(let j=0;j<=5;j++)for(let k=0;k<=5;k++){const f=C(10,i)*C(5,j)*C(5,k);common=lcm(common,f);}
 for(let i=0;i<=10;i++)for(let j=0;j<=5;j++)for(let k=0;k<=5;k++){
  const b=it(i,j,k),c=common/(C(10,i)*C(5,j)*C(5,k));
  assert(y.pn[b]===120n*c*result.get(b)&&y.pd[b]===120n*norm*c*D.get(b),'independent convolution tensor');
 }
}

function geomKey(g){return g.vs.flat().join('/');}
function geomStudy(){
 const C=new Map();
 return (g,m,n,fn)=>{
  const key=[geomKey(g),m,n,fn.name].join(':');const o=C.get(key);
  if(o){assert(o[1]%o[2]===0n,'cache units');return [o[0],o[1]/o[2]*g.L];}
  const p=fn(g,m,n);C.set(key,[...p,g.L]);return p;
 };
}
function calc(rows,p,m,n,inds,cache){
 const x={};for(const i of inds)x[i]=cache(rows[i],m,n,capOnly);
 return upgradePoly(rows,p,x);
}
function dominates(p,q,tag){
 // p is the archived conservative upper. Independent rigorous upper q must be no greater componentwise.
 for(let i=0;i<p.length;i++)for(let j=0;j<p[i][0].length;j++){
  if(gt(q[i][0][j],q[i][1],p[i][0][j],p[i][1]))throw Error('geometry certificate '+tag+' '+i+'/'+j);
 }
}
const dec=v=>v.map(([a,b])=>[a.map(BigInt),BigInt(b)]);
const cache=geomStudy();

const full=process.argv.includes('--full');
const compare=process.argv.includes('--compare-receipts');
const receipt=!full||compare;
const known=['midpoint','angular','high','lowv','upper','origin','asymearly','asymlate','late-low'];
const chosen=process.argv.find(x=>x.startsWith('--case='))?.slice(7).split(',')||known;
for(const x of chosen)assert(known.includes(x),'unknown case '+x);
const take=k=>chosen.includes(k);
const pure=(rows,m,n)=>rows.map(g=>cache(g,m,n,purePoly));
function diagnosed(p,q,name){
 if(!compare)return;
 try{dominates(p,q,name);console.log('DOMINATES RECEIPT',name);}
 catch(e){console.log('DIFFERS FROM RECEIPT',name,e.message);}
}
if(take('midpoint')){
 const ar=[midG(0,20,1,2),midG(8,20,1,2)];
 const ap=receipt?dec(read(newPrefix+'shore-anchor-receipt.json').anchor.p):null;
 const fresh=full?calc(ar,pure(ar,7,4),11,5,[0,1],cache):null;
 if(full)diagnosed(ap,fresh,'midpoint');
 const oo=midCoeff(...ar,...(full?fresh:ap)),bound=oo.control.max;
 assert(!gt(...bound,8339n,500000n),'J_lo minus gamma');
 console.log('PASS exact midpoint upper',fmt(bound));
}
const standard=()=>read(oldPrefix+'tied-bernstein-receipt.json');
const top=()=>read(oldPrefix+'tied-bernstein-receipt-upper.json');
const basic={
 angular:{cfg:{R:[0,12],U:[8,20],V:[0,20],D:20},file:()=>standard().angular,counts:[1,0,0,0]},
 high:{cfg:{R:[12,20],U:[8,15],V:[3,13],D:20},file:()=>standard().high,counts:[6,5,0,0],refine:[[12,5,[12,13,14,15]]]},
 lowv:{cfg:{R:[12,20],U:[8,15],V:[0,3],D:20},file:()=>standard().lowv,counts:[1,0,0,0],refine:[[11,5,[0,4]],[12,5,[8,10,12,13,14,15]]]},
 upper:{cfg:{R:[12,15],U:[13,20],V:[13,20],D:20},file:()=>top().upper,counts:[30,30,0,0]},
};
const dc=(p,c,g)=>c.reduce((q,[m,n,idx])=>calc(g,q,m,n,idx,cache),p);
for(const [name,V] of Object.entries(basic)){
 if(!take(name))continue;
 const C=V.cfg,g=boxRows(C.R,C.U,C.V,C.D),p=receipt?dec(V.file()):null;
 const q=full?dc(pure(g,7,4),V.refine||[],g):p;
 if(full)diagnosed(p,q,name);
 independentTest(g,q);
 const x=stripped(g,q),o=guardAudit(x.P,x.D,boxGuard(C),15);
 assert(!o.budget&&o.X.length+o.U.length===0,name+' full coverage');
 if(!full)assert(o.counts.join('/')===V.counts.join('/'),name+' receipt partition');
 console.log('PASS',name,o.nodes,o.counts.join('/'));
}
const fr=(id)=>()=>read(oldPrefix+'coverage-'+id+'.json').p;
const scope=[
 {name:'origin',cfg:{R:[0,12],U:[0,8],V:[0,8],D:20},file:fr('origin'),trim:{R:[0,120],U:[27,80],V:[0,80],D:200},counts:[2,0,12,0,0]},
 {name:'asymearly',cfg:{R:[12,16],U:[15,20],V:[0,13],D:20},file:fr('asymearly'),counts:[0,1,6,0,0]},
 {name:'asymlate',cfg:{R:[16,20],U:[15,20],V:[0,13],D:20},file:fr('asymlate'),counts:[0,5,5,0,0],refine:[[12,5,[8,10,12,13,14]]]},
 {name:'late-low',cfg:{R:[24,40],U:[5,16],V:[0,16],D:40},file:()=>read(newPrefix+'shore-late-low-receipt.json').p,counts:[0,0,1,0,0],refine:[[11,5,Array.from({length:16},(_,i)=>i)]]},
];
for(const v of scope){
 const {name,cfg:C,trim:T}=v;if(!take(name))continue;
 const g=boxRows(C.R,C.U,C.V,C.D),p=receipt?dec(v.file()):null;
 const q=full?dc(pure(g,7,4),v.refine||[],g):p;
 if(full)diagnosed(p,q,name);
 assert(BigInt(C.D-C.R[0])*BigInt(C.U[1])*5n<=2n*BigInt(C.D)**2n,'lambda scope '+name);
 independentTest(g,q);
 const x=faceStripped(g,q),data=shrink(C,g,q,x);
 const o=compound(T?trim(data,C,T):data,boxGuard(T||C),15);
 assert(o.X.length+o.U.length===0,name+' full coverage');
 if(!full)assert(o.counts.join('/')===v.counts.join('/'),name+' receipt partition');
 console.log('PASS',name,o.n,o.counts.join('/'));
}
// Closed chart exhaustion, without using any mesh or volume accounting.
assert(7n*200n>=50n*27n,'transverse collar overlaps origin');
assert(3n*(20n+13n+13n)*100n>=171n*4n*20n,'upper angular cells meet tilted guard');
if(known.every(take))console.log('PASS all prism boxes; combine with the independent weighted transverse and tilted cut checkers');

