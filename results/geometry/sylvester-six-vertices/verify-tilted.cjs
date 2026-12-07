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
function centers(m){const cc=[],pms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
for(let a=0;a<m;a++)for(let b=a;b<m;b++)for(let c=b;c<m;c++)for(const pm of pms){let p=[a,b,c];const pp=[p.slice()];for(const i of pm){p[i]++;pp.push(p.slice());}if(!pp.every(p=>p[0]<=p[1]&&p[1]<=p[2]))continue;
const [x,y,z]=pp.reduce((u,v)=>u.map((t,i)=>t+v[i]),[0,0,0]);cc.push([x,y-x,z-y,4*m-z]);}
if(cc.length!==m**3)throw Error('centers count');
return cc;}

function triangleCells(m){const out=[];
for(let x=0;x<m;x++)for(let y=0;y<m-x;y++){out.push([[x,y],[x+1,y],[x,y+1]]);if(x+y<m-1)out.push([[x+1,y],[x,y+1],[x+1,y+1]]);}
if(out.length!==m*m)throw Error('triangle');
return out;}
function faceWeighted(m){return triangleCells(m).map(vs=>{
 const ws=vs.map(([x,y])=>x+y), S=ws.reduce((x,y)=>x+y,0);
 const num=[0,0,0]; for(let i=0;i<3;i++){const [x,y]=vs[i],z=m-x-y;const uu=[3*x+z,3*y+z,z];for(let j=0;j<3;j++)num[j]+=(S+ws[i])*uu[j];}
 return {S,num,den:12*m*S};});
}


function tiltedG1Vec(m,qs){
 const P=centers(m).map(t=>t.slice(1).map(BigInt)), S=4n*BigInt(m),count=BigInt(P.length);
 const ratios=qs.map(row=>row.map(BigInt)),res=Array(qs.length).fill(0n);
 for(let i=0;i<P.length;i++){const [x,y,z]=P[i];
  for(let j=i+1;j<P.length;j++){const [a,b,c]=P[j].map((d,k)=>d-P[i][k]);
   for(let k=j+1;k<P.length;k++){
    const [a0,b0,c0]=P[k].map((d,h)=>d-P[i][h]);
    const [X,Y,Z]=[b*c0-c*b0,c*a0-a*c0,a*b0-b*a0],D=X*x+Y*y+Z*z;
    if(!(X||Y||Z))continue;
    for(let j=0;j<ratios.length;j++){const [n,n1,n2,d]=ratios[j], K=d*D;res[j]+=ea4Lo(K,K-n*S*X,K-n1*S*Y,K-n2*S*Z);}
   }
  }
 }
 return res.map((a,i)=>[6n*a,SCALE*S**3n*count**3n*ratios[i][3]]);
}

function assert(ok,tag){if(!ok)throw Error(tag);}
const f=(n,d=1n)=>{const A=BigInt(n),B=BigInt(d),g=gcd(A<0n?-A:A,B);return[A/g,B/g];};
const add=(a,b)=>f(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const sub=(a,b)=>add(a,[-b[0],b[1]]);
const mul=(a,b)=>f(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>f(a[0]*b[1],a[1]*b[0]);
const pow=(a,n)=>f(a[0]**BigInt(n),a[1]**BigInt(n));
const gt=(a,b)=>a[0]*b[1]>b[0]*a[1];
const Ju=f(87,5000),J5=mul(Ju,f(5,4));
const a0=f(123,100),a1=f(126,100),a2=f(129,100);
const p25=f(25,1000),p44=f(44,1000),p58=f(58,1000);
const targets=[
 [a0,f(0),pow(f(41,100),3),0],
 [a1,f(0),p25,3],
 [a1,p25,pow(f(42,100),3),1],
 [a2,f(0),p25,4],
 [a2,p25,p44,5],
 [a2,p44,p58,6],
 [a2,p58,pow(f(43,100),3),2],
];
const skew=[
 [a0,a1,p25,f(17,100),f(19,100)],
 [a1,a2,p25,f(83,500),f(37,200)],
 [a1,a2,p44,f(148,625),f(1,4)],
 [a1,a2,p58,f(37,125),f(31,100)],
];
function R(A,p,G){const P=[5,-10,10,-5,1].reduce((a,b,i)=>add(a,mul(f(b),pow(p,i))),f(0));return sub(sub(mul(f(4),G),mul(mul(f(3,28),A),p)),mul(Ju,P));}
function replay(values){
 let lowest=f(1),w;
 for(let i=0;i<skew.length;i++){const [lo,hi,p,m,M]=skew[i];
 assert(gt(mul(pow(m,2),sub(lo,mul(f(2),m))),p),'min '+i);
 const t=div(sub(hi,lo),sub(f(3),lo));
 assert(gt(M,add(m,mul(t,sub(f(1),m)))),'shadow min '+i);}
 for(let i=0;i<targets.length;i++){
  const [A,lo,hi,k]=targets[i], G=values[k];
  assert(gt(G,Ju),'convex continuation '+i);
  assert(gt(f(1,8),hi),'polynomial range');
  for(const p of [lo,hi]){const q=R(A,p,G);assert(gt(q,f(0)),'R '+i);
  if(gt(lowest,q)){lowest=q;w=[i,p,q]}}}
 return {lowest,w};
}

const shapes=[[41,41,41,100],[42,42,42,100],[43,43,43,100],[38,107,107,200],[74,221,221,400],[100,208,208,400],[124,196,196,400]];
const pinned=[["126838964265862440","5805456627230310400"],["125458675975931016","5805456627230310400"],["124098647500337034","5805456627230310400"],["256370583439785960","11610913254460620800"],["508788912041644956","23221826508921241600"],["503118637115709960","23221826508921241600"],["499414773359608092","23221826508921241600"]];
const calc=tiltedG1Vec(7,shapes);
for(let i=0;i<calc.length;i++)assert(calc[i].map(String).join('/')===pinned[i].join('/'),'exact quadrature '+i);
const out=replay(calc);
assert(out.lowest.map(String).join('/')==='7494635671374412360971/632744557760000000000000000','pinned minimum');
console.log('PASS seven deterministic lower integrals and fourteen strict reciprocal-volume comparisons.');

