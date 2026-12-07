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
function gLowerAt(point,n){
 const [num,den]=[point.num.map(BigInt),BigInt(point.den)],S=lcm(4n*BigInt(n),den),P=num.map(x=>x*(S/den));
 const V=centers(n).map(t=>t.slice(1).map(x=>BigInt(x)*(S/(4n*BigInt(n))))),N=BigInt(V.length);
 let jtot=0n;
 for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++){
  const [a,b,c]=V[i].map((x,k)=>x-P[k]),[d,e,f]=V[j].map((x,k)=>x-P[k]);
  const [x,y,z]=[b*f-c*e,c*d-a*f,a*e-b*d],g=-x*P[0]-y*P[1]-z*P[2];
  jtot+=2n*ea4Lo(g,g+x*S,g+y*S,g+z*S);
 }
 return [jtot,SCALE*N*N*S**3n];
}
function weightedLower(m,n){
 let sum=0n,W=0n;const B=1n<<40n;
 for(const X of faceWeighted(m)){
  const [a,b]=gLowerAt(X,n);sum+=BigInt(X.S)*(a*B/b);W+=BigInt(X.S);
 }
 if(W!==2n*BigInt(m)**3n)throw Error('weighted face mass');
 const d=gcd(sum,W*B);
 return [sum/d,W*B/d];
}


function clippedLower(a,b,m,n){
 const A=BigInt(a),B=BigInt(b),M=BigInt(m), den=6n*B*M;
 // q=2a/(3b), delta=q/[2(1-q)]. Coordinates: q/2=a/(3b);
 // y= (1-q) t' ranges from q/2 to 1-3q/2.
 const low=2n*A*M,hi=(6n*B-6n*A)*M, tfix=2n*A*M, rem=den-4n*A*M;
 // rem actually coordinate y+z = den*(1-q); yes.
 const pts=[low,hi],weights=[A*M,A*M];
 for(let j=0n;j<M;j++){pts.push(low+(hi-low)*(2n*j+1n)/(2n*M));weights.push(3n*B-4n*A);}
 const S=1n<<40n;let acc=0n;
 for(let j=0;j<pts.length;j++){const [x,y]=gLowerAt({num:[tfix,pts[j],rem-pts[j]],den},n);acc+=weights[j]*(x*S/y);}
 const d=weights.reduce((x,y)=>x+y)*S;return [acc,d];
}


const G=(a,b=1n)=>{
 a=BigInt(a);b=BigInt(b);if(!b)throw Error('division by zero');if(b<0n){a=-a;b=-b;}
 const d=gcd(a<0n?-a:a,b);return [a/d,b/d];
};
const add=([a,b],[c,d])=>G(a*d+b*c,b*d),neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>G(a*c,b*d),div=([a,b],[c,d])=>G(a*d,b*c);
const pow=([a,b],j)=>G(a**BigInt(j),b**BigInt(j));
const hi=([a,b],[c,d])=>a*d>c*b;
function qMoment(a,h){
 const aa=mul(a,h),x=div(aa,add(sub(G(1),h),aa));
 const p0=sub(mul(G(3),pow(x,2)),mul(G(2),pow(x,3)));
 const n0=sub(mul(G(2),pow(x,3)),mul(G(3,2),pow(x,4)));
 if(!hi(G(1),a))return [p0,div(n0,p0)];
 const c=div(mul(G(6),a),mul(sub(G(1),a),sub(G(1),h)));
 const P=z=>add(sub(mul(h,z),div(mul(add(G(1),h),pow(z,2)),G(2))),div(pow(z,3),G(3)));
 const N=z=>add(sub(div(mul(h,pow(z,2)),G(2)),div(mul(add(G(1),h),pow(z,3)),G(3))),div(pow(z,4),G(4)));
 const p=add(p0,mul(c,sub(P(h),P(x))));
 return [p,div(add(n0,mul(c,sub(N(h),N(x)))),p)];
}
function transverse(A,H){
 const [P,q]=qMoment(A,H),M=div(H,sub(G(1),H));
 if(!hi(G(1),A)){
  if(hi(M,G(1,4)))throw Error('shape derivative');
 }else if(hi(mul(A,pow(add(G(1),M),5)),pow(add(G(1),mul(A,M)),5)))throw Error('weighted convexity');
 const [R,S]=mul(G(3,2),q);
 const g=G(...clippedLower(R,S,8,7));
 const D=add(G(1,3),G(7,3840)),p2=pow(sub(G(1),q),2);
 const g2=div(sub(G(1),mul(sub(G(1),D),p2)),G(12)),J=G(87,5000);
 const b=sub(mul(G(3,2),g2),mul(G(5,2),mul(J,sub(G(1),P))));
 const Rb=sub(sub(g,mul(G(5,4),J)),hi(b,G(0))?mul(P,b):G(0));
 return {A,H,P,q,g,g2,R:Rb,ok:hi(Rb,G(0))};
}
const inputs=[[1,1,7,50]];
const res=inputs.map(([a,b,h,k])=>transverse(G(a,b),G(h,k)));
if(res.some(r=>!r.ok))throw Error('transverse atlas positivity');
if(!hi(res[0].R,G(18,1000000)))throw Error('absolute 7/50 collar margin');
console.log('PASS exact weighted transverse atlas',JSON.stringify(res,(k,v)=>typeof v==='bigint'?String(v):v));

