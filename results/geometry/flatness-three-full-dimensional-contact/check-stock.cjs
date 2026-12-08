'use strict';
// Exact integer certificate for finite empty contact stock in dimension three.
// Arithmetic magnitudes are <2^53. Run: node flatness3-cayley-check.cjs
const assert=require('node:assert/strict');
const numerator=46, denominator=125, M=14;
const O=[0,0], E=[1,0], F=[0,1];
const point=[O], segment=[O,E], triangle=[O,E,F], square=[O,E,F,[1,1]];
assert(4*denominator**2 < 30*numerator**2);
assert(707**2 < 2*500**2 && 400**2 < 3*231**2);
assert(632*3414 > 2155*1000);
const gcd=(x,y)=>y===0?Math.abs(x):gcd(y,x%y);
const cmp=(u,v)=>u[0]-v[0]||u[1]-v[1];
const minus=(u,v)=>u.map((x,i)=>x-v[i]);
const plus=(u,v)=>u.map((x,i)=>x+v[i]);
const det2=(u,v)=>u[0]*v[1]-u[1]*v[0];
const orient=(a,b,c)=>det2(minus(b,a),minus(c,a));
function hull(P){
  const p=[...new Map(P.map(x=>[x.join(','),x])).values()].sort(cmp);
  if(p.length<=1)return p;
  function half(q){
    const H=[];
    for(const v of q){
      while(H.length>=2&&orient(H.at(-2),H.at(-1),v)<=0)H.pop();
      H.push(v);
    }
    return H.slice(0,-1);
  }
  return [...half(p),...half(p.slice().reverse())];
}
const pair=(A,B,fn)=>A.flatMap(a=>B.map(b=>fn(a,b)));
function doubleArea(H){
  return H.reduce((s,a,i)=>s+det2(a,H[(i+1)%H.length]),0);
}
function fixed(A,B){
  const D=hull([...pair(A,A,minus),...pair(B,B,minus)]);
  if(D.length<3)return null;
  // Claimed candidates must pass Minkowski's necessary area test.
  if(numerator**2*doubleArea(D)>8*denominator**2)return null;
  const R=[0,1].map(i=>Math.floor(numerator*Math.max(...D.map(a=>a[i]))/denominator));
  // Closed inclusion in (46/125)D, checked by oriented sides.
  for(let x=0;x<=R[0];x++)for(let y=x===0?1:-R[1];y<=R[1];y++){
    const p=[denominator*x,denominator*y];
    if(D.every((a,i)=>det2(minus(D[(i+1)%D.length],a),minus(p,a.map(z=>numerator*z)))>=0))return null;
  }
  const twice6V=doubleArea(hull(A))+doubleArea(hull(B))+doubleArea(hull(pair(A,B,plus)));
  assert(twice6V%2===0);
  const Q=[...A.map(u=>[...u,0]),...B.map(u=>[...u,1])];
  return [Q,twice6V/2];
}
const raw=new Map();
function offer(group,A,B){
  if(!raw.has(group))raw.set(group,[]);
  const t=fixed(A,B);
  if(t)raw.get(group).push(t);
}
const V=[];
for(let x=-M;x<=M;x++)for(let y=-M;y<=M;y++)if(gcd(x,y)===1)V.push([x,y]);
for(const [key,A] of [['T',triangle],['Q',square]]){
  offer(key+'+P',A,point);
  for(const u of V){
    offer(key+'+S',A,[O,u]);
    for(const v of V)if(Math.abs(det2(u,v))===1){
      offer(key+'+T',A,[O,u,v]);
      if(key==='Q')offer('Q+Q',A,[O,u,v,plus(u,v)]);
    }
  }
}
for(let b=1;b<=M;b++)for(let a=0;a<b;a++)if(gcd(a,b)===1)offer('S+S',segment,[O,[a,b]]);
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
const tr=(a,b,c)=>dot(a,cross(b,c));
function matFlag(P,fn){
  for(let i=0;i<P.length;i++)for(let j=0;j<P.length;j++)if(j!==i)
    for(let k=0;k<P.length;k++)if(k!==i&&k!==j)
      for(let l=0;l<P.length;l++)if(l!==i&&l!==j&&l!==k){
        const p=P[i], a=minus(P[j],p), b=minus(P[k],p), c=minus(P[l],p);
        const d=tr(a,b,c);
        if(d&&fn(p,a,b,c,d))return true;
      }
  return false;
}
const cmp3=(a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2];
function canonicalSpanning(P){
  let best=null;
  matFlag(P,(p,a,b,c,d)=>{
    if(Math.abs(d)!==1)return false;
    const l=cross(b,c),m=cross(c,a),n=cross(a,b);
    const y=P.map(v=>minus(v,p)).map(v=>[dot(v,l)/d,dot(v,m)/d,dot(v,n)/d]).sort(cmp3);
    const s=JSON.stringify(y);
    if(best===null||s<best)best=s;
    return false;
  });
  return best;
}
function equivalentTetra(P,Q){
  const p=P[0],a=minus(P[1],p),b=minus(P[2],p),c=minus(P[3],p),d=tr(a,b,c);
  const l=cross(b,c),m=cross(c,a),n=cross(a,b);
  return matFlag(Q,(q,A,B,C,D)=>Math.abs(d)===Math.abs(D)&&A.every((_,i)=>
    l.every((__,j)=>(A[i]*l[j]+B[i]*m[j]+C[i]*n[j])%d===0)));
}
const span=new Set(), non=[];
const maxima={ 'T+P':1,'T+S':14,'T+T':15,'Q+P':2,'Q+S':15,'Q+T':16,'Q+Q':17,'S+S':13 };
const expected={ 'T+P':1,'T+S':120,'T+T':696,'Q+P':1,'Q+S':80,'Q+T':456,'Q+Q':296,'S+S':20 };
for(const [key,P] of raw){
  const max=Math.max(...P.map(z=>z[1]));
  assert.equal(max,maxima[key]); assert.equal(P.length,expected[key]);
  for(const [p,v] of P){
    const c=canonicalSpanning(p);
    if(c!==null)span.add(c);
    else{
      assert.equal(key,'S+S'); assert.equal(p.length,4);
      if(!non.some(q=>equivalentTetra(p,q)))non.push(p);
    }
  }
  console.log(key, P.length, max);
}
assert.equal(raw.size,8);assert.equal(span.size,53);assert.equal(non.length,9);
console.log('53 spanning and 9 nonspanning candidate classes; normalized volume <=17.');
if(process.argv.includes('--objects')){
  console.log(JSON.stringify({spanning:[...span].sort().map(x=>JSON.parse(x)),nonspanning:non},null,2));
}

