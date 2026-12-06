'use strict';
// Exact finite-field replay of the determinant used in the proof.
// Exhaustive for k=2,3,4; actual theorem is symbolic for all k.
const assert=require('node:assert/strict');
const isPrime=n=>n>=2&&Array.from({length:Math.floor(Math.sqrt(n))-1},(_,i)=>i+2).every(d=>n%d);
const chooseP=k=>{for(let p=2*k+1;;p++)if(p%4===3&&isPrime(p))return p;};
function field(p){
  const mod=x=>((x%p)+p)%p;
  const f=(a,b=0)=>[mod(a),mod(b)];
  const diff=([a,b],[c,d])=>f(a-c,b-d);
  const mul=([a,b],[c,d])=>f(a*c-b*d,a*d+b*c);
  const nz=([a,b])=>!!(a||b);
  const inv=([a,b])=>{
    const d=mod(a*a+b*b); assert(d!==0);
    let u=1;while(mod(d*u)!==1)u++;
    return f(a*u,-b*u);
  };
  return {mod,f,diff,mul,nz,inv};
}
function experiment(k){
  const p=chooseP(k), {mod,f,diff,mul,nz,inv}=field(p);
  const r=Math.ceil((k-2)/2),s=Math.floor((k-2)/2);
  assert.equal(Math.max(2*r,2*s+1),k-1);
  function rank(rows){
    const a=rows.map(row=>row.slice()); let j=0;
    for(let i=0;i<k&&j<k;i++){
      const pivot=a.findIndex((row,l)=>l>=j&&nz(row[i]));
      if(pivot<0)continue;
      [a[j],a[pivot]]=[a[pivot],a[j]];
      const iv=inv(a[j][i]);
      for(let l=j+1;l<k;l++)if(nz(a[l][i])){
        const u=mul(a[l][i],iv);
        for(let q=i;q<k;q++)a[l][q]=diff(a[l][q],mul(u,a[j][q]));
      }
      j++;
    }
    return j;
  }
  const tau=Array.from({length:k},(_,i)=>mod((i+1)**2));
  assert.equal(new Set(tau).size,k);
  function row(t,z){
    const v=[1]; for(let j=1;j<=r;j++)v.push(mod(v[j-1]*t));
    return [...v.slice(0,s+1).map(a=>mul(f(a),z)),...v.map(a=>f(-a))];
  }
  assert.equal(rank(tau.map(t=>row(t,f(1)))),r+1);
  assert.equal(rank(tau.map(t=>row(t,f(t)))),Math.max(r,s+1)+1);
  if(k>4)return {k,p,tuples:0};
  const slopes=Array.from({length:p},(_,i)=>[1,i]).concat([[0,1]]);
  const rows=tau.map((t,j)=>slopes.map(([a,b])=>{
    // Reduction S,I -> I, I²=-1: w_j -> 2(j+1), bar(w_j) -> 2.
    const z=mul(f(j+1),mul(f(a,b),inv(f(a,-b))));
    assert.equal(mod(z[0]**2+z[1]**2),t);
    return row(t,z);
  }));
  let tuples=0;
  function rec(a){
    if(a.length===k){ assert.equal(rank(a),k); tuples++; return; }
    for(const v of rows[a.length])rec(a.concat([v]));
  }
  rec([]);
  assert.equal(tuples,(p+1)**k);
  return {k,p,tuples};
}
const result=Array.from({length:15},(_,i)=>experiment(i+2));
console.log(JSON.stringify({exhaustive:result.slice(0,3),total:result.reduce((a,x)=>a+x.tuples,0),rank_checks_k:result.map(x=>x.k)}));
