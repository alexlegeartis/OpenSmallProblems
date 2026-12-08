"use strict";
const assert=require("node:assert/strict");
const n=10, E=45;
const index=Array.from({length:n},()=>Array(n).fill(-1));
for(let u=0,e=0;u<n;++u)for(let v=u+1;v<n;++v)index[u][v]=index[v][u]=e++;
const ids=[...Array(n).keys()];
const quads=[];
for(let a=0;a<n;++a)for(let b=a+1;b<n;++b)for(let c=b+1;c<n;++c)for(let d=c+1;d<n;++d){
 const x=index[a][c],y=index[b][d];
 quads.push([x,y,index[a][b],index[c][d]],[x,y,index[a][d],index[b][c]]);
}
function patterns(pin, tracks) {
  const out=[],c=Array(n).fill(-1),v=ids.filter(i=>i!==pin);
  function emit(){
    const eq=[],neq=[],lt=[];let mask=0n;
    for(let i=0;i<v.length;++i)for(let j=i+1;j<v.length;++j){
      const u=v[i],w=v[j],a=index[pin][u],b=index[pin][w];
      if(c[u]===c[w]){
        eq.push([a,b]);
        mask|=1n<<BigInt(2*index[u][w]+(!(u<pin&&pin<w)?1:0));
      }else{
        neq.push([a,b]);
        if(tracks)lt.push(c[u]<c[w]?[a,b]:[b,a]);
      }
    }
    out.push({pin,eq,neq,lt,mask});
  }
  if(!tracks){
    function add(i,r){if(i===v.length)return emit();for(let x=0;x<=Math.min(r,3);++x){
      c[v[i]]=x;add(i+1,Math.max(r,x+1));
    }}
    add(0,0);
  }else{
    function tracksAt(i){
      if(i===tracks.length){
        const w=v.filter(j=>c[j]<0);
        function free(j){if(j===w.length)return emit();for(let x=0;x<4;++x){c[w[j]]=x;free(j+1);}c[w[j]]=-1;}
        free(0);
        return;
      }
      const track=tracks[i];
      function labels(j,from){
        if(j===track.length)return tracksAt(i+1);
        for(let x=from;x<=4-track.length+j;++x){c[track[j]]=x;labels(j+1,x+1);}
        c[track[j]]=-1;
      }
      labels(0,0);
    }
    tracksAt(0);
  }
  return out;
}
function examine(rows, base, mask){
  // Union by relabeling, independent of the primary checker's disjoint-set code.
  const cc=Int32Array.from({length:E},(_,i)=>i);
  for(const r of rows)for(const [a,b] of r.eq)if(cc[a]!==cc[b]){
     const first=cc[a],old=cc[b]; for(let j=0;j<E;++j)if(cc[j]===old)cc[j]=first;
  }
  for(const r of rows)for(const [a,b] of r.neq)if(cc[a]===cc[b])return false;
  const g=Array.from({length:E},()=>new Set());
  const lt=(a,b)=>g[cc[a]].add(cc[b]);
  for(const [a,b] of base)lt(a,b);
  for(const r of rows)for(const [a,b] of r.lt)lt(a,b);
  for(const [a,b,c,d] of quads){
    if(cc[a]===cc[c])lt(d,b);
    if(cc[a]===cc[d])lt(c,b);
    if(cc[b]===cc[c])lt(d,a);
    if(cc[b]===cc[d])lt(c,a);
  }
  // DFS reachability; any cycle rejects the candidate.
  const reach=Array(E).fill(null), active=new Uint8Array(E);
  function walk(i){
    if(active[i])return null;
    if(reach[i])return reach[i];
    active[i]=1;
    const set=new Set();
    for(const j of g[i]){
      const tails=walk(j);
      if(!tails)return null;
      set.add(j); for(const k of tails)set.add(k);
    }
    active[i]=0; return reach[i]=set;
  }
  for(let i=0;i<E;++i)if(!walk(i))return false;
  const le=(a,b)=>cc[a]===cc[b]||reach[cc[a]].has(cc[b]);
  for(const [a,b,c,d] of quads)if((le(a,c)&&le(b,d))||(le(a,d)&&le(b,c)))return false;
  // Compute the longest strict chain in each row by recursion on the DAG.
  for(let p=0;p<n;++p){
    const R=new Set(ids.filter(i=>i!==p).map(i=>cc[index[p][i]]));
    const dp=Array(E).fill(0);
    function longest(i){
      if(dp[i])return dp[i];
      let best=1;
      for(const j of reach[i])if(R.has(j))best=Math.max(best,1+longest(j));
      return dp[i]=best;
    }
    for(const i of R)if(longest(i)>=5)return false;
  }
  return true;
}
for(const sizes of [[4,4,2],[4,3,3]]){
  let offset=0;
  const caps=sizes.map(l=>{const C=Array.from({length:l+1},(_,i)=>(i+offset)%n);offset+=l;return C;});
  const base=[];
  for(const cap of caps)for(let i=0;i<cap.length;++i)for(let j=i+1;j<cap.length;++j)for(let k=j+1;k<cap.length;++k){
    const [u,v,w]=[cap[i],cap[j],cap[k]];
    base.push([index[u][v],index[u][w]],[index[v][w],index[u][w]]);
  }
  const P=caps.map((cap,i)=>patterns(cap[0],[caps[(i+2)%3].slice(0,-1).reverse(),cap.slice(1)]));
  P.sort((a,b)=>a.length-b.length);
  P.push(patterns(1,null));
  const counts=Array(P.length).fill(0);
  function check(k,r,mask){
    if(k===P.length)return;
    for(const row of P[k]){
      if(mask&row.mask)continue;
      r.push(row);
      if(examine(r,base,mask|row.mask)){
        ++counts[k];check(k+1,r,mask|row.mask);
      }
      r.pop();
    }
  }
  check(0,[],0n);
  assert.deepEqual(counts,sizes[1]===4?[3,81,5,0]:[39,324,73,0]);
  console.log(sizes.join("+"),P.map(x=>x.length).join("/"),counts.join("/"));
}
