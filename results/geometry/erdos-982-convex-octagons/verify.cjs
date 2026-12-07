'use strict';
// Node.js >=14. Exact finite checker for Erdős #982, n=8. No coordinates or input data.
const N=8, pairs=[], edge=Array.from({length:N},()=>Array(N).fill(-1));
for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)edge[i][j]=edge[j][i]=pairs.push([i,j])-1;
const dist=(i,j)=>edge[i][j];
const caps=[[0,1,2,3],[3,4,5,6],[6,7,0]];
const capsLess=[];
for(const C of caps)for(let i=0;i<C.length;i++)for(let j=i+1;j<C.length;j++)
 for(let k=j+1;k<C.length;k++) {
  const [a,b,c]=[C[i],C[j],C[k]];
  capsLess.push([dist(a,b),dist(a,c)],[dist(b,c),dist(a,c)]);
 }
const four=[];
for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)for(let k=j+1;k<8;k++)for(let l=k+1;l<8;l++){
 four.push([dist(i,k),dist(j,l),dist(i,j),dist(k,l)]);
 four.push([dist(i,k),dist(j,l),dist(i,l),dist(j,k)]);
}
function row(pin,colors,order=null){
 let eq=[], ne=[], lt=[], used=0n;
 for(let j=0;j<8;j++)for(let k=j+1;k<8;k++)if(j!==pin&&k!==pin){
  const p=[dist(pin,j),dist(pin,k)];
  if(colors[j]===colors[k]){
   eq.push(p);
   const side=j<pin&&pin<k?0:1;
   used|=1n<<BigInt(2*dist(j,k)+side);
  }else{
   ne.push(p);
   if(order)lt.push(colors[j]<colors[k]?p:[p[1],p[0]]);
  }
 }
 return {pin,colors:[...colors],eq,ne,lt,used};
}
function coloredContact(pin,anchor){
 // The three entries of anchor are in strictly increasing distance order.
 const known=Array(8).fill(-1);
 anchor.forEach((target,i)=>{known[target]=i;});
 const other=[...Array(8).keys()].filter(i=>i!==pin&&known[i]<0);
 const out=[];
 function rec(t){
  if(t===other.length){out.push(row(pin,known,true));return;}
  for(let c=0;c<3;c++){known[other[t]]=c;rec(t+1);}
 }
 rec(0);
 return out;
}
const B=[0,1,2].map(c=>row(3,[2,1,0,-1,0,1,2,c],true));
function unknownRow(pin){
 const j=[...Array(8).keys()].filter(i=>i!==pin), colors=Array(8).fill(-1),out=[];
 function visit(k,g){
  if(k===j.length){out.push(row(pin,colors));return;}
  for(let c=0;c<Math.min(3,g+1);c++){
   colors[j[k]]=c;visit(k+1,Math.max(g,c+1));
  }
 }
 visit(0,0);return out;
}
function consistent(R){
 let used=0n;const cl=[...Array(28).keys()];
 for(const v of R){
  if((used&v.used)!==0n)return null;
  used|=v.used;
  for(const [a,b] of v.eq)if(cl[a]!==cl[b]){
   const x=cl[a],y=cl[b];for(let i=0;i<28;i++)if(cl[i]===y)cl[i]=x;
  }
 }
 for(const v of R)for(const [a,b] of v.ne)if(cl[a]===cl[b])return null;
 const lt=Array.from({length:28},()=>Array(28).fill(false));
 const insert=(a,b)=>{lt[a][b]=true;};
 for(const [a,b] of [...capsLess,...R.flatMap(v=>v.lt)])insert(cl[a],cl[b]);
 // Each quad item means a+b>c+d, hence any common distance term can be cancelled.
 for(const F of four){
  const [a,b,c,d]=F.map(i=>cl[i]);
  if(a===c)insert(d,b);
  if(a===d)insert(c,b);
  if(b===c)insert(d,a);
  if(b===d)insert(c,a);
 }
 for(let k=0;k<28;k++)for(let i=0;i<28;i++)if(lt[i][k])
  for(let j=0;j<28;j++)if(lt[k][j])lt[i][j]=true;
 if(lt.some((r,i)=>r[i]))return null;
 const le=(a,b)=>a===b||lt[a][b];
 for(const Q of four){
  const [a,b,c,d]=Q.map(i=>cl[i]);
  if((le(a,c)&&le(b,d))||(le(a,d)&&le(b,c)))return null;
 }
 return {cl,lt};
}
const palette=[B,coloredContact(0,[1,2,3]),coloredContact(6,[5,4,3]),unknownRow(7)];
let rows=[[]],sizes=[1];
for(const P of palette){
 const next=[];
 for(const C of rows)for(const r of P){const D=[...C,r];if(consistent(D))next.push(D);}
 rows=next;sizes.push(rows.length);
}
function assert(b,msg){if(!b)throw Error(msg);}
assert(palette.map(P=>P.length).join('/')==='3/81/81/365','all patterns covered');
assert(sizes.join('/')==='1/3/51/194/2','state counts');
for(const R of rows){
 const {cl,lt}=consistent(R),e=(i,j)=>cl[dist(i,j)];
 const L=e(0,3);
 assert([e(0,4),e(0,6),e(2,6),e(3,6)].every(x=>x===L),'common length');
 const chain=[2,3,4,6].map(j=>e(1,j));
 assert(chain.slice(1).every((v,i)=>lt[chain[i]][v]),'strict chain of four lengths');
}
console.log('PASS Erdős #982 for n=8:',sizes.join('/'),'and both final states force d12<d13<d14<d16.');

