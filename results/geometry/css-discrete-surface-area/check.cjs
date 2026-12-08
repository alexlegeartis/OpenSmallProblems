"use strict";
const assert = require("node:assert/strict");
const R=[25,2,4,1,3,7,9,0,5,6,12,18,24];
const M=[30,6,6,10,10,10,10,15,30,30,30,30,30];
const A=M.map(m=>30/m), d=A.length-1;
const mod=(x,p)=>((x%p)+p)%p;
const sum=a=>a.reduce((s,z)=>s+z,0);
assert.equal(d,12); assert.equal(sum(A),30);
for(let k=0;k<30;k++){
  assert.equal(sum(R.map((r,i)=> +(mod(k-r,M[i])===0))),1);
  assert.equal(sum(R.map((r,i)=> mod(A[i]*(k-r),30))),180);
}
const x=R.slice(1).map((r,j)=>mod(A[j+1]*(R[0]-r),30));
assert.deepEqual(x,[25,15,12,6,24,18,20,20,19,13,7,1]);
assert.deepEqual(Array.from({length:29},(_,i)=>i+1).filter(j=>sum(A.map(a=>mod(a*j,30)))<=30),[1]);
console.log("PASS: all 30 ECS residues partitioned; all 30 post-jump sums are 180/30; literal last-covered point and terminality residues verified.");
