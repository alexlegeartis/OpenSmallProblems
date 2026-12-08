'use strict';
const assert = require('node:assert/strict');
const H = 'C1BE1E21CD63D295A7887A59';
const left = [...H].flatMap(c => (parseInt(c,16)+16).toString(2).slice(1).split('').map(x=>x==='1'?1n:-1n));
const p = [...left, ...[...left].reverse().map(x=>-x)];
assert.equal(p.length,192);
for (let k=0; k<=9; k++) {
  const sum=p.reduce((acc,a,i)=>acc+a*BigInt(i)**BigInt(k),0n);
  assert.equal(sum,k<9?0n:4575367231303680n);
}
let Q=p.slice();
for(let k=0;k<9;k++) {
  let partial=0n;
  Q=Q.map(a=>partial+=a);
  assert.equal(Q.pop(),0n);
}
const C=Q.reduce((s,a)=>s+(a<0n?-a:a),0n);
assert.equal(C,13797455208n);
const s=p.flatMap(a=>[a,-a]);
const n=385n, A=n*n, M=n-1n;
assert.equal(BigInt(s.length),M);
for(let k=0;k<=9;k++) assert.equal(s.reduce((acc,a,i)=>acc+a*BigInt(i)**BigInt(k),0n),0n);
let numerator=1n,denominator=1n;
s.forEach((a,i)=>{
  const z=A-4n*BigInt(i);
  numerator*=a===1n?z-4n:z;
  denominator*=a===1n?z:z-4n;
});
const m=numerator<denominator?numerator:denominator;
const diff=numerator+denominator-2n*m;
const fact10=3628800n;
const boundNum=C*2n**9n*fact10*4n**11n;
const boundDen=(A-4n*M)**11n;
assert(diff>0n);
assert(diff*boundDen < boundNum*m);
// Check the proven upper is within the exact bisection bracket for eps.
assert(diff*n*n < 2n*(n-1n)*m);
console.log('192-term signs: moments 0..8 vanish; moment 9 = 4575367231303680');
console.log('quotient l1 = ' + C + '; first paired tensor (n=385): exact rational closure and root bracket pass');

