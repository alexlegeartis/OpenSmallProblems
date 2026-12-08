const assert = require('node:assert/strict');
const primes = [5, 7, 11, 13, 17, 19];
const caps = [0, 1, 1];
const m = caps.length;
const period = primes.reduce((a,b)=>a*b,1);

// Direct residues, without using the product model.
let box = 0n, exact = 0n;
for (let n=0;n<period;n++) {
  const w = caps.map(()=>0);
  for (const p of primes) {
    const j = n % p;
    if (1<=j && j<=m) w[j-1]++;
  }
  if (w.every((k,j)=>k<=caps[j])) box++;
  if (w.every((k,j)=>k===caps[j])) exact++;
}

// Truncated multivariate expansion of ∏(p − m + X_1 + … + X_m).
let states = new Map([[caps.map(()=>0).join(','),1n]]);
for (const p of primes) {
  const next = new Map();
  const add = (k,c) => { const q=k.join(','); next.set(q,(next.get(q)||0n)+c); };
  for (const [string,c] of states) {
    const k=string.split(',').map(Number);
    add(k,c*BigInt(p-m));
    for (let j=0;j<m;j++) if (k[j]<caps[j]) {
      const t=k.slice(); t[j]++; add(t,c);
    }
  }
  states=next;
}
assert.equal(states.get(caps.join(',')),exact);
assert.equal([...states.values()].reduce((a,b)=>a+b,0n),box);

// Prescribe exactly one prime at each of labels 2 and 3, then exclude
// all further nonempty labels by Bonferroni, independently of the DP.
const terms = Array(primes.length-1).fill(0n);
for (const a of primes) for (const b of primes) {
  if (a===b) continue;
  const rest=primes.filter(p=>p!==a&&p!==b);
  for (let mask=0;mask<1<<rest.length;mask++) {
    let h=0, numerator=period/a/b;
    for (let i=0;i<rest.length;i++) if (mask>>i&1) {
      h++; numerator=numerator/rest[i]*m;
    }
    terms[h]+=BigInt(numerator)*(h%2?-1n:1n);
  }
}
let value=0n;
const bounds=terms.map((term,h)=> {
  value+=term;
  assert(h%2 ? value<=exact : value>=exact);
  return value;
});
assert.equal(value,exact);
console.log({period,box:String(box),exact:String(exact),truncations:bounds.map(String)});
