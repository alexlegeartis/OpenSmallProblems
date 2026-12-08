"use strict";
const assert = require("node:assert/strict");
const primes = [2,3,5,7,11,13];
const power = (x,k) => BigInt(x)**BigInt(k);
for (const p of primes) {
  for (let k=2; k<=7; ++k) {
    for (let j=0; j<=2; ++j) {
      let count=0n;
      for (let d=0; d<p; ++d) for (let a=0; a<p; ++a) {
        if (Array.from({length:k},(_,i)=>(a+i*d)%p).includes(0)) continue;
        for (let code=0; code<p**j; ++code) {
          let u=code, ok=true;
          for (let v=0; v<j; ++v) {
            if ((a+u%p)%p===0) ok=false;
            u=Math.floor(u/p);
          }
          if (ok) ++count;
        }
      }
      const main=(p-1)+(p-1)*(p-Math.min(k,p));
      assert.equal(count,BigInt(main)*power(p-1,j));
      if(k===3 && p>2) {
        assert.equal(BigInt(main),BigInt((p-1)*(p-2)));
      }
    }
  }
  let freelySpaced=0;
  for(let base=0;base<p;++base) for(let u=0;u<p;++u) for(let v=0;v<p;++v) {
    if(base&&(base+u)%p&&(base+u+v)%p) ++freelySpaced;
  }
  assert.equal(freelySpaced,(p-1)**3);
}
console.log("Exact residue identities pass for six primes, lengths 2–7, and 0–2 extra shifts.");
