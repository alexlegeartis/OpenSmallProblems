"use strict";
// Exact finite certificate for avoiding twelve triples on fifteen vertices.
// Run: node verify-12.js   (no packages).
const assert=(x,msg="check failed")=>{ if(!x) throw Error(msg); };
function pop(x){ let n=0; for(;x;x&=x-1) n++; return n; }
function vsums(n,t,cap){
    if(n===0) return t===0?[[]]:[];
    const out=[];
    for(let i=Math.min(t,cap);i>=2;i--)
        for(const v of vsums(n-1,t-i,i)) out.push([i,...v]);
    return out;
}
function no_proper_dense(E,a,b,c) {
    const S=E.map(([i,j,k])=>(1<<i)|(1<<(a+j))|(1<<(a+b+k)));
    const U=new Int32Array(4096), K=new Uint8Array(4096);
    for(let mask=1;mask<4095;mask++){
        const bit=mask&-mask, rest=mask^bit, i=31-Math.clz32(bit);
        U[mask]=U[rest]|S[i]; K[mask]=K[rest]+1;
        if(K[mask]>=3 && pop(U[mask])<=K[mask]+3) return false;
    }
    return true;
}
function enumerate(a,b,c,process){
    const rowMasks=Array.from({length:5},(_,k)=>
        Array.from({length:1<<b},(_,x)=>x).filter(x=>pop(x)===k));
    const ws=vsums(c,12,4), cols=new Int8Array(b), rows=[];
    const stats=[0,0,0,0];
    let current;
    for(const sizes of vsums(a,12,4)) { current=sizes; place(); }
    return stats;
    function place(){
        let i=rows.length;
        if(i!==a){
            for(const r of rowMasks[sizesAt(i)]){
                if(i && sizesAt(i)===sizesAt(i-1) && r<rows[i-1]) continue;
                rows.push(r); for(let j=0;j<b;j++) cols[j]+=(r>>j)&1;
                if(cols.every(k=>k<=4 && k+a-i-1>=2)) place();
                rows.pop(); for(let j=0;j<b;j++) cols[j]-=(r>>j)&1;
            }
            return;
        }
        // Optional sound support normalization. Any orbit's lexicographically
        // least comma-separated row vector survives this single comparison.
        const C=Array.from({length:b},(_,j)=>rows.reduce((x,r,i)=>x|(((r>>j)&1)<<i),0));
        const p=Array.from({length:b},(_,j)=>j).sort((j,k)=>C[k]-C[j]);
        const alternative=rows.map(r=>p.reduce((x,j,k)=>x|(((r>>j)&1)<<k),0))
            .sort((r,s)=>pop(s)-pop(r)||r-s);
        if(alternative.join(",")<rows.join(",")) return;
        stats[0]++;
        const cells=[];
        for(let i=0;i<a;i++) for(let j=0;j<b;j++) if(rows[i]>>j&1) cells.push([i,j]);
        assert(cells.length===12);
        const adj=cells.map(([i,j])=>cells.reduce((v,[x,y],k)=>
            (x!==i && y!==j && !(rows[i]>>y&1) && !(rows[x]>>j&1))?v|(1<<k):v,0));
        if(adj.some(v=>!v)) return;
        stats[1]++;
        for(const types of ws) {
            const avail=new Int8Array(5),groups=[];
            for(const t of types) avail[t]++;
            partition(4095);
            function partition(U){
                if(!U){
                    stats[2]++;
                    const E=[];
                    for(let k=0;k<groups.length;k++) for(let j=0;j<12;j++)
                        if(groups[k]>>j&1) E.push([...cells[j],k]);
                    if(no_proper_dense(E,a,b,c)){ stats[3]++; process(E); }
                    return;
                }
                const bit=U&-U, i=31-Math.clz32(bit);
                for(let t=2;t<=4;t++) if(avail[t]) choose(t-1,bit,U&adj[i]);
                function choose(left,group,P){
                    if(!left){
                        const t=pop(group); avail[t]--; groups.push(group);
                        partition(U^group); groups.pop(); avail[t]++;
                        return;
                    }
                    while(P){
                        const bit=P&-P, j=31-Math.clz32(bit); P^=bit;
                        choose(left-1,group|bit,P&adj[j]);
                    }
                }
            }
        }
    }
    function sizesAt(i){ return current[i]; }
}
function gcd(a,b){ a=a<0n?-a:a; b=b<0n?-b:b; while(b) [a,b]=[b,a%b]; return a; }
const ab=x=>x<0n?-x:x;
function primitive(v){
    const g=v.reduce((d,x)=>gcd(d,x),0n);
    return g>1n?v.map(x=>x/g):v;
}
function kernel(M,n){
    M=M.map(v=>v.slice());
    const piv=[];
    for(let j=0;j<n;j++){
        const r=piv.length, t=M.findIndex((v,k)=>k>=r && v[j]!==0n);
        if(t<0) continue;
        [M[t],M[r]]=[M[r],M[t]];
        const p=M[r][j];
        for(let k=0;k<M.length;k++) if(k!==r && M[k][j]!==0n){
            const q=M[k][j]; M[k]=primitive(M[k].map((x,i)=>p*x-q*M[r][i]));
        }
        piv.push(j);
    }
    const factor=piv.reduce((z,j,r)=>z*ab(M[r][j])/gcd(z,M[r][j]),1n);
    const out=[];
    for(let j=0;j<n;j++) if(!piv.includes(j)){
        const v=Array(n).fill(0n);
        v[j]=factor;
        for(let r=0;r<piv.length;r++){
            const k=piv[r]; assert((M[r][j]*factor)%M[r][k]===0n);
            v[k]=-M[r][j]*factor/M[r][k];
        }
        out.push(primitive(v));
    }
    return out;
}
const dif=(a,b)=>a.map((x,i)=>x-b[i]);
const dot=(a,b)=>a.reduce((r,x,i)=>r+x*b[i],0n);
const det=(a,b)=>a[0]*b[1]-a[1]*b[0];
let Kmax=2n;
function recordWeights(W){
    const total=W.reduce((s,x)=>s+ab(x),0n)/W.reduce((d,x)=>gcd(d,x),0n);
    if(total>Kmax) Kmax=total;
}
function convexStep(f){
    const d=f[0].length;
    assert(d===1||d===2,"shape dimension");
    for(let i=0;i<12;i++){
        for(let j=0;j<12;j++) for(let k=j+1;k<12;k++){
            const a=dif(f[i],f[j]), b=dif(f[i],f[k]);
            if(dot(a,b)<0n && (d===1 || det(a,b)===0n)) {
                const h=a.findIndex(x=>x!==0n);
                recordWeights([a[h],b[h]]);
                return [i,j,k];
            }
        }
        if(d===2) for(let j=0;j<12;j++) for(let k=j+1;k<12;k++) for(let l=k+1;l<12;l++){
            const a=dif(f[j],f[i]),b=dif(f[k],f[i]),c=dif(f[l],f[i]);
            const W=[det(b,c),det(c,a),det(a,b)];
            if(W.every(x=>x>0n)||W.every(x=>x<0n)) {
                recordWeights(W);
                return [i,j,k,l];
            }
        }
    }
    return null;
}
function check(E,parts,stats){
    for(const order of [[0,1,2],[0,2,1],[1,2,0]]){
        const W=E.map(e=>order.map(i=>e[i])), [a,b,c]=order.map(i=>parts[i]);
        const V=W.map(([i,j,k])=>[i,a+j,a+b+k]);
        const Inc=Array.from({length:15},(_,i)=>V.map(v=>BigInt(v.includes(i))));
        const Z=V.map(([i,j,k])=>Array.from({length:15},(_,s)=>BigInt(s===i||s===j)-BigInt(s===k)));
        const D=V.map(([i,j])=>Array.from({length:15},(_,s)=>BigInt(s===j)-BigInt(s===i)));
        for(const i of [0,a]) Z.push(Array.from({length:15},(_,s)=>BigInt(s===i)));
        let basis=kernel(Z,15);
        stats[0]++;
        for(;basis.length;){
            const forms=D.map(v=>basis.map(w=>dot(v,w))), tree=convexStep(forms);
            if(!tree) break;
            const [i,...rest]=tree;
            for(const j of rest) Z.push(dif(D[i],D[j]));
            const next=kernel(Z,15);
            assert(next.length<basis.length,"convex step did not remove a direction");
            basis=next;
        }
        if(!basis.length) {stats[1]++; continue;}
        assert(basis.length===2);
        const f=D.map(v=>basis.map(w=>dot(v,w)));
        const stresses=kernel(Inc,12);
        assert(stresses.length===1);
        const p=stresses[0].reduce((r,x,i)=>{
            const [s,t]=f[i];
            return [r[0]+x*s**3n,r[1]+3n*x*s*s*t,r[2]+3n*x*s*t*t,r[3]+x*t**3n];
        },[0n,0n,0n,0n]);
        let lines;
        if(p[0]===0n && p[3]===0n && p[1]!==0n && p[2]===-p[1]) {
            // nonzero multiple of s t(s-t)
            lines=[[0n,1n],[1n,0n],[1n,1n]];
        } else if(p[3]===0n && p[2]!==0n && p[0]===2n*p[2] && p[1]===-3n*p[2]) {
            // nonzero multiple of s(s-t)(2s-t)
            lines=[[0n,1n],[1n,1n],[1n,2n]];
        } else {
            throw Error("unverified stress polynomial "+p.join(","));
        }
        stats[2]++;
        for(const L of lines){
            const v=[...new Set(f.map(x=>dot(x,L)))].sort((a,b)=>a<b?-1:a>b?1:0);
            assert(v.length===3&&2n*v[1]===v[0]+v[2],"line lacks three-term AP");
            stats[3]++;
        }
    }
}
const expected=[
    [[3,6,6],[1,1,8,4],[12,0,12,36]],
    [[4,5,6],[726,472,45,45],[135,135,0,0]],
    [[5,5,5],[1394,1328,818,628],[1884,1794,90,270]]
];
const results=[];
for(const [parts,wantA,wantB] of expected){
    const b=[0,0,0,0];
    const a=enumerate(...parts,E=>check(E,parts,b));
    assert(a.toString()===wantA.toString()&&b.toString()===wantB.toString(),"count mismatch");
    results.push({parts,combinatorial:a,algebra:b});
}
assert(Kmax===3n, "convex coefficient bound changed");
console.log(JSON.stringify({results, maximum_convex_coefficient_sum: Number(Kmax)}));
