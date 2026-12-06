"use strict";
// Exact finite certificate for avoiding thirteen triples on sixteen vertices.
// Run: node verify-13.js   (no packages).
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
    const U=new Int32Array(8192), K=new Uint8Array(8192);
    for(let mask=1;mask<8191;mask++){
        const bit=mask&-mask, rest=mask^bit, i=31-Math.clz32(bit);
        U[mask]=U[rest]|S[i]; K[mask]=K[rest]+1;
        if(K[mask]>=3 && pop(U[mask])<=K[mask]+3) return false;
    }
    return true;
}
function enumerate(a,b,c,process){
    const rowMasks=Array.from({length:5},(_,k)=>
        Array.from({length:1<<b},(_,x)=>x).filter(x=>pop(x)===k));
    const ws=vsums(c,13,4), cols=new Int8Array(b), rows=[];
    const stats=[0,0,0,0];
    let current;
    for(const sizes of vsums(a,13,4)) { current=sizes; place(); }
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
        assert(cells.length===13);
        const adj=cells.map(([i,j])=>cells.reduce((v,[x,y],k)=>
            (x!==i && y!==j && !(rows[i]>>y&1) && !(rows[x]>>j&1))?v|(1<<k):v,0));
        if(adj.some(v=>!v)) return;
        stats[1]++;
        for(const types of ws) {
            const avail=new Int8Array(5),groups=[];
            for(const t of types) avail[t]++;
            partition(8191);
            function partition(U){
                if(!U){
                    stats[2]++;
                    const E=[];
                    for(let k=0;k<groups.length;k++) for(let j=0;j<13;j++)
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
const det2=(a,b)=>a[0]*b[1]-a[1]*b[0];
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const det3=(a,b,c)=>dot(cross(a,b),c);
const sameSign=W=>W.every(x=>x>0n)||W.every(x=>x<0n);
let Kmax=2n;
function recordWeights(W){
    const total=W.reduce((s,x)=>s+ab(x),0n)/W.reduce((d,x)=>gcd(d,x),0n);
    if(total>Kmax) Kmax=total;
}
function convex(f){
    const d=f[0].length,n=f.length;
    assert(1<=d&&d<=3,"shape dimension");
    for(let i=0;i<n;i++){
        const V=f.map(v=>dif(v,f[i]));
        for(let j=0;j<n;j++)for(let k=j+1;k<n;k++){
            const a=V[j],b=V[k];
            if(dot(a,b)>=0n || (d===2&&det2(a,b)!==0n) ||
               (d===3&&cross(a,b).some(x=>x!==0n))) continue;
            const h=a.findIndex(x=>x!==0n);
            recordWeights([a[h],b[h]]);
            return [i,j,k];
        }
        if(d>=2)for(let j=0;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++){
            const a=V[j],b=V[k],c=V[l]; let W;
            if(d===2) W=[det2(b,c),det2(c,a),det2(a,b)];
            else {
                const ab=cross(a,b),q=ab.findIndex(x=>x!==0n);
                if(q<0||dot(ab,c)!==0n)continue;
                W=[cross(b,c)[q],cross(c,a)[q],ab[q]];
            }
            if(sameSign(W)){recordWeights(W);return [i,j,k,l];}
        }
        if(d===3)for(let j=0;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++)for(let m=l+1;m<n;m++){
            const a=V[j],b=V[k],c=V[l],e=V[m];
            const W=[det3(b,c,e),-det3(a,c,e),det3(a,b,e),-det3(a,b,c)];
            if(sameSign(W)){recordWeights(W);return [i,j,k,l,m];}
        }
    }
    return null;
}
function mons(d){
    if(d===1)return [[3]];
    const out=[];
    const visit=(i,remaining,A)=>{
        if(i===d-1){out.push(A.concat(remaining));return;}
        for(let j=remaining;j>=0;j--) visit(i+1,remaining-j,A.concat(j));
    };
    visit(0,3,[]);return out;
}
const Exps=[[],...([1,2,3].map(mons))],fac=[1n,1n,2n,6n];
const product=(x,e)=>e.reduce((z,c,j)=>z*x[j]**BigInt(c),1n);
function stressCubics(f,B){
    const d=f[0].length;
    return B.map(w=>Exps[d].map(e=>{
        const mult=6n/e.reduce((z,r)=>z*fac[r],1n);
        return f.reduce((s,x,i)=>s+w[i]*mult*product(x,e),0n);
    })).filter(a=>a.some(x=>x!==0n));
}
const grids=(d,S)=>d===0?[[]]:grids(d-1,S).flatMap(x=>S.map(y=>[y,...x]));
const G=Array.from({length:4},(_,i)=>grids(i,[0n,1n,2n,3n]));
const normal=Array.from({length:4},(_,i)=>grids(i,[-3n,-2n,-1n,0n,1n,2n,3n]).filter(x=>
    x.find(t=>t!==0n)>0n && x.reduce((g,u)=>gcd(g,u),0n)===1n
));
const cache=new Map();
const compose=(B,C)=>C.map(t=>B[0].map((x,i)=>B.reduce((r,v,j)=>r+v[i]*t[j],0n)));
function factors(P,d){
    const name=primitive(P).join(",")+";"+d;
    if(cache.has(name))return cache.get(name);
    const f=x=>Exps[d].reduce((r,e,i)=>r+P[i]*product(x,e),0n);
    const vals=G[d].map(f), div=[];
    for(const L of normal[d]){
        const b=kernel([L],d);
        if(compose(b,G[d-1]).every(x=>f(x)===0n)) div.push(L);
    }
    const form=div.map(L=>G[d].map(x=>dot(L,x)));
    for(let i=0;i<div.length;i++)for(let j=i;j<div.length;j++)for(let k=j;k<div.length;k++){
        const test=G[d].map((x,r)=>form[i][r]*form[j][r]*form[k][r]), m=test.findIndex(z=>z!==0n);
        // Equality at the full four-value grid proves the cubic identity over Q.
        if(m>=0&&vals[m]!==0n&&vals.every((z,r)=>z*test[m]===test[r]*vals[m])){
            const F=[div[i],div[j],div[k]];cache.set(name,F);return F;
        }
    }
    cache.set(name,null);return null;
}
function check(E,parts,stats){
    for(const order of [[0,1,2],[0,2,1],[1,2,0]]){
        const W=E.map(e=>order.map(i=>e[i])), [a,b,c]=order.map(i=>parts[i]);
        const V=W.map(([i,j,k])=>[i,a+j,a+b+k]);
        const Inc=Array.from({length:16},(_,i)=>V.map(v=>BigInt(v.includes(i))));
        const Z=V.map(([i,j,k])=>Array.from({length:16},(_,s)=>BigInt(s===i||s===j)-BigInt(s===k)));
        const D=V.map(([i,j])=>Array.from({length:16},(_,s)=>BigInt(s===j)-BigInt(s===i)));
        for(const i of [0,a]) Z.push(Array.from({length:16},(_,s)=>BigInt(s===i)));
        let basis=kernel(Z,16);
        stats[0]++;
        basis=peel(basis);
        if(!basis.length) {stats[1]++; continue;}
        stats[2]++;
        const stresses=kernel(Inc,13);
        resolve(basis);
        function forms(B){return D.map(x=>B.map(y=>dot(x,y)));}
        function peel(B){
            while(B.length){
                const F=forms(B), tree=convex(F);
                if(!tree) break;
                const [i,...rest]=tree;
                const C=kernel(rest.map(j=>dif(F[i],F[j])),B.length);
                assert(C.length<B.length,"convex step did not remove a direction");
                B=compose(B,C);
            }
            return B;
        }
        function resolve(B){
            B=peel(B);
            if(!B.length)return;
            const d=B.length, Ps=stressCubics(forms(B),stresses);
            if(d===1&&Ps.length){stats[4]++;return;}
            for(const P of Ps){
                const F=factors(P,d);
                if(F){
                    stats[3]++;
                    for(const L of F)resolve(compose(B,kernel([L],d)));
                    return;
                }
            }
            throw Error("unverified residual "+JSON.stringify({order,parts,E}));
        }
    }
}
const expected=[
    [[4,6,6],[2733,2516,3864,1932],[5796,5796,0,0,0]],
    [[5,5,6],[3504,2946,4951,2519],[7557,7461,96,96,0]]
];
const results=[];
for(const [parts,wantA,wantB] of expected){
    const b=[0,0,0,0,0], a=enumerate(...parts,E=>check(E,parts,b));
    assert(a.toString()===wantA.toString()&&b.toString()===wantB.toString(),"count mismatch: "+a+";"+b);
    results.push({parts,combinatorial:a,algebra:b});
}
assert(Kmax===6n, "convex coefficient bound changed");
console.log(JSON.stringify({results, maximum_convex_coefficient_sum: Number(Kmax)}));
