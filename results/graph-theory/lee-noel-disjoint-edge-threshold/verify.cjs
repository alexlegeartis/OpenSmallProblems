/* Exact BigInt checker for the lower bounds 1.961, 1.964 and upper bound 1.9653 in the Lee–Noel convergence proof. Run: node lee_noel_bracket.js. No floating point. Deterministic expected output: {"first":[["174555375338306567429404850398464","216000000000000000000000000000000"],["12440602645","10000000000"]],"second":["7734096500","13441524783"],"third":[["168579777894836472139956595945824","216000000000000000000000000000000"],["12818785618","10000000000"]],"fourth":["7798087931","13295368072"],"A":["782673889070595582","1000000000000000000"],"B":["1323120435143404418000000000000","1000000000000000000000000000000"],"P":["1132787","1000000"],"Q":["867213","1000000"]} */
console.log(JSON.stringify((function(){

const D=10n**10n, e10=10n**4n;
function f(a,b=1n){return [BigInt(a),BigInt(b)]}
function add([a,b],[c,d]){return [a*d+b*c,b*d]}
function neg([a,b]){return [-a,b]}
function sub(a,b){return add(a,neg(b))}
function mul([a,b],[c,d]){return [a*c,b*d]}
function div([a,b],[c,d]){if(c<=0n)throw Error("negative denominator");return [a*d,b*c]}
function lt([a,b],[c,d]){return a*d<c*b}
function powFloor([a,b], n,d) {
 if(n<0n){[a,b]=[b,a];n=-n}
 const L=b**n, R=D**d*a**n;
 let lo=0n,hi=D; while(hi**d*L<=R)hi*=2n;
 while(hi-lo>1n) {let mid=(hi+lo)/2n;if(mid**d*L<=R)lo=mid;else hi=mid}
 return lo;
}
function rawPowerProductLess([a,b],[p,q],n,d) {
 return a**d*p**n < b**d*q**n;
}
function aMinLower(x){
 const v=sub(f(1),mul(f(3),x));
 const su=f(powFloor(v,1n,2n)+1n,D);
 const w=div(add(f(2),su),f(6));
 return mul(mul(f(48),mul(w,w)),sub(f(1),mul(f(2),w)));
}
function redCheck(x,n,d){
 const low=aMinLower(x), P=add(f(1),x);
 const y=f(powFloor(P,n,d),D);
 if(!lt(f(1),mul(low,y)))throw Error("red not certified");
 return [low.map(String),y.map(String)];
}
function goodCheck(x,n,d) {
 const P=add(f(1),x),Q=sub(f(1),x);
 const U=powFloor(P,-n,d)+1n,V=powFloor(Q,-n,d)+1n;
 if(!lt(f(U+V,D),add(f(2),mul(f(6),mul(x,x)))))throw Error("good not cert");
 return [String(U),String(V)];
}
const first=redCheck(f(14,100),5n,3n);
const second=goodCheck(f(14,100),1961n,1000n);
const third=redCheck(f(135,1000),1961n,1000n);
const fourth=goodCheck(f(135,1000),491n,250n);
const x=f(132787,1000000),P=add(f(1),x),Q=sub(f(1),x),S=mul(x,x);
const A=mul(mul(f(6),x),sub(f(1),S)),B=sub(add(f(2),mul(f(6),S)),A);
if(!rawPowerProductLess(A,P,19653n,10000n)||!rawPowerProductLess(B,Q,19653n,10000n))throw Error("upper not cert");
return {first,second,third,fourth,A:A.map(String),B:B.map(String),P:P.map(String),Q:Q.map(String)};

})()));
