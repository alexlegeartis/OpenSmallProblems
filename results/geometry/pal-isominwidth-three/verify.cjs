'use strict';
/* Exact interval certificate for the circumcontact Pál bound 569/2500.
 * Fixed-point interval endpoints are BigInt multiples of 10^-18; all rounding is outward. */
const S=10n**18n, abs=x=>x<0n?-x:x;
const min=(...a)=>a.reduce((x,y)=>x<y?x:y), max=(...a)=>a.reduce((x,y)=>x>y?x:y);
function floor(n,d){if(d<0n)return floor(-n,-d); if(d===0n)throw Error("zero"); return n>=0n?n/d:-((-n+d-1n)/d);}
const ceil=(n,d)=>-floor(-n,d);
const pt=x=>[x,x], q=(n,d=1)=>[floor(BigInt(n)*S,BigInt(d)),ceil(BigInt(n)*S,BigInt(d))];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], sub=(a,b)=>[a[0]-b[1],a[1]-b[0]];
const scale=(a,n,d=1)=>n>=0?[floor(a[0]*BigInt(n),BigInt(d)),ceil(a[1]*BigInt(n),BigInt(d))]:scale([-a[1],-a[0]],-n,d);
function mul(a,b){let P=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [floor(min(...P),S),ceil(max(...P),S)];}
function div(a,b){if(b[0]<=0n)throw Error("ratio denominator");let p=[],q=[];for(let x of a)for(let y of b){p.push(floor(x*S,y));q.push(ceil(x*S,y));}return [min(...p),max(...q)];}
function sq(a){let [x,y]=a, l=x>0n?x:y<0n?-y:0n, h=max(abs(x),abs(y));return [floor(l*l,S),ceil(h*h,S)];}
function isqrt(n){if(n<0n)throw Error("negative sqrt");if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);while(true){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
function sqrt(a){if(a[0]<0n)throw Error("negative interval sqrt");const l=isqrt(S*a[0]), m=S*a[1], h=isqrt(m);return [l,h*h===m?h:h+1n];}
const plus=a=>[max(0n,a[0]),max(0n,a[1])], iMin=(a,b)=>[min(a[0],b[0]),min(a[1],b[1])], iMax=(a,b)=>[max(a[0],b[0]),max(a[1],b[1])];
const strict=(a,b)=>a[0]>b[1], le=(a,b)=>a[1]<=b[0], must=(b,s)=>{if(!b)throw Error(s);};
const Y=q(569,2500), O=q(1), T=q(2), H3=q(3), D=mul(scale(Y,3),sqrt(H3)), D2=sq(D), sq3=sqrt(H3),
 Emin=q(0), Emax=q(39,100), Xmax=q(3249,20000), Rmin=sub(O,scale(D,1,4)),
 vd=div(mul(D,D2),scale(sqrt(T),6)), Amax=scale(mul(sq3,D2),1,4);
const cR=scale(sq(Rmin),8), exactX=sub(H3,div(cR,D2));
must(strict(Xmax,exactX),"xi ceiling");
must(strict(Emax,div(scale(Xmax,2),sub(O,Xmax))),"E ceiling");
must(strict(Rmin,q(7,10))&&strict(Rmin,div(D,sq3)),"four circumcontacts");
must(strict(mul(Rmin,sqrt(q(8,3))),q(23,20)),"diameter floor");
const er=Emax, mr=sub(O,scale(er,1,2)), de=div(sq(er),scale(sub(O,er),4)), s0=sub(mr,de);
must(strict(sub(sqrt(s0),div(de,sqrt(s0))),q(197,250)),"edge slab support factor");
must(strict(mul(q(197,250),div(q(23,20),scale(sqrt(T),2))),q(8,25)),"edge slab contains ball");
must(strict(q(37,125),scale(D,1,4)),"concentric radius ceiling");
must(strict(T,div(add(O,scale(er,1,2)),sub(O,er))),"obtuse facet normal pair");
must(strict(O,mul(div(D,sqrt(T)),sqrt(add(O,scale(er,1,2))))),"edge gap < 1");
const ALO=scale(mul(sq(q(23,20)),sqrt(sub(sub(H3,scale(er,2)),sq(er)))),1,4),
 VLO=div(mul(mul(sq(q(23,20)),q(23,20)),sqrt(mul(sub(O,er),add(O,scale(er,1,2))))),scale(sqrt(T),6)),
 lam=sub(O,scale(add(O,Xmax),3,4));
must(strict(ALO,q(47,100))&&strict(q(61,100),Amax),"facet areas");
must(strict(div(scale(mul(VLO,lam),3),q(61,100)),q(9,100)),"facet support floor");
const h0=q(103,500); // r <= .296 and q_i >= .09
must(strict(mul(scale(sq3,3),sub(T,div(scale(sq(h0),19,18),q(47,100)))),q(19,2)),"Steiner frustum gamma");
must(strict(q(4),div(mul(scale(q(37,125),19,2),h0),q(47,100))),"frustum x <= 4");
const Heron=z=>scale(mul(D2,sqrt(plus(sub(sub(H3,scale(z,2)),sq(z))))),1,4);
function target(E,X){
 if(strict(div(E,add(T,E)),X)||strict(X,scale(E,1,2)))return 2;
 const U=plus(sub(scale(E,1,2),X)), LC=add(O,scale(E,1,2)), gap=plus(sub(X,div(E,add(T,E))));
 const n1=mul(sub(O,E),U), n2=sub(scale(sq(E),1,4),div(mul(sq(add(T,E)),gap),scale(sub(O,E),4)));
 const t0=pt(max(0n,n1[0],n2[0]));
 const p0=E[0]>0n ? pt(max(0n,min(E[0],div(scale(t0,4),E)[0]))) : q(0);
 const r=sub(O,mul(D,sqrt(scale(sub(H3,X),1,8))));
 const A=Heron(E), ST=scale(add(Amax,A),2);
 const m=sub(O,scale(E,1,6));
 const Fl=pt(max(0n,sub(scale(t0,6),scale(sq(E),1,3))[0]));
 const M3=mul(sq(m),m);
 const ubdet=iMin(M3,add(sub(M3,scale(mul(m,Fl),1,2)),div(mul(Fl,sqrt(Fl)),scale(sqrt(q(6)),3))));
 const Vupper=mul(vd,sqrt(ubdet)), Vlower=mul(vd,sqrt(mul(sub(O,E),LC)));
 const Hav=mul(div(D,sqrt(T)),sqrt(sub(m,div(scale(t0,2),scale(LC,3)))));
 const ff=div(sq(sub(O,Hav)),mul(Hav,add(O,Hav)));
 const edge=scale(mul(Vlower,ff),3);
 const tr=div(mul(Vupper,mul(E,sq(E))),scale(sq(sub(O,E)),8));
 const loss=iMax(scale(edge,1,3),scale(sub(edge,tr),1,2));
 const threeV=scale(Vupper,3);
 const PP=(s,w)=>mul(s,sq(plus(sub(r,div(mul(threeV,w),s)))));
 const tot=PP(ST,O);
 const SA=scale(Heron(plus(sub(E,p0))),2), SB=scale(A,2);
 const ell=scale(add(O,X),1,4), W=iMin(div(scale(ell,2),add(O,p0)),div(SA,add(SA,SB)));
 const group=add(PP(SA,W),PP(SB,sub(O,W)));
 const bonus=div(mul(scale(r,19,27),iMax(tot,group)),Amax);
 const result=add(add(scale(mul(r,ST),1,3),bonus),loss);
 return strict(result,Y)?1:0;
}
let tested=0, rejected=0, accepted=0,maxDepth=0;
const stack=[[ [0n,Emax[1]], [0n,Xmax[1]], 0 ]];
while(stack.length){
 const [E,X,k]=stack.pop();tested++;maxDepth=Math.max(k,maxDepth); const b=target(E,X);
 if(b===2){rejected++;continue;}if(b===1){accepted++;continue;}
 if(k>=48||tested>2000000)throw Error(JSON.stringify({tested,k,E:E.map(String),X:X.map(String)}));
 if(E[1]-E[0]>=X[1]-X[0]){const m=(E[0]+E[1])/2n;stack.push([[E[0],m],X,k+1],[[m,E[1]],X,k+1]);}
 else{const m=(X[0]+X[1])/2n;stack.push([E,[X[0],m],k+1],[E,[m,X[1]],k+1]);}
}
console.log(JSON.stringify({status:"PASS",bound:"569/2500",tested,rejected,accepted,maxDepth}));
