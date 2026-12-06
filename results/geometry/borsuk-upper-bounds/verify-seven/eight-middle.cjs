/* Borsuk 7D middle, exact outward interval checker; Node.js. */
const N=1000000000n, ONE=N, ZERO=0n, TWO=2n*N;
function arg(x){let s=String(x);if(s.includes('e'))throw Error('scientific literal');let a=s.split('.');let z=BigInt(a[0]||0)*N+BigInt(((a[1]||'')+'000000000').slice(0,9));return z}
const max=(x,y)=>x>y?x:y,min=(x,y)=>x<y?x:y;
const fl=(x,y)=>{if(y<=0n)throw Error('division');return x>=0n?x/y:-((-x+y-1n)/y)};
const ce=(x,y)=>-fl(-x,y);
const md=(x,y)=>fl(x*y,N),mu=(x,y)=>ce(x*y,N),dd=(x,y)=>fl(x*N,y),du=(x,y)=>ce(x*N,y);
function si(x){if(x<0n)throw Error('negative radical');if(x===0n)return 0n;let y=1n<<BigInt((x.toString(2).length+1)>>1);for(;;){let z=(y+x/y)>>1n;if(z>=y)return y;y=z;}}
const sd=x=>si(x*N),su=x=>{let y=sd(x);return y*y===x*N?y:y+1n;};
const sqd=x=>md(x,x),squ=x=>mu(x,x);
const mn=arg(.085),eps=arg(.00001);
let gates=0,boxes=0,checks=0;
function ck(z,msg){checks++;if(!z)throw Error(msg);}
const rows=[
[.65128,.6514,.061,.41645,.41861,.68650,.0605,.1273],
[.6514,.6515,.0615,.41571,.41965,.68677,.0817,.1264],
[.6515,.65165,.0615,.41459,.42123,.68719,.1056,.1265],
[.65165,.6518,.0615,.41345,.42283,.68761,.1251,.1264],
[.6518,.652,.0615,.41193,.42493,.68820,.1468,.1265],
[.652,.65225,.062,.41001,.42757,.68894,.1699,.1257],
[.65225,.6525,.0625,.40807,.43021,.68962,.1900,.125],
[.6525,.653,.0625,.40411,.43551,.69104,.2244,.1253],
[.653,.6535,.063,.40005,.44085,.69240,.2537,.125],
[.6535,.654,.064,.39589,.44619,.69375,.2796,.125],
[.654,.655,.067,.38727,.45693,.69644,.3239,.125],
[.655,.656,.071,.37821,.46773,.69906,.3616,.125],
[.656,.657,.074,.36873,.47855,.70166,.3944,.125],
[.657,.6576,.078,.36281,.48507,.70313,.4123,.125],
].map(row=>row.map(arg));
function gram(m,ell,uMax,aMax,target,qExtra=ZERO,pTop=ell,label='') {
 if(ell*BigInt(m)<N)return;
 ++gates;
 const qInit=max(qExtra,sd(md(ell,max(ZERO,N-BigInt(m-1)*ell))));
 const pInit=fl(N,BigInt(m));
 if(qInit>ce(N,BigInt(m)) || pInit>pTop)return;
 function box(ql,qh,pl,ph,dep=0){
  if(ql>qh||pl>ph)return true;
  pl=max(pl,fl(N-qh,BigInt(m-1)));if(pl>ph)return true;
  let A=N-qh-ph,Hu=mu(ell,N-2n*ql)+squ(ql)-sqd(pl);
  const K=BigInt(m-2),rad=K*Hu-sqd(A);
  if(rad<0n)return true; // q,p cannot make sufficient incident mass
  let q2=max(ql,max(N-qh-K*ph,fl(A-su((K-1n)*rad),K)));
  if(q2>ell)return true;
  const tau=su(mu(du(ell,ql)-N,du(ell,q2)-N));
  const den=N-tau;
  const W=mu(aMax,ell-pl);
  let all=den>0n;
  if(all)for(let mode=0;mode<3&&all;mode++){
    let w1=0n,w2=0n;
    const qk=(mode===2?q2:ql),qj=(mode===2?ql:q2);
    const mult=N+du(squ(tau),den);
    for(const u of [ZERO,uMax]){
      const base=mu(N-pl,u);
      const smax=du(base+(mode===0?ZERO:W),qk);
      const dmax=mode===0?ZERO:du(W,qj);
      for(const s of [ZERO,smax])for(const d of [ZERO,dmax]){
        const v=s-u, y=-u-d;
        const sum=v+y-BigInt(m-3)*u, sum2=v*v+y*y+BigInt(m-3)*u*u, M=BigInt(m);
        const cen=ce(M*sum2-sum*sum,M*N),raw=ce(sum2,N);
        w1=max(w1,du(2n*cen,den));
        if(mode!==0){
         const c1=du(u,qj)+du(du(W,qj),qj);
         const cross=2n*mu(mu(max(ZERO,v),ell-qk),c1);
         w2=max(w2,2n*(mu(mult,raw)+cross));
        }
      }
    }
    if(mode===0)all=w1<target;
    else all=min(w1,w2)<target;
  }
  if(all){boxes++;return true;}
  if(dep>=27||max(qh-ql,ph-pl)<=arg(.000025)){
   throw Error('gram inconclusive '+label+' '+[ell,uMax,aMax,target,ql,qh,pl,ph].map(x=>Number(x)/1e9).join(','));
  }
  if(qh-ql>=ph-pl){const q=(ql+qh)>>1n;return box(ql,q,pl,ph,dep+1)&&box(q,qh,pl,ph,dep+1);}
  const p=(pl+ph)>>1n;return box(ql,qh,pl,p,dep+1)&&box(ql,qh,p,ph,dep+1);
 }
 box(qInit,ce(N,BigInt(m)),pInit,pTop);
}
function lens(r,T,w){
 const r2d=sqd(r),r2u=squ(r),b=du(N,2n*r)-r,B=su(r2u-sqd(max(ZERO,dd(N,2n*r)-r)));
 const S=su(r2u-sqd(T));return 2n*r2u+2n*mu(T,b)+2n*mu(mu(w,B),S);
}
// extend the standard one-cap interval exactly to .65128
const rbase=rows[0][0],Ebase=N-2n*squ(rbase),BB=su(N-dd(N,4n*squ(rbase)));
ck(mu(BB,Ebase+mn)<Ebase,'lower seam');
for(let i=0;i<rows.length;i++){
 const [r,R,H,T,U,J,C,P0]=rows[i]; // J is positive magnitude of the negative signed-coordinate threshold
 if(i) ck(rows[i-1][1]===r,'band continuity');
 const ell=N-2n*sqd(r),B=su(squ(R)-sqd(dd(N,2n*R)-R));
 const S=su(squ(R)-sqd(T)),Su=su(squ(R)-sqd(U));
 ck(lens(R,T,mn)<N-eps,'T safe '+i);
 ck(2n*squ(R)-2n*md(T,U)+2n*mu(S,Su)<N,'cap upper join '+i);
 ck(4n*mu(squ(R)-sqd(T),N-sqd(C))<N,'cap cone '+i);
 const gamma=du(mu(arg(1.11804),su(N-sqd(J)))-J,arg(1.5));
 ck(sqd(arg(1.11804))>arg(1.25),'sqrt5/2 upper');
 ck(J>C,'axis new-new cone');
 ck(gamma>=0n&&gamma<=mn,'mixed coefficient in range '+i);
 ck(lens(R,U,gamma)<N,'axis upper join '+i);
 ck(2n*mu(squ(R),N+max(mn,gamma))<N,'same sign slope '+i);
 const bBig=du(N,2n*r)-r;
 const S0=sd(arg(.405)-squ(U));
 ck(arg(.405)+squ(R)+2n*mu(arg(.637),su(squ(bBig)+squ(mu(mn,B))))<N-eps,'unsafe norm '+i);
 ck(sqd(arg(.637))>arg(.405),'root unsafe norm');
 const u=mu(mn,B)+du(eps,2n*S0);
 const a=du(U,2n*md(r,S0));
 const eBound=mu(mu(mn,B),du(U,sd(sqd(r)-squ(U))));
 ck(eBound<dd(N,2n*R)-R,'height monotonic '+i);
 ck(4n*r>2n*mu(U,N+du(N,2n*sqd(r))),'radius monotonic '+i);
 ck(du(mu(mu(mn,R),bBig),sd(sqd(r)-squ(bBig)))<arg(.02),'rim monotonic '+i);
 ck(2n*squ(R)+2n*mu(arg(.02),bBig)+2n*mu(mn,squ(R))<N,'low height '+i);
 for(let h0=0n,h=h0;;h0=h){
   h=(h0===0n?arg(.03):h0===arg(.03)?arg(.045):h0===arg(.045)?arg(.055):H);h=min(h,H);
   const L=ell+2n*squ(h),ee=du(h,2n*md(r,sd(sqd(r)-squ(h)))),ee0=dd(h0,2n*squ(R));
   ck(dd(T,2n*squ(R))>mu(ee,C),'a prime positive '+i);
   const ranges=[[-J,-arg(.58)],[-arg(.58),-arg(.4)],[-arg(.4),-arg(.2)],[-arg(.2),ZERO],[ZERO,C]];
   for(const [v,w] of ranges){
      const Uu=max(ZERO,u+(w<0n?mu(ee0,w):mu(ee,w)));
      const Aa=a-(v<0n?md(ee,v):md(ee0,v));
      const target=N-max(squ(v),squ(w)); 
      gram(7,L,Uu,Aa,target,ZERO,L,'thin '+i+' '+h0+' '+h+' '+v);
   }
   if(h===H)break;
 }
 // Thick branch with small maximal weight: direct no-unsafe below U.
 // This can be skipped entirely when P0=1/8, since thick high-weight proof includes equality.
 if(P0>arg(.125))gram(8,ell,u,a,N,max(N-7n*P0,dd(H,R+H)),P0,'thick direct '+i);
 // Other thick maximal weights: entire unsafe middle has strict diameter.
 const dc=ce(max(ZERO,lens(R,U,mn)-N+eps),2n)+mu(R,U-T);
 for(let p=P0;p<ell;){
   const q=min(ell,p+arg(.00005));
   const M=du(2n*mu(R,q),N-2n*q);
   const Y=du(N,H);
   const diameter=max(Y,2n*su(max(ZERO,squ(Y)-sqd(dd(N,M)))));
   const delta=mu(N-p,mu(mu(mn,B),S)+ce(eps,2n))+mu(du(U,2n*r),ell-p);
   const hor=mu(mu(dc,ell-p),Y)+mu(delta,diameter);
   ck(squ(U-T)+squ(hor)<N,'thick diameter '+i+' '+String(p));p=q;
 }
 console.log('band '+i+' passed, boxes='+boxes);
}
ck(rows[rows.length-1][1]===arg(.6576),'upper seam');
console.log(gates+' Gram calls; '+boxes+' terminal boxes; '+checks+' rational local checks');

