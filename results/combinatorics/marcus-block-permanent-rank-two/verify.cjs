#!/usr/bin/env node
const D=128n,F=10000n,ellDen=100n;
const fact=n=>{let x=1n;for(let j=2n;j<=n;j++)x*=j;return x;};
function rt(t){
 let a=0n,b=F;
 while(a<b){const v=(a+b)>>1n;if(v*v*D>=t*F*F)b=v;else a=v+1n;}
 return a;
}
for(const [m,ell] of [[5n,47n],[6n,80n]]){
 const den=D**(2n*m), denr=2n*D*F**2n;
 if(fact(2n*m+1n)*1000n**(2n*m)*ellDen<=ell*fact(m)*2n**m*2719n**(2n*m))
   throw new Error("baseline comparison");
 let checked=0;
 for(let i=D/2n;i<D;i++)for(let j=0n;j<D/2n;j++){
   let h=0n;
   for(let k=0n;k<=m;k++)h+=(i+1n)**k*(D-i-1n)**(m-k);
   const u=(D-j)**m*h;
   if(ellDen*u<=ell*den)continue;
   let v=F**2n-(rt(D-i)+rt(j+1n))**2n;
   if(v<0n)v=0n;
   const rn=2n*i*v-(j+1n)*F**2n;
   if((10n*m*rn+(4n-5n*m)*denr)*ell*den < 5n*ellDen*u*denr)
     throw new Error("box "+i+" "+j);
   checked++;
 }
 if(checked!==(m===5n?237:19))throw new Error("unexpected number of boxes");
 console.log("m="+m+": "+checked+" exact comparisons");
}

