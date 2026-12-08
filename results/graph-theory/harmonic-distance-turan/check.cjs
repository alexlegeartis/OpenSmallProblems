'use strict';
// Exact integer unit is 60: divisible by all edge distances for m<=6.
for(let m=2;m<=6;m++) {
  const edges=[]; for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)edges.push([i,j]);
  const masks=Array(1<<m).fill(0);
  for(let subset=0;subset<1<<m;subset++) for(let e=0;e<edges.length;e++){
    const [i,j]=edges[e]; if((subset>>i&1)&&(subset>>j&1))masks[subset]|=1<<e;
  }
  const cnt=x=>{let n=0;while(x){x&=x-1;n++;}return n};
  const sols=[];
  for(let q=1;q<=m;q++){
    let best=Infinity,cyc=Infinity,nBest=0,nCyc=0;
    const test=masks.filter((_,x)=>cnt(x)===q+1);
    let goal=0,goalC=0;
    edges.forEach(([i,j])=>{if((j-i)%q===0){goal+=60/(j-i);goalC+=60/Math.min(j-i,m-(j-i));}});
    for(let E=0;E<1<<edges.length;E++){ // E consists of non-visibility edges
      if(test.some(mask=>(mask&E)===0))continue;
      let w=0,c=0;edges.forEach(([i,j],k)=>{if(E>>k&1){w+=60/(j-i);c+=60/Math.min(j-i,m-(j-i));}});
      if(w<best){best=w;nBest=0;}if(w===best)nBest++;
      if(c<cyc){cyc=c;nCyc=0;}if(c===cyc)nCyc++;
    }
    if(best!==goal||nBest!==1)throw Error('linear optimum');
    if(m%q===0&&(cyc!==goalC||nCyc!==1))throw Error('cyclic optimum');
    sols.push([q,goal,m%q===0?goalC:null]);
  }
  console.log({m,linearAndCyclicTimes60:sols});
}
