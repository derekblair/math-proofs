'use strict';
// Test rank buckets, exact lex landmark gaps, and one signed repair per probe.
let seed=7336492;function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>7;}
const pick=n=>rng()%n;
let cases=0,pointCounts=0,triples=0,farCount=0,fringeCount=0,gapsSeen=0,corrections=0,negativeCorrections=0,positiveCorrections=0,recoveryPasses=0;
for(let t=0;t<116;t++){
  const n=2+pick(5), d=2+pick(12), r=1+pick(5),B=1+pick(2*n+2),s=1+pick(Math.min(d,5));
  const W=1n<<BigInt(pick(200)), val=()=>BigInt(pick(9)-4)*W+BigInt(pick(3)-1);
  const arrays=(u,v)=>Array.from({length:r},()=>Array.from({length:u},()=>Array.from({length:v},val)));
  const A=arrays(n,d),K=arrays(d,n),C=arrays(n,n),strict=Array.from({length:r},()=>pick(2)===0);
  const top=Array.from({length:1<<r},()=>pick(2));
  const s0=new Set();while(s0.size<s)s0.add(pick(d));const landmarks=[...s0];
  const score=(h,i,j,k)=>A[h][i][k]+K[h][k][j];
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let h=0;h<r;h++)if(pick(5)<3)C[h][i][j]=score(h,i,j,pick(d));
  const scores=(h,i,j,p,q)=>p===q?0:score(h,i,j,p)<score(h,i,j,q)?-1:score(h,i,j,p)>score(h,i,j,q)?1:p-q;
  const meets=(h,i,j,k)=>strict[h]?score(h,i,j,k)<C[h][i][j]:score(h,i,j,k)<=C[h][i][j];
  const tabs=A.map((_,h)=>Object.fromEntries(landmarks.map(p=>[p,Array.from({length:d},(_,k)=>{
    const tmp=[];
    for(let i=0;i<n;i++){tmp.push([A[h][i][k]-A[h][i][p],0,i]);tmp.push([K[h][p][i]-K[h][k][i],1,i]);}
    const weak=k<=p,width=Math.ceil(2*n/B),b=[Array(n),Array(n)];
    tmp.sort((x,y)=>x[0]<y[0]?-1:x[0]>y[0]?1:x[1]!==y[1]?(weak?x[1]-y[1]:y[1]-x[1]):x[2]-y[2]);
    tmp.forEach((x,i)=>{b[x[1]][x[2]]=Math.floor(i/width);});return b;
  })])));
  const bits=v=>v.reduce((u,b,h)=>u+(Number(b)<<h),0);
  const data=[];
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    const boundaries=A.map((_,h)=>{
      const l=landmarks.filter(k=>meets(h,i,j,k)).sort((p,q)=>scores(h,i,j,q,p));
      const u=landmarks.filter(k=>!meets(h,i,j,k)).sort((p,q)=>scores(h,i,j,p,q));
      return [l[0]??-1,u[0]??d];
    });
    const approx=(h,k)=>boundaries[h][0]>=0&&scores(h,i,j,k,boundaries[h][0])<=0;
    const inGap=(h,k)=>{const [lo,hi]=boundaries[h];return (lo===-1||scores(h,i,j,lo,k)<0)&&(hi===d||scores(h,i,j,k,hi)<0);};
    const literal=Array(d).fill(0),est=Array(d).fill(0),expectedGaps=Array(r).fill(0),seen=Array.from({length:r},()=>new Set());
    for(let k=0;k<d;k++){
      const a=A.map((_,h)=>approx(h,k)),b=A.map((_,h)=>meets(h,i,j,k)),Bv=A.map((_,h)=>{
        const p=boundaries[h][0];if(p<0)return [B,0]; const [row,col]=tabs[h][p][k];return [row[i],col[j]];
      });
      const far=Bv.every(([a,b])=>a!==b);
      if(far&&bits(a)!==bits(Bv.map(([a,b])=>a<b)))throw Error('far not exact');
      if(far)farCount++;else fringeCount++;
      est[k]=top[far?bits(Bv.map(([a,b])=>a<b)):bits(a)];literal[k]=top[bits(b)];
      for(let h=0;h<r;h++){const ig=inGap(h,k);if(a[h]!==b[h]&&!ig)throw Error('defect uncovered');expectedGaps[h]+=Number(ig);}
      triples++;
    }
    data.push({i,j,boundaries,approx,inGap,literal,est,expectedGaps,seen});
  }
  let T=Math.max(1,...data.flatMap(d=>d.expectedGaps)),need=data.reduce((z,d)=>z+d.expectedGaps.reduce((a,b)=>a+b,0),0);
  while(need){
    recoveryPasses++;
    if(recoveryPasses>100000)throw Error('reference RNG failed eventual coverage');
    const subset=Array.from({length:d},(_,k)=>k).filter(()=>pick(T)===0);
    for(const D of data)for(let h=0;h<r;h++){
      if(D.seen[h].size===D.expectedGaps[h])continue;
      const [lo,hi]=D.boundaries[h];
      function count(S){
        const lower=lo<0?0:S.filter(k=>scores(h,D.i,D.j,k,lo)<=0).length;
        const upper=hi===d?S.length:S.filter(k=>scores(h,D.i,D.j,k,hi)<0).length;
        return upper-lower;
      }
      if(count(subset)!==1)continue;
      let index=0;for(let b=0;1<<b<d;b++)if(count(subset.filter(k=>(k>>>b)&1))===1)index+=1<<b;
      if(!subset.includes(index)||!D.inGap(h,index))throw Error('singleton wrong');
      if(D.seen[h].has(index))continue;D.seen[h].add(index);need--;gapsSeen++;
      const approx=A.map((_,z)=>D.approx(z,index)),actual=A.map((_,z)=>meets(z,D.i,D.j,index));
      if(actual.findIndex((b,z)=>b!==approx[z])!==h)continue;
      const delta=top[bits(actual)]-top[bits(approx)];
      D.est[index]+=delta;corrections++;if(delta<0)negativeCorrections++;if(delta>0)positiveCorrections++;
    }
  }
  for(const D of data){if(D.est.some((x,k)=>x!==D.literal[k]))throw Error('not exact');pointCounts++;}
  cases++;
}
console.log(JSON.stringify({cases,pointCounts,triples,farCount,fringeCount,gapsSeen,corrections,negativeCorrections,positiveCorrections,recoveryPasses}));