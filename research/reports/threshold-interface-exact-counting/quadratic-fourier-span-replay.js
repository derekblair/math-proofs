"use strict";
function replay(){
 let seed=137030317;
 const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>10)%n;
 const parity=x=>{let p=0;while(x){p^=1;x&=x-1;}return p;};
 const sign=x=>parity(x)?-1n:1n;
 const ar=(n,f)=>Array.from({length:n},(_,i)=>f(i));
 const out={fixtures:0,rawScores:0,labels:0,prefixes:0,duplicateTerms:0,tiledPairs:0,tiledSiteCalls:0,spanRecoveries:0,periodDecisions:0,roundingChecks:0};
 const spanAdd=(s,v)=>{
  if(s.has(v))return false;
  for(const x of [...s])s.add(x^v);return true;
 };
 function gate(n,mode){
   const B=ar(n,()=>BigInt(rand(13)-6));
   const C=ar(n,i=>ar(n,j=>i<j?BigInt(rand(9)-4):0n));
   const threshold=BigInt(rand(19)-9),weak=rand(2);
   return x=>{
    const bits=ar(n,i=>((x>>i)&1)!==0);
    if(mode===1){bits[0]=Boolean(bits[0]^bits[1]);bits[1]=false;}
    let s=0n;
    for(let i=0;i<n;i++)if(bits[i]){
     s+=B[i];for(let j=i+1;j<n;j++)if(bits[j]&&!(mode===1&&i<2))s+=C[i][j];
    }
    return weak?+(s>=threshold):+(s>threshold);
   };
 }
 for(let f=0;f<65;f++){
   const n=3+rand(5),N=1<<n,mode=f%3===0?1:0;
   const gates=ar(2+rand(5),()=>gate(n,mode)),q=1+rand(Math.min(4,gates.length));
   const terms=ar(f%2===0?1:2+rand(3),()=>{
    const ids=ar(q,()=>rand(gates.length)),truth=ar(1<<q,()=>rand(5)<2);
    const bit=x=>+truth[ids.reduce((m,j,t)=>m|(gates[j](x)<<t),0)];
    return {bit,w:f%2===0?1n:BigInt(rand(11)-5)};
   });
   const value=ar(N,x=>terms.reduce((a,g)=>a+g.w*BigInt(g.bit(x)),0n));
   const hat=ar(N,s=>value.reduce((a,x,j)=>a+sign(s&j)*x,0n));
   const target=new Set([0]);hat.forEach((c,s)=>{if(c!==0n)spanAdd(target,s);});
   const energies=(k,a,v)=>{
    const prefixMask=(1<<k)-1, vm=v&prefixMask, vz=v>>k,m=1<<(n-k);
    const E=hat.reduce((sum,h,s)=>sum+((s&prefixMask)===a&&parity(s&v)?h*h:0n),0n);
    let bracket=0n;
    if(k<=Math.floor(n/2)){
     for(let z=0;z<m;z++)for(let y=0;y<=prefixMask;y++)for(let p=0;p<=prefixMask;p++){
       const x=y|(z<<k),r=p|(z<<k),s=p|((z^vz)<<k);
       let subtotal=0n;
       for(const t of terms)for(const u of terms)subtotal+=t.w*u.w*BigInt(t.bit(x))*(BigInt(u.bit(r))-sign(a&vm)*BigInt(u.bit(s)));
       bracket+=sign(a&y)*sign(a&p)*subtotal;out.duplicateTerms++;
     }
     if((bracket<<BigInt(n-k))!==2n*E)throw Error("duplicate energy");
    }
    const t=Math.min(k,Math.floor(n/3)),d=1<<t;
    if(t){
      const rowBits=Math.floor((n-t)/2), colBits=n-t-rowBits;
      const g=ar(m,()=>0n), insideMask=d-1;
      for(let ir=0;ir<(1<<rowBits);ir+=d)for(let jr=0;jr<(1<<colBits);jr+=d){
        out.tiledSiteCalls++;
        for(let i=ir;i<ir+d;i++)for(let j=jr;j<jr+d;j++){
          const outer=i|(j<<rowBits), suffix=outer>>(k-t);
          const outerParity=sign((a>>t)&outer);
          let inner=0n;
          for(const term of terms){
            let even=0,odd=0;
            for(let c=0;c<d;c++)if(term.bit(c|(outer<<t))){
              if(parity((a&insideMask)&c))odd++;else even++;
            }
            inner+=term.w*BigInt(even-odd);
          }
          g[suffix]+=outerParity*inner;out.tiledPairs++;
        }
      }
      const check=g.reduce((acc,gz,z)=>acc+gz*(gz-sign(a&vm)*g[z^vz]),0n);
      if((check<<BigInt(n-k))!==2n*E)throw Error("tiled energy");
      for(let z=0;z<m;z++)if(g[z]!==ar(1<<k,y=>sign(a&y)*value[y|(z<<k)]).reduce((a,x)=>a+x,0n))throw Error("tiled coefficient");
    }
    out.prefixes++;
    return E;
   };
   for(let k=0;k<=n;k++)for(let s=0;s<4;s++)energies(k,rand(1<<k),rand(N));
   const discovered=new Set([0]);
   for(;;){
    let witness=0;
    const basis=new Set([0]);
    for(let v=1;v<N;v++)if([...discovered].every(s=>!parity(s&v))&&spanAdd(basis,v)){
      if(energies(0,0,v)!==0n){witness=v;break;}
    }
    if(!witness)break;
    let a=0;
    for(let k=1;k<=n;k++)if(energies(k,a,witness)===0n)a|=1<<(k-1);
    if(hat[a]===0n||!parity(witness&a)||!spanAdd(discovered,a))throw Error("span witness");
   }
   if(discovered.size!==target.size||[...discovered].some(s=>!target.has(s)))throw Error("span");
   for(let v=0;v<N;v++){
     if([...discovered].every(s=>!parity(s&v))!==value.every((z,x)=>z===value[x^v]))throw Error("period");
     out.periodDecisions++;
   }
   out.spanRecoveries++;out.fixtures++;out.labels+=+(f%2===0);out.rawScores+=+(f%2===1);
 }
 for(const n of [53,124,577,1024,19383,1e7])for(const delta of [1/16,1/1024,1/524288]){
  const eta=delta/3,k0=Math.floor(eta*n/4);
  if((1-eta)*(n+k0)>n-(3/4)*eta*n+1e-9||Math.min(k0+1,Math.floor(n/3))<eta*n/4-1)throw Error("crossover");
  out.roundingChecks++;
 }
 return out;
}
console.log(JSON.stringify(replay()));
