// Independent exact check for common-live polynomial compiler with arbitrary Boolean postprocessing.
let seed=12345678; const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
const pc=x=>{let t=0;while(x){x&=x-1;t++}return t};
let rows=0, good=0,bad=0, evals=0, ties=0, corrections=0;
for(let trial=0;trial<160;trial++){
 const n=5+trial%4,k=2+trial%3,N=1<<n,K=1<<k,R=2+(trial%4), M=9+trial%9;
 const nodes=Array.from({length:n},(_,i)=>x=>(x>>i)&1);
 for(let i=0;i<M;i++){const old=nodes.slice(), ids=Array.from({length:1+rnd(4)},()=>rnd(old.length)), op=rnd(3);nodes.push(x=>op===0?1-old[ids[0]](x):op===1?+ids.every(j=>old[j](x)):+ids.some(j=>old[j](x)));}
 const weights=Array.from({length:R},()=>nodes.map(()=>BigInt(rnd(13)-6)*(trial%2?1n:(1n<<85n)+13n)));
 const threshold=Array.from({length:R},(_,j)=>weights[j].reduce((s,w,i)=>s+w*BigInt(nodes[i](rnd(N))),0n));
 const top=Array.from({length:1<<R},()=>rnd(2)); const score=(j,x)=>weights[j].reduce((s,w,i)=>s+w*BigInt(nodes[i](x)), -threshold[j]);
 const truth=x=>top[weights.reduce((s,w,j)=>s|((score(j,x)>=0n?1:0)<<j),0)];
 let count=0, literal=0;
 for(let x=0;x<N;x++)literal+=truth(x);
 for(let a=0;a<N/K;a++){rows++;
  const coeffs=nodes.map(f=>{const c=Array.from({length:K},(_,b)=>BigInt(f(a*K+b)));for(let i=0;i<k;i++)for(let b=0;b<K;b++)if(b&(1<<i))c[b]-=c[b^(1<<i)];return c});
  const t=trial%3, ok=coeffs.every(c=>c.every((v,b)=>!v||pc(b)<=t));if(ok)good++;else bad++;
  if(!ok){for(let b=0;b<K;b++){count+=truth(a*K+b);corrections++;}continue;}
  const block=weights.map((w,j)=>Array.from({length:K},(_,s)=>w.reduce((sum,v,i)=>sum+v*coeffs[i][s],s===0?-threshold[j]:0n)));
  for(let b=0;b<K;b++){let mask=0;for(let j=0;j<R;j++){
    let val=0n;for(let s=0;s<K;s++)if((s&b)===s)val+=block[j][s];if(val!==score(j,a*K+b))throw Error("score");if(val===0n)ties++;if((2n*val+1n>0n)!==(val>=0n))throw Error("tie");if(val>=0n)mask|=1<<j;evals++;
  } count+=top[mask]; }
 }
 if(count!==literal)throw Error("count");
}
console.log(JSON.stringify({rows,good,bad,evals,ties,corrections}));