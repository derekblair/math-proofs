"use strict";
function replay(){
 let seed=89304047;
 const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>9)%n;
 const ar=(n,f)=>Array.from({length:n},(_,i)=>f(i));
 const parity=x=>{let p=0;for(;x;x&=x-1)p^=1;return p;};
 const hi=x=>31-Math.clz32(x);
 function add(piv,v){for(let x=v;x;){const i=hi(x);if(piv[i])x^=piv[i];else{piv[i]=x;return true;}}return false;}
 function span(b){let s=[0];for(const v of b)s=s.concat(s.map(x=>x^v));return s;}
 const digest=xs=>xs.join();
 const stats={fixtures:0,coordinateBlocks:0,obstructedBlocks:0,slices:0,rankAborts:0,validSeedChecks:0,nearDirections:0,farDirections:0,adaptiveChecks:0,trueWitnesses:0,correctedVertices:0,interiorCorruptions:0,quotientCounts:0};
 for(let fixture=0;fixture<187;fixture++){
  const interior=fixture>=185;
  const n=interior?12:6+rnd(5),K=interior?5:1+rnd(n>=9?3:2),L=2*K+1,ell=Math.ceil(Math.log2(L));
  if(3*ell>n)continue;
  const rank=Math.min(n-2*ell,Math.floor(n/ell)-1);
  const d=interior?0:rnd(rank+1),N=1<<n,rows=[],basis=[];
  for(let i=0;i<d;){const a=fixture%3===0?1<<(i*ell):1+rnd(N-1);if(add(basis,a)){rows.push(a);i++;}}
  const spike=(1<<d)-1;
  const background=x=>{const q=rows.reduce((v,m,i)=>v+(parity(x&m)<<i),0);return fixture%2===0?BigInt(q-2):q===spike?3n:0n;};
  const clean=ar(N,background),values=clean.slice(),errors=new Set();
  const J=fixture%11===0?0:K;
  if(interior){errors.add(0);for(let j=0;j<ell;j++)errors.add(1<<(ell+j));}
  else while(errors.size<J){const a=fixture%4===0?rnd(1<<ell):rnd(N);errors.add(a);}
  for(const a of errors)values[a]+=interior?20n:BigInt(5+rnd(20));
  const cap=(v,limit=2*K+1)=>{
    const diff=[];for(let x=0;x<N&&diff.length<limit;x++)if(values[x]!==values[x^v])diff.push(x);
    return diff;
  };
  for(let j=0;j<6;j++){const v=rnd(N),near=cap(v).length<=2*K,literal=rows.every(m=>!parity(v&m));
   if(near!==literal)throw Error("gap");
   stats.nearDirections+=+near;stats.farDirections+=+!near;
  }
  let Q=null;
  for(let g=0;g<=d&&!Q;g++){
    for(let j=0;j<=g&&!Q;j++){
      const block=((1<<ell)-1)<<(j*ell);
      const sub=ar(N,x=>x).filter(x=>!(x&block));
      if(rows.some(r=>r!==0&&(r&block)===r))stats.obstructedBlocks++;
      const votes=new Map();
      for(let u=0;u<L;u++){
        const mask=u<<(j*ell),piv=[],paths=[];
        for(const v of sub){
          if(v===0||!sub.every(x=>values[x^mask]===values[(x^mask)^v]))continue;
          if(add(piv,v))paths.push(v);
        }
        stats.slices++;
        if(n-ell-paths.length>g){stats.rankAborts++;continue;}
        const key=digest(sub.filter(v=>sub.every(x=>values[x^mask]===values[(x^mask)^v])));
        const vote=votes.get(key)??{count:0,paths};vote.count++;votes.set(key,vote);
      }
      const v=[...votes.values()].find(x=>x.count*2>L&&x.paths.length>=ell);
      if(v&&v.paths.slice(0,ell).every(x=>{
        stats.validSeedChecks++;return cap(x).length<=2*K;
      }))Q=v.paths.slice(0,ell);
      stats.coordinateBlocks++;
    }
  }
  if(!Q)throw Error("no bootstrap");
  const shifts=span(Q).slice(0,L);
  const base=x=>{
    const votes=new Map();for(const u of shifts){const y=values[x^u];votes.set(y,(votes.get(y)??0)+1);}
    return [...votes].find(z=>z[1]*2>L)[0];
  };
  for(let x=0;x<N;x++)if(base(x)!==clean[x])throw Error("majority");
  const P=[],probes=[0];
  let U=[0];
  for(let i=0;i<n;i++){
    const e=1<<i;
    const possible=U.filter(u=>probes.every(p=>U.every(s=>base(p^s^e)===base(p^s^u))));
    if(possible.length>1)throw Error("candidate multiplicity");
    if(possible.length){
      const v=e^possible[0],list=cap(v);stats.adaptiveChecks++;
      if(list.length<=2*K){P.push(v);continue;}
      const w=list.find(x=>base(x)!==base(x^v));if(w===undefined)throw Error("missing clean witness");
      probes.push(w);stats.trueWitnesses++;
    }
    U=U.concat(U.map(u=>u^e));
  }
  if(U.length!==(1<<d)||P.length!==n-d||P.some(v=>rows.some(m=>parity(v&m))))throw Error("period space");
  const key=x=>{
    let s=x;const piv=[];for(const v of P)add(piv,v);
    for(let i=n-1;i>=0;i--)if((s&(1<<i))&&piv[i])s^=piv[i];
    return s;
  };
  const table=new Map(U.map(u=>[key(u),base(u)])),corrupt=x=>values[x]!==table.get(key(x));
  const queue=[],found=new Set(),seen=new Set();
  const consider=x=>{if(!seen.has(x)){seen.add(x);if(corrupt(x)){found.add(x);queue.push(x);}}};
  const seeds=new Set();
  for(const v of Q)for(const x of cap(v)){seeds.add(x);seeds.add(x^v);consider(x);consider(x^v);}
  for(let i=0;i<queue.length;i++)for(const q of Q)consider(queue[i]^q);
  for(const x of found)if(!seeds.has(x))stats.interiorCorruptions++;
  if(found.size!==errors.size||[...errors].some(x=>!found.has(x)))throw Error("repair");
  stats.correctedVertices+=found.size;
  for(const t of [-4n,0n,2n]){
    let count=U.filter(u=>base(u)>=t).length*(1<<P.length);
    for(const x of found)count+=Number(values[x]>=t)-Number(table.get(key(x))>=t);
    if(count!==values.filter(y=>y>=t).length)throw Error("count");
    stats.quotientCounts++;
  }
  stats.fixtures++;
 }
 return stats;
}
console.log(JSON.stringify(replay()));
