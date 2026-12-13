// Run with Node.js. Edges are [integer vertex, free axis], with zero-based axes.
const result = (function main() {
 const n=8, B=(i)=>1<<i, range=(k)=>[...Array(k).keys()], E=[], S=[], C=[];
 const ids=new Map(), sid=new Map(), pair=(v,m)=>[v & ~m,m].join(":");
 for(const i of range(n))for(const v of range(B(n)))if(!(v&B(i))){
  ids.set(pair(v,B(i)),E.length);E.push([v,i]);
 }
 const stars=E.map(()=>[]);
 for(const i of range(n))for(let j=i+1;j<n;j++)for(const v of range(B(n)))if(!(v&(B(i)|B(j)))){
  const mask=B(i)|B(j);sid.set(pair(v,mask),S.length);S.push([v,mask]);
  for(const [base,a] of [[v,i],[v,j],[v|B(i),j],[v|B(j),i]])stars[ids.get(pair(base,B(a)))].push(S.length-1);
 }
 for(const i of range(n))for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)
  for(const v of range(B(n)))if(!(v&(B(i)|B(j)|B(k)))){
   const mask=B(i)|B(j)|B(k);C.push([i,j,k].flatMap(t=>[sid.get(pair(v,mask^B(t))),sid.get(pair(v|B(t),mask^B(t)))]));
  }
 const check=(p)=>{if(!p)throw Error("check failed");};
 const masks=range(S.length).map(i=>1n<<BigInt(i)), stellar=stars.map(F=>F.reduce((a,i)=>a|masks[i],0n));
 function weight(x){let w=0;for(;x;x&=x-1n)w++;return w;}
 let seed=2529;
 const rnd=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*m/4294967296);};
 function pick(pool,k){const chosen=new Set();while(chosen.size<k)chosen.add(pool[rnd(pool.length)]);return [...chosen];}
 function partition(d,j,q) {
  const baseMask=B(d)-1, externalMask=(B(n)-1)^baseMask, direction=B(j);
  let cross=0, parallel=0;
  for(const [s,[v,m]] of S.entries())if(q&masks[s]){
   if(m&externalMask){if((m&externalMask)===direction && !(v&externalMask))cross++;}
   else if((v&externalMask)===direction)parallel++;
  }
  return {cross,parallel};
 }
 const witnesses=[
  {d:4,k:15,total:35,cochain:[[1,3],[2,0],[4,1],[8,1],[7,3]]},
  {d:5,k:20,total:41,cochain:[[16,0],[20,3],[21,1],[27,2],[20,0],[10,2],[25,1]]},
  {d:6,k:27,total:41,cochain:[[46,0],[3,3],[45,1],[15,5],[4,0],[28,0],[24,0]]}
 ];
 const received=witnesses.map(({d,k,total,cochain})=>{
  const q=cochain.reduce((a,[v,t])=>a^stellar[ids.get(pair(v,B(t)))],0n);
  const local=S.reduce((a,[v,m],i)=>v<B(d)&&m<B(d)?a|masks[i]:a,0n);
  check(weight(q&local)===k&&weight(q)===total);
  for(const cs of C)check(cs.filter(i=>Boolean(q&masks[i])).length%2===0);
  return {d,k,total,cochain,costs:range(n).slice(d).map(j=>partition(d,j,q))};
 });
 const fallback=range(E.length);
 const trials=4096;
 for(let t=0;t<trials;t++){
  const d=4+t%3, kCount=1+rnd(17);
  const R=pick(fallback,kCount), q=R.reduce((a,i)=>a^stellar[i],0n);
  const local=S.reduce((a,[v,m],i)=>v<B(d)&&m<B(d)?a|masks[i]:a,0n);
  const k=weight(q&local), w=weight(q);
  let own=k;
  for(let j=d;j<n;j++){
   const {cross,parallel}=partition(d,j,q);
   check(k<=(d-1)*cross+parallel);
   check((k+parallel+(d-1)*cross)%2===0);
   own+=cross+parallel;
  }
  check(own<=w);
  if(w<=41&&w%2)check(k<=[15,20,27][d-4]);
  if(d%2)check(k%2===0);
 }
 return {trials,cubes:C.length,witnesses:received};
})();
console.log(JSON.stringify(result, null, 2));

