// Literal independent checks of the port-star and midpoint identity.
const logs=[];
for(const [cycles,bridge] of [[[10],false],[[12],false],[[14],false],[[16],false],[[18],false],[[10,12],true],[[10,10,10],true],[[12,12],true]]){
 const n=cycles.reduce((a,b)=>a+b,0), G=Array.from({length:n},()=>[]), roots=[];
 const edge=(a,b)=>{G[a].push(b);G[b].push(a);};
 let off=0;
 for(const k of cycles){roots.push(off);for(let i=0;i<k;i++)edge(off+i,off+(i+1)%k);off+=k;}
 if(bridge)for(let j=1;j<roots.length;j++)edge(roots[j-1]+(j>1?2:0),roots[j]);
 const side=new Array(n).fill(-1);
 for(let r=0;r<n;r++)if(side[r]===-1){side[r]=0;const Q=[r];for(const x of Q)for(const y of G[x])if(side[y]===-1){side[y]=1-side[x];Q.push(y);}else if(side[y]===side[x])throw "not bipartite";}
 const record=Array.from({length:n},()=>Array.from({length:n},()=>[])), B=G.map(x=>x.map(()=>0));
 for(let i=0;i<n;i++){
  function walk(P){
   const d=P.length-1,a=P.at(-1);
   if(d===4)B[i][G[i].indexOf(P[1])]++;
   if(d===8){if(new Set(P).size!==9)throw "girth"; if(i<a)record[i][a].push([P[1],P[7]]);return;}
   for(const b of G[a])if(b!==P.at(-2))walk([...P,b]);
  }
  walk([i]);
 }
 let bad=0,seen=[0,0],mid=[0,0],count=0;
 for(let a=0;a<n;a++){
  const S=B[a];for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)mid[side[a]]+=S[i]*S[j];
  for(let b=a+1;b<n;b++){
   const R=record[a][b];
   if(R.length&&!R.every(p=>p[0]===R[0][0])&&!R.every(p=>p[1]===R[0][1]))bad++;
   if(R.length&&side[a]!==side[b])throw "length parity";
   seen[side[a]]+=R.length;
   if(R.length>Math.max(...B[a],...B[b]))count++;
  }
 }
 if(JSON.stringify(seen)!==JSON.stringify(mid))throw [cycles,seen,mid];
 const expect=cycles.includes(16)?8:0;
 if(bad!==expect||count!==expect)throw [cycles,bad,count,expect];
 logs.push({cycles,bridge,seen,bad});
}
console.log(JSON.stringify(logs));
