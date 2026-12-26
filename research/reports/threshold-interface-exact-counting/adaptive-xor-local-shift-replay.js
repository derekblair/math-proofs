/* Independent exact Walsh-vs-literal shift and probe-invariant replay. */
let seed=51223;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>9)%n;
const sign=x=>{let p=1n;while(x){x&=x-1;p=-p;}return p};
const walsh=a=>{a=[...a];for(let k=1;k<a.length;k*=2)for(let i=0;i<a.length;i+=2*k)
 for(let j=i;j<i+k;j++){const [x,y]=[a[j],a[j+k]];a[j]=x+y;a[j+k]=x-y;}return a;};
function solve(rows,d){
 const G=Array(d).fill(0),rhs=Array(d).fill(0);
 for(let [v,b]of rows){for(let j=d-1;j>=0&&v;j--)if(v>>j&1){
  if(!G[j]){G[j]=v;rhs[j]=b;v=0;b=0;break;}v^=G[j];b^=rhs[j];
 }if(b)return null;}
 let out=0;for(let j=0;j<d;j++){if(!G[j])throw Error("nonunique local candidate");if((sign(out&G[j])<0n)!==!!rhs[j])out|=1<<j;}return out;
}
const S={fixtures:0,oracle:0,probes:0,walshComparisons:0,exactCounts:0,noCandidate:0};
for(let n=3;n<=9;n++)for(let f=0;f<15;f++){
 const N=1<<n,rank=f%5===0?n:rnd(n+1),m=Array.from({length:rank},()=>rnd(N)),table=Array.from({length:1<<rank},()=>BigInt(rnd(21)-10));
 const F=Array.from({length:N},(_,x)=>table[m.reduce((z,v,i)=>z+((sign(v&x)<0n?1:0)<<i),0)]);
 if(f%5===1)F[rnd(N)]+=1000n;
 const period=v=>F.findIndex((w,x)=>w!==F[x^v]);let U=[0],V=[0],C=[0];
 for(let j=0;j<n;j++){
  const e=1<<j,rows=[];let impossible=false;
  for(const c of C){const A=walsh(U.map(u=>F[c^u])), B=walsh(U.map(u=>F[c^e^u]));
   for(let i=0;i<A.length;i++){if(A[i]!==B[i]&&A[i]!==-B[i])impossible=true;
    if(A[i]!==0n)rows.push([i,A[i]===B[i]?0:1]);S.walshComparisons++;}
  }
  const a=impossible?null:solve(rows,Math.log2(U.length));
  const literal=U.filter(o=>C.every(c=>U.every(u=>F[c^e^u]===F[c^u^o])));
  if(literal.length!==(a===null?0:1)||literal.length&&literal[0]!==U[a])throw Error("local Walsh");
  if(a===null)S.noCandidate++;
  else{
   const p=e^U[a],x=period(p);S.oracle++;
   if(x<0){V=V.concat(V.map(v=>v^p));continue;}
   C.push(x);S.probes++;
  }
  U=U.concat(U.map(u=>u^e));
  if(U.some(u=>u&&C.every(c=>U.every(v=>F[c^v]===F[c^u^v]))))throw Error("probe invariant");
 }
 const direct=Array.from({length:N},(_,x)=>x).filter(x=>period(x)<0);
 if(direct.length!==V.length||direct.some(v=>!V.includes(v))||N!==U.length*V.length)throw Error("period subgroup");
 for(const T of [-4n,0n,4n]){if(V.length*U.filter(u=>F[u]>=T).length!==F.filter(w=>w>=T).length)throw Error("quotient count");S.exactCounts++;}
 S.fixtures++;
}
console.log(JSON.stringify(S));