'use strict';
// Exact verification of optimized Gold constants, adaptive templates and low-degree path reductions.
const ok=(x,s)=>{if(!x)throw Error(s);};
const fib=[0n,1n];for(let i=2;i<=502;i++)fib.push(fib.at(-1)+fib.at(-2));
const p=[549n,551n],q=[349n,351n];
ok(p[1]+q[1]===902n&&p[1]*(2000n-q[0])===909701n&&2n*(1000n-p[0])===902n,'fixed constants');
let adaptiveLeaves=0;
for(let h=1;h<=10;h++){
 const S=1<<h;
 let ext=[], abs=x=>x<0n?-x:x;
 (function split(a,b){if(b-a===1){ext.push(a);return;}ok((b-a)%2===0,'equipartition');let c=(a+b)/2;split(a,c);split(c,b);})(0,S);
 ok(ext.length===S&&ext.every((a,i)=>a===i),'insertor bisectors');
 // epsilon = 1/100, delta = epsilon/(4*2^h); common denominator.
 const den=400n*BigInt(S);
 for(let j=1;j<=h;j++){
  const T=den/(1n<<BigInt(j));
  for(const e of [-1n,1n])for(const f of [-1n,1n]) {
   ok(100n*abs(2n*(T+e)-(2n*T+f))<=2n*(2n*T+f),'ratio after TV perturbation');
  }
 }
 adaptiveLeaves+=S;
}
for(let n=3;n<=500;n++){
 ok(fib[n]+fib[n-1]===fib[n+1],'path right/no elimination');
 ok(2n*fib[n-1]<=fib[n+1],'path first light');
}
let cases=0, extensions=0;
function degreeTwo(n){
 const E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);
 for(let a=0;a<2**E.length;a++){
  const up=Array(n).fill(0),ne=Array.from({length:n},()=>[]);
  for(let p=0;p<E.length;p++){
   const [i,j]=E[p];if((a>>>p)&1)up[i]|=1<<j;else{ne[i].push(j);ne[j].push(i);}
  }
  if(ne.some(e=>e.length>2))continue;
  let valid=true;
  for(let i=0;i<n;++i)for(let j=i+1;j<n;++j)if((up[i]>>j&1)&&(up[j]&~up[i]))valid=false;
  if(!valid||ne.every(x=>!x.length))continue;
  ++cases;
  const full=(1<<n)-1, X=[], seen=new Set();
  function dfs(I,z){if(I===full){X.push(z);return;}
    for(let x=0;x<n;x++)if(!(I>>x&1)&&up.every((m,j)=>!(m>>x&1)||!!(I>>j&1)))dfs(I|(1<<x),z.concat(x));}
  dfs(0,[]);extensions+=X.length;
  let best;
  for(let i=0;i<n&&!best;i++)if(!seen.has(i)&&ne[i].length){
   const h=[i],V=[];seen.add(i);
   while(h.length){let z=h.pop();V.push(z);for(const j of ne[z])if(!seen.has(j)){seen.add(j);h.push(j);}}
   const endpoint=V.find(v=>ne[v].length===1);
   if(endpoint!==undefined){
     const path=[endpoint];while(path.length<V.length)path.push(ne[path.at(-1)].find(z=>z!==path.at(-2)));
     let [x,y]=path;let [u,v]=path.slice(-2);
     best=[[x,y],[u,v]];
     // Count distinct projected orders to test the Fibonacci matching law.
     ok(BigInt(new Set(X.map(z=>z.filter(t=>V.includes(t)).join())).size)===fib[V.length+1],'Fibonacci LE');
   }else{
     ok(V.length===3||V.length===4,'impossible longer cycle');
     let C=V.flatMap(v=>ne[v].filter(w=>v<w).map(w=>[v,w]));
     const first=C.find(([v,w])=>2*X.filter(z=>z.indexOf(v)<z.indexOf(w)).length===X.length);
     ok(first,'cycle symmetry');best=[first,first];
   }
  }
  const A=[0,0],B=[[0,0],[0,0]];
  for(const z of X){const [f,k]=best.map(([v,w])=>Number(z.indexOf(v)<z.indexOf(w)));++A[f];++B[f][k];}
  for(let i=0;i<2;i++)for(let j=0;j<2;j++)if(B[i][j])ok(A[i]+B[i][j]<=X.length,'Fixed Gold');
 }
}
for(let n=2;n<=6;n++)degreeTwo(n);
console.log({adaptiveLeaves, fibiLengths:498,lowDegreePosets:cases,extensions});
