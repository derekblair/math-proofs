function cartier(a,active,p,mod=p){
a=a.map(BigInt);if(a.every(x=>!x))return 1;const limit=a.slice();let q=a.length,Q=new Map([['0'.repeat(q),1]]);function mul(A,B){let C=new Map;for(let [x,u]of A)for(let [y,v]of B){let z=[...x].map((b,i)=>String.fromCharCode(b.charCodeAt(0)+y.charCodeAt(i)-48)).join('');if([...z].some((k,i)=>BigInt(k.charCodeAt(0)-48)>limit[i]))continue;C.set(z,((C.get(z)||0)+u*v)%mod)}return new Map([...C].filter(([x,v])=>v));}
for(let M of active){let L=new Map([['0'.repeat(q),1]]);for(let i=0;i<q;i++)if(M>>i&1)L.set('0'.repeat(i)+'1'+'0'.repeat(q-i-1),mod-1);Q=mul(Q,L)}
let h=mod/p,R=new Map([['0'.repeat(q),1]]),P=R;for(let i=1;i<=(p-1)*h;i++){R=mul(R,Q);if(i===h-1)P=R;}
while(a.some(x=>x)){let N=new Map;for(let [x,v] of mul(P,R)){let y='';for(let i=0;i<q;i++){let k=x.charCodeAt(i)-48;if(k%p!=Number(a[i]%BigInt(p)))break;y+=String.fromCharCode(48+Math.floor(k/p));}if(y.length===q)N.set(y,v);}P=N;a=a.map(x=>x/BigInt(p));}
return P.get('0'.repeat(q))||0;
}
function solve(a,pred,p,mod=p){let q=a.length,ans=0,F=(b,f,ls)=>{if(f===(1<<q)-1){ans=(ans+cartier(a.map(x=>BigInt(x)>2n?BigInt(x)-2n:0n),ls,p,mod))%mod;return;}
  if(b!==f)ls=[...ls,b^f];
  for(let i=0;i<q;i++){let t=1<<i;if(f&t)continue;if(b&t){F(b,f|t,ls);continue;}if((pred[i]&f)!==pred[i])continue;F(b|t,BigInt(a[i])===1n?f|t:f,ls);}
};F(0,0,[]);return ans;}
'use strict';
const assert = require('node:assert/strict');
function closure(a){a=a.slice();for(let j=0;j<a.length;j++)for(let i=0;i<a.length;i++)if(a[i]>>j&1)a[i]|=a[j];assert(a.every((x,i)=>!(x>>i&1)));return a;}
const bits=x=>BigInt(x.toString(2).length), ceilLog=x=>x===1n?0n:bits(x-1n);
function grammar(nodes){
 const H=[];
 for(const x of nodes){
   if(x.L!==undefined){H.push({L:BigInt(x.L),B:0n});continue;}
   const full=closure(x.pred), saved=x.child.map((i,j)=>[j,H[i]]).filter(([,h])=>h.L>0n);
   const child=saved.map(([j])=>x.child[j]), L=saved.map(([,h])=>h.L);
   const pred=saved.map(([i])=>saved.reduce((m,[j],k)=>m|((full[i]>>j&1)<<k),0));
   let B=saved.reduce((s,[,h])=>s+h.B,0n);
   for(let i=0;i<L.length;i++)for(let j=0;j<i;j++)if(!(pred[i]>>j&1)&&!(pred[j]>>i&1)){
     const k=L[i]<L[j]?L[i]:L[j], N=L[i]+L[j], ceiling=(N+k-1n)/k;
     B+=k*(ceilLog(ceiling)+2n);
   }
   H.push({L:L.reduce((a,b)=>a+b,0n),B,child,pred,sizes:L});
 }
 return H;
}
function residues(H,p,m=p){
  const out=[];
  for(const x of H){
   if(!x.child){out.push(1);continue;}
   // Incomparability components are ordinally ordered: multiply independently.
   let rest=(1<<x.child.length)-1,W=1;
   while(rest){
     let queue=[31-Math.clz32(rest&-rest)], c=0;
     rest^=1<<queue[0];
     for(let i of queue){
       c|=1<<i;
       for(let j=0;j<x.child.length;j++)if(rest>>j&1&&!(x.pred[i]>>j&1)&&!(x.pred[j]>>i&1)){queue.push(j);rest^=1<<j;}
     }
     assert(c);
     const A=queue.map(i=>x.sizes[i]), P=queue.map(i=>queue.reduce((m,j,k)=>m|((x.pred[i]>>j&1)<<k),0));
     W=W*solve(A,P,p,m)%m;
   }
   out.push(x.child.reduce((v,i)=>v*out[i]%m,W));
  }
  return out;
}
// Independent labelled expansion: always start from raw grammar, NOT normalized grammar.
function expand(nodes,u){
 const x=nodes[u];
 if(x.L!==undefined){const n=Number(x.L);assert(n<=12);return Array.from({length:n},(_,i)=>(1n<<BigInt(i))-1n);}
 const C=x.child.map(i=>expand(nodes,i)), P=closure(x.pred);
 let shift=0;
 const offset=C.map(a=>{const o=shift;shift+=a.length;return o;});assert(shift<=12);
 return C.flatMap((a,i)=>{
   let below=0n;
   for(let j=0;j<C.length;j++)if(P[i]>>j&1)below|=((1n<<BigInt(C[j].length))-1n)<<BigInt(offset[j]);
   return a.map(m=>(m<<BigInt(offset[i]))|below);
 });
}
function literal(pred){
 const full=(1n<<BigInt(pred.length))-1n, memo=new Map([[full,1n]]);
 function f(u){if(memo.has(u))return memo.get(u);let n=0n;for(let i=0;i<pred.length;i++){let b=1n<<BigInt(i);if(!(b&u)&&!(pred[i]&~u))n+=f(u|b);}memo.set(u,n);return n;}
 return f(0n);
}
function reconstruct(H){
 const B=H.at(-1).B;
 let x=0n,M=1n,primes=0;
 for(let p=2;M<=(1n<<B);p++){
  if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(d=>p%d===0))continue;
  const r=BigInt(residues(H,p).at(-1)),q=BigInt(p);
  let k=0n;while((x+k*M)%q!==r)k++;
  x+=k*M;M*=q;primes++;
 }
 assert(x<=1n<<B);
 return [x,primes];
}
const C=L=>({L}),N=(child,pred)=>({child,pred});
const fixtures=[
 [C(0)],
 [C(1),C(0),N([0,1,0],[0,1,2])], // chain through deleted middle
 [C(0),N([0,0],[0,0])], // all slots deleted
 [C(1),C(0),C(2),N([2,1,0],[2,4,0])], // reversed index topological order, deleted middle
 [C(1),N([0,0],[0,0]),N([1,1],[0,0]),N([1,2,2],[0,1,1])], // repeated copied modules
 [C(1),C(2),N([1,0,1,0],[0,0,3,3])], // ordinal sum of two nontrivial components
];
let seed=12190,rand=m=>(((seed=Math.imul(seed,1664525)+1013904223)|0)>>>8)%m;
for(let t=0;t<72;t++){
 const g=[C(0),C(1),C(2)];let sizes=[0,1,2];
 for(let i=0;i<3;i++){
  const child=Array.from({length:1+rand(4)},()=>rand(g.length));
  if(child.reduce((s,c)=>s+sizes[c],0)>10)continue;
  const q=child.length,order=Array.from({length:q},(_,j)=>j);
  for(let k=q-1;k>=1;k--){let j=rand(k+1);[order[k],order[j]]=[order[j],order[k]];}
  const pred=Array(q).fill(0);
  for(let k=0;k<q;k++)for(let j=0;j<k;j++)if(rand(2))pred[order[k]]|=1<<order[j];
  g.push(N(child,pred));sizes.push(child.reduce((s,c)=>s+sizes[c],0));
 }
 fixtures.push(g);
}
let nr=0, nc=0, np=0,mx=0,large=0;
for(let g of fixtures){
 const H=grammar(g), E=g.map((_,i)=>literal(expand(g,i)));
 for(let [p,m] of [[2,2],[3,3],[2,4],[3,9]]){
   const out=residues(H,p,m);
   for(let i=0;i<g.length;i++){assert.equal(BigInt(out[i]),E[i]%BigInt(m));nr++;}
 }
 for(let i=0;i<H.length;i++){
  assert(E[i] <= 1n<<H[i].B);assert(H[i].B <= 4n*BigInt(6)*bits(E[i])); // q≤4
 }
 const [e,k]=reconstruct(H);assert.equal(e,E.at(-1));nc++;np+=k;mx=Math.max(mx,k);
}
for(let [p,m] of [[2,2],[3,3],[2,4],[3,9]]){
 const L=10n**100n+729n,g=[C(0),C(1),C(L),N([2,0,1],[0,1,2]),N([3,1],[0,0]),N([4,4],[0,1])];
 const E=L+2n;
 assert.equal(BigInt(residues(grammar(g),p,m).at(-1)),E*E%BigInt(m));large++;
}
console.log(JSON.stringify({grammars:fixtures.length,perNodeResidues:nr,rootCRT:nc,crtPrimesTotal:np,maxCRTPrimes:mx,hugeHierarchyChecks:large}));
