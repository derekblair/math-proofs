// Exact local transition replay for ranked Kotzig certificates.
// Uses numeric rank realizations, not the complexity-bounded symbolic enumerator.
let seed=87338;function rng(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%m;}
function make(N){
 let n=0,E=[],mask=new Set,sizes={leaf:0,iv:0,fv:0,e:0,j:0};
 function node(k,B,a=null,b=null,e=-1){sizes[k]++;return {k,B,a,b,e,inside:null};}
 function extend(T,B){
  while(T.B.some(v=>!B.includes(v)))T=node('fv',T.B.filter(v=>v!==T.B.find(v=>!B.includes(v))),T);
  for(let v of B)if(!T.B.includes(v))T=node('iv',[...T.B,v].sort((a,b)=>a-b),T);
  return T;
 }
 function rec(B,d){
  if(d===0||n>=N){return extend(node('leaf',[]),B);}
  let C=[...B], z=Math.min(N-n,1+rng(2));
  while(z--){if(C.length>=4)C.splice(rng(C.length),1);C.push(n++);}
  let a=extend(rec(C,d-1),C),T=a;
  if(rng(3)!==0){let b=extend(rec(C,d-1),C);T=node('j',C,a,b);}
  for(let u of C)for(let v of C)if(u<v&&rng(3)!==0){
   let id=u*N+v;if(mask.has(id))continue;
   mask.add(id);E.push([u,v]);T=node('e',C,T,null,E.length-1);
  }
  return extend(T,B);
 }
 let T=rec([],5);
 return {E,T,n,sizes};
}
const bot=-Infinity;
function close(B,K){
 let R=B.map((u,i)=>B.map((v,j)=>i===j?Infinity:K(u,v)));
 for(let k=0;k<B.length;k++)for(let i=0;i<B.length;i++)for(let j=0;j<B.length;j++)
  R[i][j]=Math.max(R[i][j],Math.min(R[i][k],R[k][j]));
 return (u,v)=>{let i=B.indexOf(u),j=B.indexOf(v);return i<0||j<0?bot:R[i][j];};
}
function equal(B,F,G){for(let u of B)for(let v of B)if(F(u,v)!==G(u,v))throw Error('different table');}
function check(T,E,n,rank,chosen){
 let V=Array.from({length:n},(_,i)=>i).filter(i=>rank[i]!==null), all=E.map((_,i)=>i);
 let induced=(k,u,v)=>{if(k<0||rank[u]===null||rank[v]===null)return bot;let [a,b]=E[k];
 return (u===a&&v===b||u===b&&v===a)?Math.min(rank[u],rank[v]):bot;};
 function literal(S){return close(V,(u,v)=>S.reduce((r,k)=>Math.max(r,induced(k,u,v)),bot));}
 function down(x){
  x.B=x.origB||(x.origB=x.B),x.D=x.B.filter(v=>rank[v]!==null);
  if(x.a)down(x.a);if(x.b)down(x.b);
  let a=x.a?.in||(()=>bot),b=x.b?.in||(()=>bot);
  let left=x.a?.edges||[],right=x.b?.edges||[];
  x.edges=[...left,...right,...(x.e<0?[]:[x.e])];
  const sat=x.D;
  x.in=close(sat,(u,v)=>Math.max(a(u,v),b(u,v),induced(x.e,u,v)));
  equal(sat,x.in,literal(x.edges));
 }
 let ok=true;
 function up(x,ext) {
  equal(x.D,ext,literal(all.filter(k=>!x.edges.includes(k))));
  if(chosen.includes(x.e)){
   const [u,v]=E[x.e];
   if(close(x.D,(u,v)=>Math.max(x.a.in(u,v),ext(u,v)))(u,v)>=rank[u])ok=false;
  }
  function child(y,z){if(!y)return;let g=z?.in||(()=>bot);
   up(y,close(y.D,(u,v)=>Math.max(ext(u,v),g(u,v),induced(x.e,u,v))));
  }
  child(x.a,x.b);child(x.b,x.a);
 }
 down(T);up(T,()=>bot);
 const lit=chosen.every(e=>{const [u,v]=E[e];return literal(all.filter(k=>k!==e))(u,v)<rank[u];});
 if(ok!==lit)throw Error('bridge');
 return ok;
}
function pm(n,E,M) {
 let A=Array.from({length:n},()=>[]);
 for(let [u,v] of E)if(M>>u&1&&M>>v&1){A[u].push(v);A[v].push(u)}
 const go=(R)=>{if(!R)return 1;let u=31-Math.clz32(R&-R),s=0;for(let v of A[u])if(R>>v&1){s+=go(R^1<<u^1<<v);if(s>1)return s;}return s;};
 return go(M);
}
function bridgeProof(E,n,matching){
 let rank=Array(n).fill(null),sat=0;
 for(let e of matching){let [u,v]=E[e];sat|=1<<u|1<<v;}
 let rem=sat,R=matching.slice(),h=0;
 while(R.length){
  const e=R.find(e=>{const [u,v]=E[e];let cur=1<<u;
   while(true){let old=cur;for(let k=0;k<E.length;k++)if(k!==e){let [a,b]=E[k];if((rem>>a&1)&&(rem>>b&1)&&((cur>>a&1)||(cur>>b&1)))cur|=1<<a|1<<b;}
    if(cur===old)return (cur>>v&1)===0;
   }
  });
  if(e===undefined)return null;
  const [u,v]=E[e];rank[u]=rank[v]=h++;rem^=1<<u|1<<v;R=R.filter(k=>k!==e);
 }
 return rank;
}
let tests=0, yes=0,nodes=0;
for(let t=0;t<850;t++){
 const g=make(5+rng(10)), {n,E,T,sizes}=g;
 nodes+=Object.values(sizes).reduce((a,b)=>a+b);
 let M=0, matching=[];
 for(let i of E.map((_,i)=>i).sort(()=>rng(2)?-1:1)){
  let [u,v]=E[i],mask=1<<u|1<<v;
  if(!(M&mask)&&rng(4)!==0){M|=mask;matching.push(i);}
 }
 const r=bridgeProof(E,n,matching), unique=pm(n,E,M)===1;
 if(!!r!==unique)throw Error('Kotzig');
 if(r){if(!check(T,E,n,r,matching))throw Error('valid certificate');yes++;tests++;}
 for(let j=0;j<4;j++){
  let r=Array(n).fill(null);for(let e of matching){let [a,b]=E[e];r[a]=r[b]=rng(6)-3;}
  const ok=check(T,E,n,r,matching);if(ok&&!unique)throw Error('false certificate');tests++;
 }
}
console.log(JSON.stringify({tests,yes,nodes,graphs:850,maxWidth:3}));