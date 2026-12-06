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
  while(z--){if(C.length>=3)C.splice(rng(C.length),1);C.push(n++);}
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
// Numeric-rank tree decomposition optimizer for small prototypes.
// It executes the full recurrence, with ranks in [0,floor(n/2)) instead of
// symbolic weak orders; not the asymptotically optimized state enumerator.
function optimizer(T,E,n) {
 const K=Math.max(1,n>>1), tab=new Map(), mats=new Map();
 const mkey=(A,B)=>B.flatMap((u,i)=>B.slice(i+1).map(v=>A[u*n+v])).join(',');
 const neutral=()=>new Int8Array(n*n).fill(-1);
 let calls=0,joins=0;
 function closure(B,A,C,e,R){
  const out=neutral(),sol=B.filter(v=>R[v]>=0);
  for(let u of sol)for(let v of sol) out[u*n+v]=Math.max(A?A[u*n+v]:-1,C?C[u*n+v]:-1);
  for(let u of sol)out[u*n+u]=K;
  if(e>=0){const [u,v]=E[e];if(R[u]>=0&&R[v]>=0)out[u*n+v]=out[v*n+u]=Math.min(R[u],R[v]);}
  for(let k of sol)for(let u of sol)for(let v of sol)out[u*n+v]=Math.max(out[u*n+v],Math.min(out[u*n+k],out[k*n+v]));
  return out;
 }
 function all(B,R){
  let key=B.map(v=>v+':'+R[v]).join(','), got=mats.get(key);if(got)return got;
  let S=B.filter(v=>R[v]>=0),pairs=S.flatMap((u,i)=>S.slice(i+1).map(v=>[u,v])),out=[],H=neutral();
  function g(j){if(j===pairs.length){let C=closure(B,H,null,-1,R);if(mkey(H,B)===mkey(C,B))out.push(C);return;}
   let [u,v]=pairs[j];for(let d=-1;d<=Math.min(R[u],R[v]);d++){H[u*n+v]=H[v*n+u]=d;g(j+1);}}
  g(0);mats.set(key,out);return out;
 }
 function solve(x,R,O){
  const B=x.B,key=B.map(v=>R[v]).join(',')+';'+mkey(O,B);
  if(!tab.has(x))tab.set(x,new Map);const hx=tab.get(x);if(hx.has(key))return hx.get(key);
  calls++;
  let A=new Map;
  function add(M,I,w){
   const key=M+';'+mkey(I,B);
   if((A.get(key)?.w??-1)<w)A.set(key,{M,I,w});
  }
  if(x.k==='leaf')add(0,neutral(),0);
  if(x.k==='iv'){
   for(let {M,I,w} of solve(x.a,R,O).values())add(M,closure(B,I,null,-1,R),w);
  }
  if(x.k==='fv'){
   const v=x.a.B.find(v=>!B.includes(v)),S=R.slice(); 
   for(let r=-1;r<K;r++){
    S[v]=r;
    let I=closure(x.a.B,O,null,-1,S);
    for(let {M,I:W,w} of solve(x.a,S,I).values())if(Boolean(M>>v&1)===(r>=0))add(M&~(1<<v),closure(B,W,null,-1,R),w);
   }
  }
  if(x.k==='e'){
   let [u,v]=E[x.e],Eout=closure(B,O,null,x.e,R), mask=(1<<u)|(1<<v);
   for(let {M,I,w} of solve(x.a,R,Eout).values()){
    let D=closure(B,I,null,x.e,R);add(M,D,w);
    if(R[u]>=0&&R[u]===R[v]&&!(mask&M)&&closure(B,I,O,-1,R)[u*n+v]<R[u])add(mask|M,D,w+1);
   }
  }
  if(x.k==='j'){
   for(let I2 of all(B,R)){
    const va=solve(x.a,R,closure(B,O,I2,-1,R));
    for(let {M,I,w} of va.values()){
     const vb=solve(x.b,R,closure(B,O,I,-1,R)),k2=mkey(I2,B);
     for(let z of vb.values())if(!(M&z.M)&&mkey(z.I,B)===k2){
      joins++;add(M|z.M,closure(B,I,I2,-1,R),w+z.w);
     }
    }
   }
  }
  hx.set(key,A);return A;
 }
 const r=solve(T,Array(n).fill(-1),neutral()).get('0;')?.w;
 return {r,calls,joins};
}
function bruteURM(n,E){
 let opt=0;const A=Array.from({length:n},()=>[]);
 for(const [u,v] of E){A[u].push(v);A[v].push(u);}
 const memo=new Map([[0,1]]);
 function perfect(S){
  if(memo.has(S))return memo.get(S);
  const u=31-Math.clz32(S&-S);let c=0;
  for(let v of A[u])if(S>>v&1){c+=perfect(S^1<<u^1<<v);if(c>1){c=2;break;}}
  memo.set(S,c);return c;
 }
 for(let S=0;S<1<<n;S++){
  let w=0;for(let p=S;p;p&=p-1)w++;
  if(w%2===0&&w>2*opt&&perfect(S)===1)opt=w/2;
 }
 return opt;
}
let calls=0,joins=0;
for(let k=0;k<140;k++){
 const {E,T,n}=make(4+rng(4));
 const a=optimizer(T,E,n),b=bruteURM(n,E);
 if(a.r!==b)throw Error(JSON.stringify({k,E,n,a,b}));
 calls+=a.calls;joins+=a.joins;
}
console.log(JSON.stringify({trials:140,calls,joins,width:2}));