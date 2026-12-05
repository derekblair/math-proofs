"use strict";
function close(pre){
 let P=pre.slice();
 for(let i=0;i<P.length;i++)for(let j=0;j<P.length;j++)if(P[j]>>i&1)P[j]|=P[i];
 return P;
}
function covers(P){
 const E=[];
 for(let u=0;u<P.length;u++)for(let v=0;v<P.length;v++)if(P[v]>>u&1&&!P.some((_,w)=>P[v]>>w&1&&P[w]>>u&1))E.push([u,v]);
 return E;
}
function explicit(Q,parts){
 const N=parts.reduce((a,b)=>a+b.length,0);let P=Array(N).fill(0),offs=[],s=0;
 for(let i=0;i<parts.length;i++){offs.push(s);s+=parts[i].length;}
 for(let i=0;i<parts.length;i++)for(let j=0;j<parts[i].length;j++){
   const idx=offs[i]+j;P[idx]=parts[i][j]<<offs[i];
   for(let v=0;v<parts.length;v++)if(Q[i]>>v&1)P[idx]|=((1<<parts[v].length)-1)<<offs[v];
 }
 return P;
}
const pop=x=>{let q=0;for(;x;x&=x-1)q++;return q;};
const min=x=>31-Math.clz32(x&-x),max=x=>31-Math.clz32(x);
const K=3;
function blank(){return Array.from({length:K+1},(_,i)=>Array(i?1<<(i-1):0).fill(0n));}
function leaf(n){
 let D=blank(),a=1n;
 for(let k=1;k<=K;k++){
  if(k>n)a=0n;else if(k>1)a=a*BigInt(n-k+1)/BigInt(k-1);
  D[k][0]=a;
 }
 return D;
}
let validMasks=0;
function viaModules(Q,D){
 let B=blank(),q=Q.length,E=covers(Q),M=Array(q);
 for(let k=1;k<=K;k++) {
  function masks(i,U,C){
   if(i<q){for(let s=1;s<1<<k;s++)if(D[i][pop(s)][0]){
    M[i]=s;masks(i+1,U|s,C+pop(s));
   }return;}
   if(U!==(1<<k)-1)return;
   let I=0,O=0;
   for(const [v,w] of E){
    const p=max(M[v]),r=min(M[w]);
    if(p>r)return;
    if(p===r){
      if(O>>v&1||I>>w&1)return;O|=1<<v;I|=1<<w;C--;
    }
   }
   if(C!==k)return;
   validMasks++;
   let forbidden=0;
   for(const [v,w] of E){const p=max(M[v]),r=min(M[w]);
     if(r===p+1&&!(O>>v&1)&&!(I>>w&1))forbidden|=1<<p;
   }
   for(let T=0;T<B[k].length;T++)if(!(T&forbidden)){
     let z=1n;
     for(let v=0;v<q;v++){
      let a=Array.from({length:k},(_,i)=>i).filter(j=>M[v]>>j&1), t=0;
      for(let j=0;j+1<a.length;j++)if(a[j]+1===a[j+1]&&(T>>a[j]&1))t|=1<<j;
      z*=D[v][a.length][t];
     }
     B[k][T]+=z;
   }
  }
  masks(0,0,0);
 }
 return B;
}
let totalOrders=0;
function literal(P){
 const n=P.length,A=blank(),G=(1<<n)-1, cuts=Array.from({length:K+1},()=>[]);
 for(let m=0;m<1<<(n-1);m++)if(pop(m)<K)cuts[pop(m)+1].push(m);
 function ext(S,last,J){
  if(S===G){
   totalOrders++;
   for(let k=1;k<=K;k++)for(const M of cuts[k])if(!(J&~M)){
    let F=0,t=0;
    for(let j=0;j<n-1;j++)if(M>>j&1){if(J>>j&1)F|=1<<t;t++;}
    for(let R=F;;R=(R-1)&F){A[k][R]++;if(!R)break;}
   }
   return;
  }
  const t=pop(S)-1;
  for(let v=0;v<n;v++)if(!(S>>v&1)&&(S&P[v])===P[v]){
   let next=S|1<<v;ext(next,v,last<0||P[v]>>last&1?J:J|1<<t);
  }
 }
 ext(0,-1,0);return A;
}
function childProjection(m,T,k){
 const a=Array.from({length:k},(_,i)=>i).filter(j=>m>>j&1);
 let t=0;for(let j=0;j+1<a.length;j++)if(a[j]+1===a[j+1]&&(T>>a[j]&1))t|=1<<j;
 return [a,t];
}
function* assignments(N,k,T){
 const q=N.children.length,E=covers(N.Q),M=Array(q);
 const opts=N.children.map(C=>Array.from({length:(1<<k)-1},(_,u)=>{
  let m=u+1,[a,t]=childProjection(m,T,k);return {m,a,t,c:C.D[a.length]?.[t]??0n};
 }).filter(z=>z.c>0n));
 function* masks(i,used,comp){
  if(i<q){for(const z of opts[i]){M[i]=z;yield* masks(i+1,used|z.m,comp+z.a.length);}return;}
  if(used!==(1<<k)-1)return;
  let I=0,O=0;
  for(const [u,v] of E){
   let p=M[u].a.at(-1),r=M[v].a[0];if(p>r)return;
   if(p===r){if(O>>u&1||I>>v&1)return;O|=1<<u;I|=1<<v;comp--;}
  }
  if(comp!==k)return;
  for(const [u,v] of E){
   let p=M[u].a.at(-1),r=M[v].a[0];
   if(r===p+1&&(T>>p&1)&&!(O>>u&1)&&!(I>>v&1))return;
  }
  yield [M.slice(),M.reduce((z,a)=>z*a.c,1n)];
 }
 yield* masks(0,0,0);
}
function* comp(n,k,s=0){
 if(k===1){yield [Array.from({length:n},(_,j)=>s+j)];return;}
 for(let i=1;i<=n-k+1;i++)for(const t of comp(n-i,k-1,s+i))
   yield [Array.from({length:i},(_,j)=>s+j),...t];
}
function unrank(N,k,T,x){
 if(x<0n||x>=N.D[k][T])throw Error('rank range');
 if(!N.children){if(T)throw Error('leaf target');for(const S of comp(N.P.length,k)){if(x===0n)return S;x--;}}
 for(const [M,z] of assignments(N,k,T)){
  if(x>=z){x-=z;continue;}
  const blocks=Array.from({length:k},()=>[]);
  let offset=0;
  // Quotient labels in the replay are already in topological order.
  for(let i=0;i<M.length;i++){
   const {c,a,t}=M[i],y=x%c;x/=c;
   const child=unrank(N.children[i],a.length,t,y);
   a.forEach((p,j)=>blocks[p].push(...child[j].map(u=>u+offset)));
   offset+=N.children[i].P.length;
  }
  return blocks;
 }
 throw Error('unrank failed');
}
function rank(N,k,T,A){
 if(!N.children){
  let r=0n;for(const S of comp(N.P.length,k)){if(String(S)===String(A)&&S.every((z,j)=>String(z)===String(A[j])))return r;r++;}
  throw Error('leaf rank failed');
 }
 let offset=0, masks=[], blocks=[];
 for(let i=0;i<N.children.length;i++){
   let B=[],m=0;
   for(let j=0;j<k;j++){
    let b=A[j].filter(u=>u>=offset&&u<offset+N.children[i].P.length).map(u=>u-offset);
    if(b.length){m|=1<<j;B.push(b);}
   }
   masks.push(m);blocks.push(B);offset+=N.children[i].P.length;
 }
 let r=0n;
 for(const [M,z] of assignments(N,k,T)){
  if(!M.every(({m},i)=>m===masks[i])){r+=z;continue;}
  let factor=1n;
  for(let i=0;i<M.length;i++){
    r+=factor*rank(N.children[i],M[i].a.length,M[i].t,blocks[i]);factor*=M[i].c;
  }
  return r;
 }
 throw Error('parent rank failed');
}
const C=n=>({P:Array.from({length:n},(_,i)=>(1<<i)-1),D:leaf(n)});
function node(Q,children){return {Q,children,P:explicit(Q,children.map(a=>a.P)),D:viaModules(Q,children.map(a=>a.D))};}
const B=node([0,0],[C(2),C(1)]), V=[B,node([0,1,0],[C(2),C(1),C(1)]),node([0,1],[B,C(1)]),
                                  node([0,0],[B,C(1)]), node([0,0],[B,B])];
let checked=0,profiles=0;
for(const S of V){
 const exact=literal(S.P);
 for(let k=1;k<=K;k++)for(let T=0;T<S.D[k].length;T++){
  let seen=new Set;
  for(let r=0n;r<S.D[k][T];r++){
   const A=unrank(S,k,T,r), code=JSON.stringify(A);
   if(seen.has(code)||rank(S,k,T,A)!==r)throw Error('rank not inverse');
   seen.add(code);
   let p=0;
   for(let j=0;j<A.length;j++)for(let h=0;h<A[j].length;h++){
    const u=A[j][h];if((S.P[u]&p)!==S.P[u]||(p>>u&1))throw Error('not extension');
    if(h>0&&!(S.P[u]>>A[j][h-1]&1))throw Error("not chain");
    if(h===0&&j>0&&(T>>(j-1)&1)&&(S.P[u]>>A[j-1].at(-1)&1))throw Error("nonjump required");
    p|=1<<u;
   }
   if(p!==(1<<S.P.length)-1)throw Error('not complete');
   checked++;
  }
  if(BigInt(seen.size)!==exact[k][T])throw Error("not onto");
  profiles++;
 }
}
console.log(JSON.stringify({fixtures:V.length,checked,profiles,validMasks}));
