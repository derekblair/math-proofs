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
const blankPoly=k=>Array(k+1).fill(0n);
let fastJoins=0;
function convolution(A,B,d,k){
 let N=1<<d;
 function lift(X){
   let U=Array.from({length:d+1},()=>Array.from({length:N},()=>blankPoly(k)));
   for(const [m,z] of X)U[pop(m)][m]=z.slice();
   for(let u=0;u<d;u++)for(let m=0;m<N;m++)if(m>>u&1){
    let s=m^(1<<u);for(let a=0;a<=d;a++)for(let p=0;p<=k;p++)U[a][m][p]+=U[a][s][p];
   }
   return U;
 }
 let L=lift(A),R=lift(B),C=Array.from({length:d+1},()=>Array.from({length:N},()=>blankPoly(k)));
 for(let r=0;r<=d;r++)for(let m=0;m<N;m++)for(let a=0;a<=r;a++)for(let p=0;p<=k;p++)if(L[a][m][p])
   for(let q=0;p+q<=k;q++)C[r][m][p+q]+=L[a][m][p]*R[r-a][m][q];
 for(let v=0;v<d;v++)for(let m=0;m<N;m++)if(m>>v&1){
   let s=m^(1<<v);for(let a=0;a<=d;a++)for(let p=0;p<=k;p++)C[a][m][p]-=C[a][s][p];
 }
 fastJoins++;
 let O=new Map;for(let m=0;m<N;m++)if(C[pop(m)][m].some(v=>v!==0n))O.set(m,C[pop(m)][m]);return O;
}
function makeT(q,E,join){
 const B=Array.from({length:q},(_,i)=>i);
 const start=()=>B.reduce((a,_,i)=>({k:'iv',B:B.slice(0,i+1),a}),{k:'leaf',B:[]});
 const br=p=>E.reduce((a,_,e)=>!join||e%2===p?{k:'e',B,a,e}:a,start());
 let T=join?{k:'j',B,a:br(0),b:br(1)}:br(0);
 for(let i=q-1;i>=0;i--)T={k:'fv',B:B.slice(0,i),a:T};
 return T;
}
function childTarget(m,T,k){
 const a=Array.from({length:k},(_,i)=>i).filter(j=>m>>j&1);
 let z=0;for(let j=0;j+1<a.length;j++)if(a[j]+1===a[j+1]&&(T>>a[j]&1))z|=1<<j;
 return z;
}
function compressMask(m,p){
 let z=0;p.forEach((i,j)=>{if(m>>i&1)z|=1<<j;});return z;
}
function expandMask(m,p){
 let z=0;p.forEach((i,j)=>{if(m>>j&1)z|=1<<i;});return z;
}
// Exactly stored positive states; arithmetic transforms at joins are not
// consulted by rank/unrank, which look up only completed nonnegative counts.
const key=(m,G,Z,U,c)=>[m.join(","),G,Z,U,c].join(";");
let usageTransforms=0, totalRows=0, tracedJoins=0,inverseScans=0;
function tablesPositive(Q,D,k,T,join){
 const E=covers(Q), root=makeT(Q.length,E,join);
 function solve(x) {
  const B=x.B, entries=new Map;
  function put(m,G,Z,U,c,v){
   if(!v||c>k)return;
   if(v<0n||c<0||Z&~G)throw Error("illegal count entry");
   const J=key(m,G,Z,U,c),a=entries.get(J);
   if(a)a.v+=v;else entries.set(J,{m,G,Z,U,c,v});
  }
  if(x.k==='leaf')put([],0,0,0,0,1n);
  else {
   const A=solve(x.a);
   if(x.k==='j'){
    const B=solve(x.b), R=1<<k;
    function groups(X){
     const m=new Map;
     for(let s of X.values()){
      const h=s.m+';'+s.G;
      if(!m.has(h))m.set(h,{m:s.m,G:s.G,L:Array.from({length:R},()=>new Map)});
      const a=m.get(h),U=a.L[s.U];
      if(!U.has(s.Z))U.set(s.Z,blankPoly(k));U.get(s.Z)[s.c]=s.v;
     }
     return m;
    }
    function merge(A,B,sgn){
     for(const [z,p] of B){if(!A.has(z))A.set(z,blankPoly(k));const q=A.get(z);for(let h=0;h<=k;h++)q[h]+=sgn*p[h];}
    }
    function lift(X,sgn){
     for(let j=0;j<k;j++)for(let u=0;u<R;u++)if(u>>j&1)merge(X[u],X[u^(1<<j)],sgn);
    }
    const a=groups(A),b=groups(B);
    for(const [h,L] of a)if(b.has(h)){
     const Rr=b.get(h),ids=Array.from({length:2*x.B.length},(_,j)=>j).filter(j=>L.G>>j&1);
     const toDense=Z=>new Map([...Z].map(([f,p])=>[compressMask(f,ids),p]));
     const l=L.L.map(toDense),r=Rr.L.map(toDense);lift(l,1n);lift(r,1n);
     const C=l.map((m,i)=>convolution(m,r[i],ids.length,k));lift(C,-1n);usageTransforms++;
     for(let u=0;u<R;u++)for(const [z,p] of C[u])for(let c=0;c<=k;c++)
      put(L.m,L.G,expandMask(z,ids),u,c,p[c]);
    }
   } else for(const s of A.values()){
    if(x.k==='iv'){
     const i=B.length-1,v=B[i];
     for(let m=1;m<1<<k;m++)if(D[v][pop(m)]?.[childTarget(m,T,k)]>0n)
      for(let g=0;g<4;g++)put([...s.m,m],s.G|(g<<(2*i)),s.Z,s.U,s.c,s.v);
    }else if(x.k==='fv'){
     const i=B.length,m=s.m[i],g=s.G>>(2*i)&3,v=x.a.B[i],clip=(1<<(2*i))-1;
     if((s.Z>>(2*i)&3)===g)
      put(s.m.slice(0,-1),s.G&clip,s.Z&clip,s.U|m,s.c+pop(m)-(g>>1),s.v*(D[v][pop(m)]?.[childTarget(m,T,k)]??0n));
    }else if(x.k==='e'){
     const [u,v]=E[x.e],p=max(s.m[u]),q=min(s.m[v]),bits=(1<<(2*u+1))|(1<<(2*v));
     if(p<q&&(p+1!==q||!(T>>p&1)||(s.G&bits)))put(s.m,s.G,s.Z,s.U,s.c,s.v);
     if(p===q&&!(s.Z&bits)&&(s.G&bits)===bits)put(s.m,s.G,s.Z|bits,s.U,s.c,s.v);
    }else throw Error('bad node');
   }
  }
  x.entries=entries;totalRows+=entries.size;return entries;
 }
 const entries=solve(root), state=entries.get(key([],0,0,(1<<k)-1,k));
 return {root,state,E,D,k,T};
}
function* subsets(m){for(let z=m;;z=(z-1)&m){yield z;if(!z)break;}}
function* reverseTransitions(tab,x,s){
 const {E,D,k,T}=tab;
 function get(c,m,G,Z,U,q){return c.entries.get(key(m,G,Z,U,q));}
 if(x.k==='leaf'){yield {v:1n,w:1n};return;}
 if(x.k==='iv'){
   const i=x.B.length-1,clip=(1<<(2*i))-1;
   if((s.Z&~clip)===0){
     const a=get(x.a,s.m.slice(0,-1),s.G&clip,s.Z,s.U,s.c);
     if(a)yield {a,v:a.v,w:1n};
   }
 }else if(x.k==='fv'){
   const i=x.B.length,v=x.a.B[i],shift=2*i;
   for(let m=1;m<1<<k;m++)if((m&~s.U)===0){
    const w=D[v][pop(m)]?.[childTarget(m,T,k)]??0n;if(!w)continue;
    for(let g=0;g<4;g++){
     const q=s.c-pop(m)+(g>>1);if(q<0)continue;
     for(const u of subsets(m)){
      const a=get(x.a,[...s.m,m],s.G|(g<<shift),s.Z|(g<<shift),(s.U&~m)|u,q);
      if(a)yield {a,v:a.v*w,w,m,vtx:v};
     }
    }
   }
 }else if(x.k==='e'){
   const [u,v]=E[x.e],p=max(s.m[u]),q=min(s.m[v]),bits=(1<<(2*u+1))|(1<<(2*v));
   let Z;
   if(p<q&&(p+1!==q||!(T>>p&1)||(s.G&bits)))Z=s.Z;
   if(p===q&&(s.Z&bits)===bits&&(s.G&bits)===bits)Z=s.Z&~bits;
   if(Z!==undefined){
    const a=get(x.a,s.m,s.G,Z,s.U,s.c);
    if(a)yield {a,v:a.v,w:1n};
   }
 }else if(x.k==='j'){
   for(const Z of subsets(s.Z))for(const U of subsets(s.U))for(const cap of subsets(U)){
     const V=(s.U&~U)|cap;
     for(let c=0;c<=s.c;c++){
       const a=get(x.a,s.m,s.G,Z,U,c),b=get(x.b,s.m,s.G,s.Z^Z,V,s.c-c);
       if(a&&b)yield {a,b,v:a.v*b.v,w:1n};
     }
   }
 }else throw Error('bad inverse node');
}
function choices(tab,R){
 const Q=[];
 function go(x,s,r){
  let total=0n, c=null;
  for(const t of reverseTransitions(tab,x,s)){
   if(c===null&&r<total+t.v)c={t,z:r-total};
   total+=t.v;
  }
  if(total!==s.v||!c)throw Error('inverse mass');
  const {t,z}=c;
  if(x.k==='j'){tracedJoins++;go(x.a,t.a,z%t.a.v);go(x.b,t.b,z/t.a.v);}
  else if(x.k==='fv'){Q[t.vtx]={m:t.m,rank:z%t.w};go(x.a,t.a,z/t.w);}
  else if(x.a)go(x.a,t.a,z);
 }
 go(tab.root,tab.state,R);return Q;
}
function recoverChoiceRank(tab,Q){
 // Infer exact substate from final leaf/membership choices and owned edges.
 // Then invert local mixed radix via same documented transition ordering.
 const {E,k}=tab,q=Q.length,G=Array(q).fill(0);
 for(const [u,v] of E)if(max(Q[u].m)===min(Q[v].m)){G[u]|=2;G[v]|=1;}
 function go(x) {
   const B=x.B,m=B.map(i=>Q[i].m),g=B.reduce((z,i,j)=>z|(G[i]<<(2*j)),0);
   const children=[x.a,x.b].filter(a=>a).map(go), [A,C]=children;
   let U=0,p=0,Z=0,want=null;
   if(A){U=A.s.U;p=A.s.c;for(let j=0;j<B.length;j++){
     let i=x.a.B.indexOf(B[j]);if(i>=0)Z|=(A.s.Z>>(2*i)&3)<<(2*j);
   }}
   if(C){U|=C.s.U;p+=C.s.c;Z|=C.s.Z;}
   if(x.k==='e'){
    let [u,v]=E[x.e];if(max(Q[u].m)===min(Q[v].m))Z|=(1<<(2*B.indexOf(u)+1))|(1<<(2*B.indexOf(v)));
   }
   if(x.k==='fv'){
    const i=x.a.B.at(-1);
    U|=Q[i].m;p+=pop(Q[i].m)-(G[i]>>1);want=Q[i];
   }
   const s=x.entries.get(key(m,g,Z,U,p));if(!s)throw Error('derived state missing');
   let pre=0n;
   for(const t of reverseTransitions(tab,x,s)){
     inverseScans++;
     if(t.a===A?.s&&t.b===C?.s&&(!want||t.m===want.m)){
      const sub=x.k==='j'?A.r+A.s.v*C.r:x.k==='fv'?want.rank+t.w*A.r:A?.r??0n;
      return {s,r:pre+sub};
     }pre+=t.v;
   }
   throw Error('inverse transition not found');
 }
 const a=go(tab.root);if(a.s!==tab.state)throw Error('derived root state mismatch');return a.r;
}
function* comp(n,k,s=0){
 if(k===1){yield [Array.from({length:n},(_,j)=>s+j)];return;}
 for(let i=1;i<=n-k+1;i++)for(const t of comp(n-i,k-1,s+i))
   yield [Array.from({length:i},(_,j)=>s+j),...t];
}
function leafNode(n){return {P:Array.from({length:n},(_,i)=>(1<<i)-1),D:leaf(n)};}
function node(Q,C,join){
 const Q0=close(Q), D=blank(),A=Array.from({length:K+1},()=>[]);
 for(let i=1;i<=K;i++)for(let T=0;T<D[i].length;T++){
  const tab=tablesPositive(Q0,C.map(a=>a.D),i,T,join);D[i][T]=tab.state?.v??0n;A[i][T]=tab;
 }
 return {Q:Q0,C,D,A,P:explicit(Q0,C.map(a=>a.P))};
}
function unrank(N,k,T,r){
 if(r<0n||r>=N.D[k][T])throw Error('rank bound');
 if(!N.C){for(const A of comp(N.P.length,k)){if(!r)return A;r--;}throw Error('leaf');}
 const tab=N.A[k][T],Q=choices(tab,r),B=Array.from({length:k},()=>[]);
 let off=0;
 for(let i=0;i<N.C.length;i++){
  const {m,rank}=Q[i],a=Array.from({length:k},(_,j)=>j).filter(j=>m>>j&1);
  const U=unrank(N.C[i],a.length,childTarget(m,T,k),rank);
  for(let j=0;j<a.length;j++)B[a[j]].push(...U[j].map(u=>u+off));off+=N.C[i].P.length;
 }
 return B;
}
function rank(N,k,T,B){
 if(!N.C){let r=0n;for(const A of comp(N.P.length,k)){if(JSON.stringify(A)===JSON.stringify(B))return r;r++;}throw Error("leaf rank");}
 const Q=[];let off=0;
 for(let i=0;i<N.C.length;i++){
   let m=0, A=[];
   for(let j=0;j<k;j++){
    let z=B[j].filter(u=>u>=off&&u<off+N.C[i].P.length).map(u=>u-off);
    if(z.length){m|=1<<j;A.push(z);}
   }
   Q.push({m,rank:rank(N.C[i],A.length,childTarget(m,T,k),A)});
   off+=N.C[i].P.length;
 }
 return recoverChoiceRank(N.A[k][T],Q);
}
const A=node([0,0],[leafNode(2),leafNode(1)],true), V=[A,node([0,1,0],[leafNode(2),leafNode(1),leafNode(1)],true),
 node([0,1],[A,leafNode(1)],true),node([0,0],[A,leafNode(1)],false),node([0,0],[A,A],true)];
let mapped=0,profileTests=0;
for(const N of V){
 const L=literal(N.P);
 for(let k=1;k<=K;k++)for(let T=0;T<L[k].length;T++){
  let seen=new Set;
  if(N.D[k][T]!==L[k][T])throw Error('count mismatch');
  for(let r=0n;r<N.D[k][T];r++){
   const B=unrank(N,k,T,r), sig=JSON.stringify(B);
   if(seen.has(sig)||rank(N,k,T,B)!==r)throw Error('rank round trip');
   seen.add(sig);let p=0;
   for(let i=0;i<B.length;i++)for(let j=0;j<B[i].length;j++){
    let u=B[i][j];if((N.P[u]&p)!==N.P[u]||(p>>u&1))throw Error('precedence');
    if(j>0&&!(N.P[u]>>B[i][j-1]&1))throw Error('chain');
    if(!j&&i>0&&(T>>(i-1)&1)&&(N.P[u]>>B[i-1].at(-1)&1))throw Error('marked jump');
    p|=1<<u;
   }
   if(p!==(1<<N.P.length)-1)throw Error('labels');
   mapped++;
  }
  if(BigInt(seen.size)!==L[k][T])throw Error('not onto');profileTests++;
 }
}
console.log(JSON.stringify({fixtures:V.length,mapped,profileTests,totalRows,tracedJoins,inverseScans,usageTransforms,fastJoins}));
