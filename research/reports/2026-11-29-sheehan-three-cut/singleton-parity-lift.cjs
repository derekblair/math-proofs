"use strict";
const A=require("node:assert/strict");
const w=[0,3,4,0,2,3,6,2,5,0,1,2,4,6,1,4,5,1,3,5,6],cuts=[1,4,11],L=21,N=28;
const R=n=>Array.from({length:n},(_,i)=>i),mod=(i,n)=>(i%n+n)%n;
const E=w.flatMap((x,i)=>[[i,(i+1)%L,+(i===0)],[i,L+x,0]]);
const Q=R(N).map(()=>[]);
E.forEach(([u,v,t],i)=>{Q[u].push([v,t,i]);Q[v].push([u,-t,i]);});
const pack=(a,b)=>a<b?a+":"+b:b+":"+a;
const quo=new Set(w.map((x,i)=>x+':'+w[(i+1)%L]));
A.equal(quo.size,L);for(let i=0;i<L;i++){A.notEqual(w[i],w[(i+1)%L]);A(!quo.has(w[(i+1)%L]+':'+w[i]));}
const ar=R(N).map(()=>[]);
function actual(S,n,edges) {
 const d=R(n).map(()=>[]); S.forEach((b,i)=>{if(b){const [u,v]=edges[i];d[u].push(v);d[v].push(u);}});
 const len=d.filter(a=>a.length).length;if(!len||d.some(a=>a.length!==0&&a.length!==2))return null;
 const s=d.findIndex(a=>a.length),p=[s];let at=s,prev=-1;
 do{const y=d[at].find(v=>v!==prev);prev=at;at=y;if(at!==s)p.push(at);}while(at!==s);
 if(p.length!==len)return null;
 return p;
}
const allFoot=R(2*L).map(i=>i%2===0?!cuts.includes(i/2):cuts.includes((i-1)/2)||cuts.includes(mod((i-1)/2-1,L)));
const alt=actual(allFoot,N,E);A(alt&&alt.includes(0)&&alt.includes(1));
function nChord(p,n,edges){
 const V=new Set(p),B=new Set(p.map((x,i)=>pack(x,p[(i+1)%p.length])));
 let nc=0;
 for(const [u,v] of edges){
  if(!V.has(u)&&!V.has(v))return -1;
  if(!B.has(pack(u,v))&&V.has(u)&&V.has(v))++nc;
 }
 return nc;
}
function directCount(){
 const hist=new Map(),marked={};let cycles=0;
 function rec(p,seen,s){
  const u=p.at(-1);
  for(const [v] of Q[u]){
   if(v===s&&p.length>2&&p[1]<u){
    ++cycles;const j=nChord(p,N,E);if(j>=0){hist.set(j,(hist.get(j)||0)+1); if(p.some((x,i)=>pack(x,p[(i+1)%p.length])==='0:1'))marked[j]=(marked[j]||0)+1;}
   }else if(v>s&&!(seen>>v&1)){p.push(v);rec(p,seen|(1<<v),s);p.pop();}
  }
 }
 for(let s=0;s<N;s++)rec([s],1<<s,s);
 return [cycles,Object.fromEntries([...hist].sort(([i],[j])=>i-j)),marked];
}
function masks(){
 const hist={},marked={};let at=0;
 for(let b=0;b<(1<<L);b++){
  let parity=0;const S=R(2*L);
  for(let i=0;i<L;i++){
   const c=b>>i&1,d=b>>mod(i-1,L)&1;
   S[2*i]=!c;S[2*i+1]=c!==d;
   if(c!==d)parity^=1<<w[i];
  }
  if(parity)continue;
  ++at;const p=actual(S,N,E);if(p){const j=nChord(p,N,E);if(j>=0){hist[j]=(hist[j]||0)+1;if(!(b&1))marked[j]=(marked[j]||0)+1;}}
 }
 return [at,hist,marked];
}
function lift(p,k,edges=E){
 const volt=new Map(edges.map(([u,v,t])=>[pack(u,v),[u,t]]));
 let s=0;const cycle=[];for(let j=0;j<k;j++)for(let i=0;i<p.length;i++){
  const u=p[i],v=p[(i+1)%p.length],[a,t0]=volt.get(pack(u,v)),t=a===u?t0:-t0;cycle.push(s*N+u);s=mod(s+t,k);
 }
 A.equal(s,0);A.equal(new Set(cycle).size,cycle.length);return cycle;
}
function ham(p,k,flip,edges=E){
 const e=R(k).flatMap(j=>edges.map(([u,v,t])=>[j*N+u,mod(j+t,k)*N+v]));
 const n=p.length,idx=new Map(e.map(([a,b],i)=>[pack(a,b),i])),vtx=new Set(p);
 A.equal(nChord(p,k*N,e),6*k);
 const core=p.map((x,i)=>idx.get(pack(x,p[(i+1)%n]))),visit=new Set(core),I=new Map;
 e.forEach(([u,v],j)=>{
  if(visit.has(j))return;
  const x=vtx.has(u)&&vtx.has(v)?(flip?v:u):(vtx.has(u)?u:v);
  A(vtx.has(x));A(!I.has(x));I.set(x,j);
 });
 const H=p.flatMap((x,i)=>I.has(x)?[I.get(x),core[i]]:[core[i]]);
 A.equal(H.length,e.length);A.equal(new Set(H).size,e.length);
 A(H.every((x,i)=>e[x].some(v=>e[H[(i+1)%H.length]].includes(v))));
 return H.map((x,i)=>pack(x,H[(i+1)%H.length])).sort().join(",");
}
function det(a){
 let old=1n,sgn=1n;
 for(let k=0;k<a.length-1;k++){
  let p=k;while(p<a.length&&a[p][k]===0n)++p;if(p===a.length)return 0n;
  if(k!==p){[a[k],a[p]]=[a[p],a[k]];sgn=-sgn;}
  const v=a[k][k];for(let i=k+1;i<a.length;i++){for(let j=k+1;j<a.length;j++){
   const y=a[i][j]*v-a[i][k]*a[k][j];A.equal(y%old,0n);a[i][j]=y/old;
  }a[i][k]=0n;}old=v;
 }
 return sgn*a.at(-1).at(-1);
}
function closed(n,sign){
 const a=R(n).map(i=>R(n).map(j=>i===j?1n:0n));
 for(const [u,v,t] of E)if(u<n&&v<n)a[u][v]=a[v][u]=t?sign:1n;
 return a;
}
A.equal(det(closed(27,1n)),72n);
A.equal(det(closed(28,1n)),0n);
A.equal(det(closed(28,-1n)),24n);

const [cycles,hist,marked]=directCount(),[maskCount,hist2,marked2]=masks();A.deepEqual(hist,hist2);A.deepEqual(marked,marked2);A.equal(hist[0],1);
const total=Object.entries(hist).reduce((s,[j,c])=>s+BigInt(c)*(2n**BigInt(j)),0n);
for(let k=1;k<=24;k++){const D=lift(alt,k);A.notEqual(ham(D,k,false),ham(D,k,true));}
const transfer=Object.entries(marked).reduce((s,[j,c])=>s+BigInt(c)*(2n**BigInt(j)),0n);

// Both voltage darts lie in the forward-traversed part of the alternate.
// Exact check of the symmetric Laurent determinant at four points.
const E4=E.map(([u,v,t],i)=>[u,v,i===0?2:i===14?-1:0]);
for(let z=1n;z<=4n;z++){
 const a=R(N).map(i=>R(N).map(j=>i===j?z*z:0n));
 for(const [u,v,t] of E4){a[u][v]=z**BigInt(2+t);a[v][u]=z**BigInt(2-t);}
 const r=z*z+1n;A.equal(det(a),z**54n*(2n*z-r)*(10n*r+52n*z));
}
const P=R(L).map(i=>i===0?0:i<=7?2:1);
const F=R(7).map(c=>w.flatMap((u,i)=>u===c?[i-L*P[i]]:[]));
const T=Math.max(...F.map(p=>Math.max(...p)-Math.min(...p))); A.equal(T,39);
const infinite=F.flatMap(p=>R(6).map(h=>p.map(i=>i+L*h)));
const atLeastTwo=(a,b,f)=>f.filter(p=>p.filter(a).length>0&&p.filter(b).length>0).length>=2;
for(const l of R(L)){
 A(atLeastTwo(i=>i<l,i=>i>=l,infinite));
 for(let len=2;len<T;len++)A(atLeastTwo(i=>l<=i&&i<l+len,i=>!(l<=i&&i<l+len),infinite));
}
for(const q of [1,3,4,5,6,7,8]){
 const M=L*q,Fq=F.flatMap(p=>R(q).map(h=>p.map(i=>mod(i+L*h,M))));
 for(const l of R(L))for(let len=2;len<=M/2;len++){
  A(atLeastTwo(i=>mod(i-l,M)<len,i=>mod(i-l,M)>=len,Fq));
 }
}
for(let q=1;q<=24;q++){
 const p=lift(alt,q,E4);A.notEqual(ham(p,q,false,E4),ham(p,q,true,E4));
}

console.log(JSON.stringify({w,cuts,cycles,maskCount,hist,marked,total:String(total),transfer:String(transfer),alt,chord:6,lifts:24,connLifts:24,span:T}));
