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
function histogram(P){
 let n=P.length,N=1<<n;
 if(!n)return [1n];
 let D=Array.from({length:N},()=>Array(n).fill(null));
 for(let S=0;S<N-1;S++)for(let b=0;b<n;b++)if(!(S>>b&1)&&(S&P[b])===P[b]){
  let z=D[S|1<<b][b];
  if(!z)z=D[S|1<<b][b]=Array(n).fill(0n);
  if(!S)z[0]++;
  for(let a=0;a<n;a++)if(D[S][a]){let d=P[b]>>a&1;for(let c=0;c+d<n;c++)z[c+d]+=D[S][a][c];}
 }
 return D[N-1].reduce((A,b)=>b?A.map((v,i)=>v+b[i]):A,Array(n).fill(0n));
}
function topo(P){
 let n=P.length,N=1<<n,D=Array(N).fill(0n);D[0]=1n;
 for(let S=0;S<N-1;S++)if(D[S])for(let b=0;b<n;b++)if(!(S>>b&1)&&(S&P[b])===P[b])D[S|1<<b]+=D[S];
 return D[N-1];
}
function moment(P,E){
 let n=P.length, Z=Array(n).fill(0n);
 for(let M=0;M<1<<E.length;M++){
  let par=Array.from({length:n},(_,i)=>i),g=0,ins=0,outs=0,ok=true;
  for(let i=0;i<E.length;i++)if(M>>i&1){
   const [u,v]=E[i];if(outs>>u&1||ins>>v&1){ok=false;break;}
   outs|=1<<u;ins|=1<<v;g++;
   let p=par[u],q=par[v];for(let j=0;j<n;j++)if(par[j]===p)par[j]=q;
  }
  if(!ok)continue;
  let ks=[...new Set(par)],C=par.map(z=>ks.indexOf(z)),Q=Array(ks.length).fill(0);
  for(let i=0;i<E.length;i++)if(!(M>>i&1)){let [u,v]=E[i];Q[C[v]]|=1<<C[u];}
  Z[g]+=topo(Q);
 }
 return Z;
}
const choose=(a,b)=>{let x=1n;for(let i=1;i<=b;i++)x=x*BigInt(a+1-i)/BigInt(i);return x;};
const pc=x=>{let q=0;for(;x;x&=x-1)q++;return q;};
function maskCount(P,L,K){
 const q=P.length,E=covers(P),D=Array(q);
 let count=0n,accepted=0;
 function go(i,u,c,m){
  if(i===q){
   if(u!==((1<<K)-1))return;
   let I=Array(q).fill(0),O=I.slice();
   for(const [a,b] of E){
    let p=31-Math.clz32(D[a]),z=31-Math.clz32(D[b]&-D[b]);if(p>z)return;
    if(p===z){let bit=1<<p;if((O[a]&bit)||(I[b]&bit))return;O[a]|=bit;I[b]|=bit;c--;}
   }
   if(c!==K)return;
   accepted++;count+=m;return;
  }
  for(let x=1;x<(1<<K);x++){
    const a=pc(x);if(BigInt(a)>L[i])continue;
    let z=1n;
    for(let j=1;j<a;j++)z=z*(L[i]-BigInt(j))/BigInt(j);
    D[i]=x;go(i+1,u|x,c+a,m*z);
  }
 }
 go(0,0,0,1n);return [count,accepted];
}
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

  function nice(bags,tree,E){
    const adj=bags.map(()=>[]),own=bags.map(()=>[]);
    for(const [a,b] of tree){adj[a].push(b);adj[b].push(a);}
    E.forEach(([u,v],i)=>{
      const a=bags.findIndex(B=>B.includes(u)&&B.includes(v));if(a<0)throw Error('missing edge bag');own[a].push(i);
    });
    function coercion(T,B){
      for(let v of T.B)if(!B.includes(v))T={k:"fv",B:T.B.filter(w=>w!==v),a:T};
      for(let v of B)if(!T.B.includes(v))T={k:"iv",B:[...T.B,v].sort((a,b)=>a-b),a:T};
      return T;
    }
    function go(u,p){
      let R=null;
      for(let v of adj[u])if(v!==p){
        const C=coercion(go(v,u),bags[u]);
        R=R?{k:"j",B:bags[u],a:R,b:C}:C;
      }
      if(!R)R=coercion({k:"leaf",B:[]},bags[u]);
      for(let i of own[u])R={k:"e",B:bags[u],a:R,e:i};
      return R;
    }
    return coercion(go(0,-1),[]);
  }
function maskTreeDP(T,E,L,K){
 if(K>30)throw Error("prototype uses 30-bit masks");
 const required=(1<<K)-1, M=Array.from({length:L.length},(_,i)=>Array.from({length:required},(_,j)=>j+1).filter(x=>BigInt(pc(x))<=L[i]));
 const W=L.map(v=>{let f=[0n,1n];for(let i=2;i<=K;i++)f[i]=v>=BigInt(i)?f[i-1]*(v-BigInt(i-1))/BigInt(i-1):0n;return f;});
 let rows=0,joins=0;
 function go(x){
  const B=x.B, A=new Map;
  function put(m,i,o,u,c,z){const id=[m.join(','),i.join(','),o.join(','),u,c].join(';'),old=A.get(id);
   if(old)old.z+=z;else A.set(id,{m,i,o,u,c,z});
  }
  if(x.k==='leaf')put([],[],[],0,0,1n);
  else{
   const H=go(x.a),C=x.a.B;
   if(x.k==='iv'||x.k==='fv'){
    const map=B.map(i=>C.indexOf(i)),at=map.indexOf(-1),f=x.k==='fv'?C.findIndex(j=>!B.includes(j)):-1;
    for(let a of H.values()){
     let m=map.map(j=>j<0?0:a.m[j]),i=map.map(j=>j<0?0:a.i[j]),o=map.map(j=>j<0?0:a.o[j]);
     if(x.k==='iv')for(const b of M[B[at]]){let S=m.slice();S[at]=b;put(S,i,o,a.u,a.c,a.z);}
     else {let b=a.m[f],j=pc(b);put(m,i,o,a.u|b,a.c+j,a.z*W[C[f]][j]);}
    }
   }else if(x.k==='e'){
    const [l,r]=E[x.e].map(v=>B.indexOf(v));
    for(const a of H.values()){
     const p=31-Math.clz32(a.m[l]),q=31-Math.clz32(a.m[r]&-a.m[r]),bit=1<<p;
     if(p<q)put(a.m,a.i,a.o,a.u,a.c,a.z);
     if(p===q&&!(a.o[l]&bit)&&!(a.i[r]&bit)){
      let i=a.i.slice(),o=a.o.slice();o[l]|=bit;i[r]|=bit;put(a.m,i,o,a.u,a.c-1,a.z);
     }
    }
   }else if(x.k==='j'){
    const J=go(x.b),groups=new Map;
    for(let a of J.values()){let k=String(a.m);if(!groups.has(k))groups.set(k,[]);groups.get(k).push(a);}
    for(let a of H.values())for(let b of groups.get(String(a.m))??[])
     if(!a.i.some((v,j)=>(v&b.i[j])||(a.o[j]&b.o[j]))){
     put(a.m,a.i.map((v,j)=>v|b.i[j]),a.o.map((v,j)=>v|b.o[j]),a.u|b.u,a.c+b.c,a.z*b.z);joins++;
    }
   }else throw Error("bad node");
  }
  rows+=A.size;return A;
 }
 const H=go(T);let ans=0n;for(let a of H.values())if(a.u===required&&a.c===K)ans+=a.z;
 return [ans,rows,joins];
}
let graphs=0,rows=0,joins=0,prefix=0;
for(let t=0;t<160;t++){
 const {n,E,T:tree}=make(3+rng(4)),P=Array(n).fill(0);
 for(const [u,v] of E)P[v]|=1<<u;
 const Q=close(P),C=covers(Q), H=histogram(Q),K=n-H.findLastIndex(v=>v>0n);
 const L=Array.from({length:n},()=>BigInt(1+rng(2)));
 function recompute(x){
  let y={...x};if(x.a)y.a=recompute(x.a);if(x.b)y.b=recompute(x.b);
  if(x.k==='e'){const [u,v]=E[x.e],i=C.findIndex(([a,b])=>a===u&&b===v);return i<0?y.a:{...y,e:i};}
  return y;
 }
 let T=recompute(tree),vis=new Set;
 function scan(x){for(let v of x.B)vis.add(v);if(x.a)scan(x.a);if(x.b)scan(x.b);}
 scan(T);
 for(let i=0;i<n;i++)if(!vis.has(i))T={k:"j",B:[],a:T,b:{k:"fv",B:[],a:{k:"iv",B:[i],a:{k:"leaf",B:[]}}}};
 let A=L.flatMap((z,i)=>Array(Number(z)).fill(i)), N=A.length;
 let G=A.map((v,i)=>A.reduce((x,u,j)=>x|((u===v&&j<i||Q[v]>>u&1)?1<<j:0),0));
 const ext=histogram(G),peak=ext.findLastIndex(v=>v>0n);
 const [a,r,j]=maskTreeDP(T,C,L,K);
 if(N-peak!==K||a!==ext[peak])throw Error(JSON.stringify({Q,K,a:String(a),expect:String(ext[peak])}));
 if(t<50){
  let recovered=[];
  for(let k=1;k<=Math.min(4,N);k++){
   const [d]=maskTreeDP(T,C,L,k);
   const prev=recovered.reduce((z,c,j)=>z+c*choose(N-1-j,k-1-j),0n);
   const c=d-prev;
   if(c!==ext[N-k])throw Error("nonoptimal jump coefficient");
   recovered.push(c);prefix++;
  }
 }
 const huge=L.map((z,i)=>z+10n**(80n+BigInt(i)));
 const [b]=maskTreeDP(T,C,huge,K), [c]=maskCount(Q,huge,K);
 if(b!==c)throw Error("huge mask consistency");
 graphs++;rows+=r;joins+=j;
}
console.log(JSON.stringify({graphs,hugeCrossChecks:graphs,rows,joins,prefix}));
