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
const normalize=A=>{let L=[...new Set(A)].sort((a,b)=>a-b);return A.map(x=>L.indexOf(x));};
function countSelected(T,E,n){
 let rows=0,joins=0;
 function go(x){
  const B=x.B,A=new Map;
  function put(r,i,o,U,sgn=1n,shift=0){
   let key=r.join(",")+";"+i+";"+o, old=A.get(key)?.U??[], W=Array(Math.max(old.length,U.length+shift)).fill(0n);
   for(let k=0;k<old.length;k++)W[k]=old[k];
   for(let k=0;k<U.length;k++)W[k+shift]+=sgn*U[k];
   if(W.every(z=>!z))A.delete(key);else A.set(key,{r,i,o,U:W});
  }
  if(x.k==="leaf")put([],0,0,[1n]);
  else{
   const M=go(x.a),C=x.a.B;
   if(x.k==='iv'||x.k==='fv'){
    const ids=B.map(v=>C.indexOf(v)),a=ids.indexOf(-1),P=m=>ids.reduce((s,j,k)=>j>=0&&(m>>j&1)?s|1<<k:s,0);
    for(const z of M.values()){
     let r=ids.map(i=>i>=0?z.r[i]:-1),i=P(z.i),o=P(z.o),L=new Set(z.r).size;
     if(a<0){
      const R=normalize(r);put(R,i,o,z.U,(L-new Set(R).size)%2?-1n:1n);
     }else{
      for(let h=0;h<L;h++){let R=r.slice();R[a]=h;put(R,i,o,z.U);}
      for(let h=0;h<=L;h++){let R=r.map(j=>j>=h?j+1:j);R[a]=h;put(R,i,o,z.U);}
     }
    }
   } else if(x.k==='e'){
      const [a,b,d]=E[x.e],u=B.indexOf(a),v=B.indexOf(b),i=1<<v,o=1<<u;
      for(const z of M.values()){
       if(d&&z.r[u]<z.r[v]||!d&&z.r[u]!==z.r[v])put(z.r,z.i,z.o,z.U);
       if(d&&z.r[u]===z.r[v]&&!(z.i&i)&&!(z.o&o))put(z.r,z.i|i,z.o|o,z.U,-1n,1);
      }
   } else if(x.k==='j'){
    const C=go(x.b),group=new Map;
    for(const z of C.values()){const k=z.r.join(",");if(!group.has(k))group.set(k,[]);group.get(k).push(z);}
    for(const z of M.values())for(const y of group.get(z.r.join(","))??[])if(!(z.i&y.i)&&!(z.o&y.o)){
     let U=Array(y.U.length+z.U.length-1).fill(0n);
     for(let i=0;i<z.U.length;i++)for(let j=0;j<y.U.length;j++)U[i+j]+=z.U[i]*y.U[j];
     put(z.r,z.i|y.i,z.o|y.o,U);joins++;
    }
   }else throw Error("bad node");
  }
  rows+=A.size;return A;
 }
 return [[...go(T).values()][0].U.map(v=>n%2?-v:v),rows,joins];
}
function combined(P){
 const C=covers(P).map(([u,v])=>[u,v,1]);
 for(let u=0;u<P.length;u++)for(let v=u+1;v<P.length;v++)
   if(!(P[v]>>u&1)&&!(P[u]>>v&1))C.push([u,v,0]);
 return C;
}
function makeTree(P,E,kind){
 const n=P.length;let L=0;
 for(const [u,v] of E)L=Math.max(L,v-u);
 let B=Array.from({length:Math.max(1,n-L)},(_,i)=>Array.from({length:Math.min(n,L+1)},(_,j)=>i+j));
 let T=B.slice(1).map((_,i)=>[i,i+1]);
 if(B.length===1&&kind&&E.length){
   // Duplicate the one common bag, place alternating edges into the two
   // branches, and process their shared vertices via a true join.
   const C=B[0];
   const fresh=()=>C.reduce((a,i,k)=>({k:"iv",B:C.slice(0,k+1),a}),{k:"leaf",B:[]});
   function edges(p){let t=fresh();for(let j=p;j<E.length;j+=2)t={k:"e",B:C,a:t,e:j};return t;}
   let t={k:"j",B:C,a:edges(0),b:edges(1)};
   for(let n=C.length-1;n>=0;n--)t={k:"fv",B:C.slice(0,n),a:t};
   return t;
 }
 return nice(B,T,E);
}
let rows=0,joins=0,runs=0;
function check(P,kind){
 const E=combined(P),[actual,r,j]=countSelected(makeTree(P,E,kind),E,P.length), H=histogram(P);
 if(H.some((_,s)=>(actual[s]??0n)!==H.slice(s).reduce((a,g,i)=>a+choose(i+s,s)*g,0n)))
  throw Error(JSON.stringify({P,E,actual:actual.map(String),H:H.map(String)}));
 runs++;rows+=r;joins+=j;
}
for(let n=1;n<=4;n++){
 let C=[];
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)C.push([u,v]);
 let seen=new Set;
 for(let s=0;s<1<<C.length;s++){
  let P=Array(n).fill(0);for(let i=0;i<C.length;i++)if(s>>i&1)P[C[i][1]]|=1<<C[i][0];
  P=close(P);if(seen.has(String(P)))continue;seen.add(String(P));check(P,0);check(P,1);
 }
}
for(let t=0;t<120;t++){
 let n=5+rng(8),P=Array(n).fill(0);
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(v-u>=3||v-u===2&&rng(2))P[v]|=1<<u;
 check(close(P),0);
}
console.log(JSON.stringify({rows,joins,runs}));
