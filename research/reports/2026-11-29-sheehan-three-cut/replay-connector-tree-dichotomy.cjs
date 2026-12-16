'use strict';
console.log((() => {
const ck=(b,m)=>{if(!b)throw Error(m)},cyc=O=>O.map((u,i)=>[u,O[(i+1)%O.length]]);
const key=(u,v,N)=>Math.min(u,v)*N+Math.max(u,v);
function adj(E,N){const a=Array.from({length:N},()=>[]);for(const[u,v]of E){a[u].push(v);a[v].push(u);}return a;}
function conn(E,N){const A=adj(E,N),S=new Set([0]),Q=[0];for(let i=0;i<Q.length;i++)for(const x of A[Q[i]])if(!S.has(x)){S.add(x);Q.push(x);}return Q.length===N;}
function uf(N,E){const p=Array.from({length:N},(_,i)=>i),root=i=>p[i]===i?i:p[i]=root(p[i]),join=(a,b)=>{p[root(a)]=root(b)};
 E.forEach(([a,b])=>join(a,b));return {root,join};}
let graphs=0,ordered=0,punctured=0,badTotal=0;
const results=[];
const configs=[[[0,3,6],[1,4,7],[2,5,8]],[[0,2,4],[1,6,8],[3,5,7]],[[3,10,2,9],[8,4,7,0,6,1,5]],[[7,3,0],[8,10,2,6],[5,9,4,1]]];
for(let idx=0;idx<configs.length;idx++){const C=configs[idx],forced=idx===3;
 const n=C.flat().length,H=cyc([...Array(n).keys()]),F=C.flatMap(cyc),G=[...H,...F],M=new Set(H.map(e=>key(...e,n)));
 const A=adj(G,n),Q=[0],all=(1<<n)-1;
 let best=Infinity,K=null,cycles=0;
 function walk(u,seen){
  if(seen===all){if(Q[1]<u&&A[u].includes(0)){
   cycles++;const E=cyc(Q),B=E.filter(e=>!M.has(key(...e,n)));if(B.length&&B.length<best){best=B.length;K=E;}
  }return;}
  for(const e of A[u])if(!(seen>>e&1)){Q.push(e);walk(e,seen|1<<e);Q.pop();}
 }
 walk(0,1);ck(K,"alternate");
 if(forced){const R=new Set([[8,9],[10,0],[1,2],[3,4],[5,6]].map(e=>key(...e,n)));K=H.filter(e=>!R.has(key(...e,n))).concat([[3,0],[10,2],[6,8],[5,9],[4,1]]);best=5;ck(!conn(K,n),'comparison switch should be disconnected');}
 const S=new Set(K.map(e=>key(...e,n))),[s,w]=forced?[5,9]:K.find(e=>!M.has(key(...e,n))),[r]=forced?[6]:adj(H,n)[s].filter(v=>!S.has(key(s,v,n))),sr=key(s,r,n),sw=key(s,w,n);
 const D=new Set(F.filter(e=>!S.has(key(...e,n))).map(e=>key(...e,n)));D.add(sw);
 const q=D.size,core=G.filter(e=>key(...e,n)!==sr&&!D.has(key(...e,n)));
 const left=uf(n,F.filter(e=>!D.has(key(...e,n)))),right=uf(n,G.filter(e=>!S.has(key(...e,n))&&key(...e,n)!==sr&&!D.has(key(...e,n))));
 const Z=new Set(),ZZ=adj(core,n);
 if(forced)for(const t of [r,w]){
  function endpoints(x,used){if(used===all){Z.add(x);return;}for(const y of ZZ[x])if(!(used>>y&1))endpoints(y,used|1<<y);}
  endpoints(t,(1<<t)|(1<<s));
 }
 if(forced)ck([...Z].sort((a,b)=>a-b).join(",")==="0,2,4","exact punctured endpoints");
 const T=[];while(T.length<q-1){let add=null;
  for(let i=0;i<n&&!add;i++)for(let j=i+1;j<n;j++)if(!Z.has(i)&&!Z.has(j)&&left.root(i)!==left.root(j)&&right.root(i)!==right.root(j)){add=[i,j];break;}
  ck(add,"connector");T.push(add);left.join(...add);right.join(...add);
 }
 const a=n,b=n+1,N=n+q+1,aux=[[a,b],[a,r],[a,w],[b,s]],bz=[];
 for(let i=0;i<T.length;i++){let c=n+2+i;aux.push([T[i][0],c],[T[i][1],c]);bz.push(aux.length);aux.push([b,c]);}
 const E=aux.concat(core),col=new Uint8Array(E.length),Dg=Array(N).fill(2),avail=Array(N).fill(0),have=Array(N).fill(0);
 Dg[b]=q;Dg[s]=1;for(let i=n+2;i<N;i++)Dg[i]=1;
 for(const[u,v]of E){avail[u]++;avail[v]++;}
 let good=0,bad=0,classified=0;
 function rec(i){
  if(i===E.length){
   const red=E.filter((_,j)=>col[j]),blue=E.filter((_,j)=>!col[j]);if(!conn(red,N)||!conn(blue,N))return;
   ordered++;ck(col[0],"blue ab impossible");
   const P=core.filter((_,j)=>col[aux.length+j]);
   if(!col[3]){
    good++;ck(bz.every(j=>col[j]),'good class fake connector red');
    const root=col[1]?r:w;ck(adj(P.concat([[s,root]]),n).every(a=>a.length===2)&&conn(P.concat([[s,root]]),n),'good lift');
   }else{
    bad++;const j=bz.findIndex(u=>!col[u]);ck(j>=0,"bad connector leaf");
    const z=col[bz[j]-2]?T[j][0]:T[j][1],t=col[1]?r:w,degree=adj(P,n);
    ck(degree.every((a,u)=>a.length===(u===s?0:u===z||u===t?1:2)),"punctured degree");
    const Q=core.filter((_,j)=>!col[aux.length+j]).concat(T);
    ck(Q.length===n&&conn(Q.filter((_,h)=>h!==Q.length-T.length+j),n),"Q minus edge");
   }
   return;
  }
  let [u,v]=E[i];avail[u]--;avail[v]--;
  for(let z=0;z<2;z++)if(have[u]+z<=Dg[u]&&have[v]+z<=Dg[v]&&have[u]+z+avail[u]>=Dg[u]&&have[v]+z+avail[v]>=Dg[v]){
   col[i]=z;have[u]+=z;have[v]+=z;rec(i+1);have[u]-=z;have[v]-=z;
  }
  avail[u]++;avail[v]++;
 }
 rec(0);
 const U=adj(core,n);
 for(const t of [r,w]){
  const P=[];function hp(x,seen){
   if(seen===all){
    punctured++;const Pset=new Set(P.map(e=>key(...e,n))),Q=core.filter(e=>!Pset.has(key(...e,n))).concat(T);
    for(let j=0;j<T.length;j++)if(T[j].includes(x)&&conn(Q.filter((_,h)=>h!==Q.length-T.length+j),n))classified++;
    return;
   }
   for(const y of U[x])if(!(seen>>y&1)){P.push([x,y]);hp(y,seen|1<<y);P.pop();}
  }
  hp(t,(1<<s)|(1<<t));
 }
 ck((forced?good===4&&bad===0:good===2&&bad%2===0)&&classified===bad,'dichotomy count');
 graphs++;badTotal+=bad;results.push({n,q,cycles,best,good,bad,classified,...(forced?{Z:[...Z].sort((a,b)=>a-b),T}: {})});
}
return {graphs,ordered,punctured,badTotal,results};
})());
