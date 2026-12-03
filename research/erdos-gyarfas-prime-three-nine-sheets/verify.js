
"use strict";
const S=Array.from({length:9},(_,i)=>i),G=Array.from({length:27},(_,i)=>i),mod=(x,p)=>(x%p+p)%p;
const compose=(f,g)=>f.map(v=>g[v]), id=S.slice(),one=(x=0)=>x;
function power(x,n,mul,unit=0){let y=unit;for(let i=0;i<n;i++)y=mul(y,x);return y;}
function setup(kind){
 let mul,perm,u,v,H,c;
 if(kind==="heisenberg"){
  const C=i=>[i%3,Math.floor(i/3)%3,Math.floor(i/9)],I=([x,y,z])=>x+3*y+9*z;
  mul=(i,j)=>{const[x,y,z]=C(i),[a,b,d]=C(j);return I([mod(x+a,3),mod(y+b,3),mod(z+d+y*a,3)]);};
  H=[0,1,2];u=1;v=3;c=9;
  const can=t=>Math.min(...H.map(h=>mul(h,t)));
  const names=[...new Set(G.map(can))].sort((a,b)=>a-b);
  perm=G.map(g=>names.map(i=>names.indexOf(can(mul(i,g)))));
 }else{
  // tuples (translation, multiplier exponent), multiplication follows action rightward
  perm=G.map(i=>S.map(s=>mod(s*[1,4,7][Math.floor(i/9)]+i%9,9)));
  const ix=new Map(perm.map((p,i)=>[p.join(),i]));
  mul=(i,j)=>ix.get(compose(perm[i],perm[j]).join());
  H=[0,9,18];u=1;v=9;c=power(u,3,mul);
 }
 const inv=G.map(g=>G.find(t=>mul(g,t)===0));
 const aut=[];
 for(const a of G)for(const b of G){
  if(kind==="heisenberg"&&(!H.includes(a)||a===0))continue;
  if(kind==="modular"&&(!H.includes(b)||b===0))continue;
  const C=mul(mul(mul(inv[b],inv[a]),b),a), map=G.map(i=>{
    if(kind==="heisenberg")return mul(mul(power(a,i%3,mul),power(b,Math.floor(i/3)%3,mul)),power(C,Math.floor(i/9),mul));
    return mul(power(b,Math.floor(i/9),mul),power(a,i%9,mul));
  });
  if(map[u]!==a||map[v]!==b||new Set(map).size!==27)continue;
  if(!G.every(i=>G.every(j=>map[mul(i,j)]===mul(map[i],map[j]))))continue;
  aut.push(map);
 }
 const fixedfree=G.filter(i=>perm[i].every((v,j)=>v!==j));return {perm,inv,aut,fixedfree,mul};
}
function graph(g,perm,inv){
 const A=Array.from({length:90},()=>[]);
 const link=(a,b,p)=>{for(let s=0;s<9;s++){const x=9*a+s,y=9*b+p[s];A[x].push(y);A[y].push(x);}};
 for(let i=0;i<5;i++)link(i,5+i,id);
 for(let i=0;i<4;i++){link(i,i+1,id);link(5+i,6+i,perm[g[i]]);}
 return A;
}
function cycle(A,maxwork=1000000){
 let count=0;const seen=new Uint8Array(A.length),W=[];
 for(const d of [4,8,16,32,64])for(let r=0;r<A.length;r++){
 const go=(u,k)=>{
   if(++count>maxwork)return false;
   if(k===d)return u===r;
   if(u<r||seen[u])return false;
   seen[u]=1;W[k]=u;
   for(const v of A[u])if(go(v,k+1)){seen[u]=0;return true;}
   seen[u]=0;return false;
 };
 if(go(r,0))return {d,W:W.slice(0,d),count};
 if(count>maxwork)return {cut:true,count};
 }
 return {no:true,count};
}
function trial(kind){
 const {perm,inv,aut,fixedfree,mul}=setup(kind),seen=new Set(),hist={},records=[];let total=0,marked=0,max=0,tested=0;
 const key=g=>g.reduce((s,t)=>s*27+t,0);
 for(const a of fixedfree)for(const b of fixedfree)for(const c of fixedfree)for(const d of fixedfree){
   const g=[a,b,c,d],k=key(g);if(seen.has(k))continue;
   for(const T of aut){const z=g.map(v=>T[v]);seen.add(key(z));seen.add(key(z.map(v=>inv[v]).reverse()));}
   total++;
   if(!g.some(u=>g.some(v=>mul(u,v)!==mul(v,u))))marked++;
   tested++;const result=cycle(graph(g,perm,inv));max=Math.max(max,result.count);
   const h=result.no?"no":result.cut?"cut":String(result.d);hist[h]=(hist[h]??0)+1;
   if(result.no||result.cut)throw Error(kind+" unresolved "+g.join(","));
   const W=result.W, A=graph(g,perm,inv);if(W.length!==result.d||new Set(W).size!==W.length||!W.every((v,i)=>A[v].includes(W[(i+1)%W.length])))throw Error("cycle failed");
   if(!halfPath(A,result.d))throw Error("alternate replay failed");
   records.push({g,...result});
 }
 return {kind,automorphisms:aut.length,fixedfree:fixedfree.length,raw:seen.size,total,marked,tested,hist,max,records};
}
function halfPath(A,D){
 const h=D/2,seen=new Uint8Array(A.length),path=[];
 for(let root=0;root<A.length;root++){
  const map=new Map();
  function go(v,q){
   if(q===h){
    const N=path.slice(1),others=map.get(v)??[];
    for(const O of others)if(O.every(t=>!N.includes(t)))return true;
    others.push(N);map.set(v,others);return false;
   }
   seen[v]=1;path[q]=v;
   for(const w of A[v])if(w>root&&!seen[w]&&go(w,q+1)){seen[v]=0;return true;}
   seen[v]=0;return false;
  }
  if(go(root,0))return true;
 }
 return false;
}
function obstruct(){
 const {perm,mul}=setup("heisenberg"),A=Array.from({length:54},()=>[]),z=perm[0];
 if(mul(3,7)===mul(7,3))throw Error("wrong gain pair");
 for(const [u,v,p]of [[0,1,z],[1,2,z],[0,3,z],[1,4,z],[2,5,z],[3,4,perm[3]],[4,5,perm[7]]])
 for(const s of S){const i=u*9+s,j=v*9+p[s];A[i].push(j);A[j].push(i);}
 const non=[4,8,16,32];if(non.some(d=>halfPath(A,d)))throw Error("dyadic obstruction unexpected");
 return {twoCellHeisenbergGroupOrder:G.length,sheets:9,vertices:54,noLengths:non};
}
for(const kind of ["heisenberg","modular"]){
 const {records,...stat}=trial(kind);
 if(stat.raw!==stat.fixedfree**4||stat.total!==stat.tested||records.length!==stat.tested)throw Error("coverage");
 console.log(JSON.stringify(stat));
}
console.log(JSON.stringify(obstruct()));

for(const name of ["cyclic9","elementary9"]){
 const perm=S.map(g=>S.map(s=>name==="cyclic9"?mod(s+g,9):mod(s%3+g%3,3)+3*mod(Math.floor(s/3)+Math.floor(g/3),3)));
 let count=0;const hist={};
 for(const a of S.slice(1))for(const b of S.slice(1))for(const c of S.slice(1))for(const d of S.slice(1)){
   const A=graph([a,b,c,d],perm,[]),r=cycle(A),W=r.W;
   if(!W||W.length!==r.d||new Set(W).size!==W.length||!W.every((v,i)=>A[v].includes(W[(i+1)%W.length]))||!halfPath(A,r.d))
     throw Error("abelian replay");
   hist[r.d]=(hist[r.d]??0)+1;count++;
 }
 if(count!==4096)throw Error("abelian roster"); console.log(JSON.stringify({name,count,hist}));
}
