"use strict";
const assert=require("node:assert/strict");

const key=(u,v)=>u<v?u+","+v:v+","+u;
const cross=([a,b],[c,d])=>(a<c&&c<b)!==(a<d&&d<b);
const range=n=>Array.from({length:n},(_,i)=>i);
const next=(i,n)=>(i+1)%n;

function check(w,S){
 const n=w.length, m=Math.max(...w)+1;
 assert(S.length>0 && S.length===new Set(S).size);
 const d=Array(n).fill(0),feet=Array.from({length:m},()=>[]);
 const edges=[],used=new Set(S);
 for(const i of S){++d[i];++d[next(i,n)];}
 assert(d.every(x=>x<=1));
 for(let i=0;i<n;i++){
   if(d[i])feet[w[i]].push(i);
   if(!used.has(i))edges.push([i,next(i,n)]);
 }
 for(let j=0;j<m;j++){
   const p=feet[j];
   assert(p.length===0||p.length===2);
   if(p.length===2)for(const i of p)edges.push([i,n+j]);
 }
 const adj=Array.from({length:n+m},()=>[]);
 for(const [x,y] of edges){adj[x].push(y);adj[y].push(x);}
 assert(adj.every((c,i)=>c.length===2||(i>=n&&c.length===0)));
 const stack=[0],seen=new Set([0]);
 while(stack.length)for(const v of adj[stack.pop()])if(!seen.has(v)){seen.add(v);stack.push(v);}
 assert(adj.every((c,i)=>!c.length||seen.has(i)));
 // Construct the distinct Hamilton cycle of the line graph explicitly.
 const all=w.flatMap((x,i)=>[[i,next(i,n)],[i,n+x]]);
 const label=new Map(all.map(([u,v],i)=>[key(u,v),i]));
 const cw=[0];let before=-1,at=0;
 do{const u=adj[at].find(v=>v!==before);before=at;at=u;
    if(at!==0)cw.push(at);}while(at!==0);
 const usedLabels=new Set(cw.map((u,j)=>label.get(key(u,cw[next(j,cw.length)]))));
 const spare=new Map;
 for(let j=0;j<all.length;j++)if(!usedLabels.has(j)){
   const u=all[j].find(v=>seen.has(v));assert(u!==undefined&&!spare.has(u));spare.set(u,j);
 }
 const ham=cw.flatMap((u,j)=>[spare.get(u),label.get(key(u,cw[next(j,cw.length)]))].filter(x=>x!==undefined));
 assert(ham.length===2*n&&new Set(ham).size===2*n);
 assert(ham.every((x,i)=>all[x].some(v=>all[ham[next(i,ham.length)]].includes(v))));
 assert(ham.some((x,i)=>x%2===1&&ham[next(i,ham.length)]%2===1));
 return S.length;
}


// A dart has permanent id (its position), pair identity e, and
// current tail a and head b. The induction works in a formal ring
// with a distinct filler edge after each marked dart.
function noCollision(D,S) {
 for(let i=0;i<D.length;i++) {
   const u=D[i],v=D[next(i,D.length)];
   assert(!(S.has(u.id)&&S.has(v.id)&&u.b===v.a));
 }
}
function aux(D,S,broken) {
 const k=D.length, by=new Map;
 const adj=range(2*k).map(()=>[]);
 const link=(u,v)=>{adj[u].push(v);adj[v].push(u);};
 D.forEach((x,i)=>{
   link(2*i+1,2*next(i,k));
   if(!S.has(x.id)){link(2*i,2*i+1);return;}
   for(const [z,u] of [[x.a,2*i],[x.b,2*i+1]]) {
     if(!by.has(z))by.set(z,[]);
     by.get(z).push(u);
   }
 });
 for(const [z,[u,v,...r]] of by){
   assert(v!==undefined&&r.length===0);
   if(z!==broken)link(u,v);
 }
 return adj;
}
function walk(adj,start) {
 let v=start,prev=-1;const P=[];
 do {
   P.push(v);assert(P.length<=adj.length);
   const u=adj[v].find(x=>x!==prev);
   prev=v;v=u;
 }while(v!==undefined&&v!==start);
 assert.equal(new Set(P).size,P.length);
 return [P,v===start];
}
function verifyAux(D,S) {
 assert.equal(S.size,D.length/2);
 assert.equal(new Set(D.filter(d=>S.has(d.id)).map(d=>d.e)).size,S.size);
 noCollision(D,S);
 const adj=aux(D,S);
 assert(adj.every(x=>x.length===2));
 const [P,closed]=walk(adj,0);
 assert(closed&&P.length===adj.length);
}
function solve(D) {
 assert(D.length>=4&&D.length%2===0);
 const k=D.length;
 const at=D.findIndex((v,i)=>v.e===D[next(i,k)].e);
 assert(at!==-1);
 const Z=D.slice(at).concat(D.slice(0,at));
 const [x,y,...T]=Z,U=x.a,V=x.b;
 assert.equal(y.a,V);assert.equal(y.b,U);assert.notEqual(U,V);
 if(k===4) {
   const q=T.find(d=>d.a===U&&d.b===V);assert(q);
   const S=new Set([x.id,q.id]);verifyAux(D,S);return S;
 }
 const map=v=>v===V?U:v;
 const J=T.map(d=>({...d,a:map(d.a),b:map(d.b)}));
 const S=solve(J);
 const adj=aux(J,S,U);
 const endpoints=adj.map((a,i)=>a.length===1?i:-1).filter(i=>i>=0);
 assert.equal(endpoints.length,2);
 const label=i=>T[i>>1][i%2===0?'a':'b'];
 const start=endpoints.find(i=>label(i)===U);
 assert(start!==undefined);
 const [P,closed]=walk(adj,start);
 assert(!closed&&P.length===adj.length&&label(P.at(-1))===V);
 const alpha=adj.length-1,beta=0;
 assert.equal(Math.abs(P.indexOf(alpha)-P.indexOf(beta)),1);
 const forward=P.indexOf(alpha)<P.indexOf(beta);
 S.add((forward?y:x).id);
 verifyAux(D,S);return S;
}
const memo=new Map([[0,[[]]]]);
function dyck(k) {
 if(!memo.has(k)){
   const A=[];
   for(let j=0;j<k;j++)for(const L of dyck(j))for(const R of dyck(k-1-j))
      A.push([1,...L,-1,...R]);
   memo.set(k,A);
 }
 return memo.get(k);
}
let seed=741183;const rnd=n=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n;
function sh(a){for(let i=a.length-1;i>0;i--){const j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
function make(pat,k,order,bits){
 let id=0,e=0;const st=[];
 return pat.map(t=>{
  const z=t===1?(st.push(e),e++):st.pop(),j=order[z],rev=(bits>>z&1)^(t===-1?1:0);
  const a=j,b=next(j,k);return {id:id++,e:z,a:rev?b:a,b:rev?a:b};
 });
}
let nTemplate=0,nShape=0,nWord=0,maxFeet=0;
for(let k=2;k<=7;k++) for(const pat of dyck(k)){
   ++nShape;
   const perms=[range(k),sh(range(k)),sh(range(k))];
   for(const order of perms)for(let bits=0;bits<(1<<k);bits++){
      const D=make(pat,k,order,bits);verifyAux(D,solve(D));++nTemplate;
   }
}
function selectCycle(w, edges) {
 const E=new Map;
 w.forEach((v,i)=>E.set(v+':'+w[next(i,w.length)],i));
 const seq=[];
 for(const [u,v] of edges) {
   const i=E.get(u+':'+v),j=E.get(v+':'+u),e=seq.length/2;
   assert(i!==undefined&&j!==undefined);
   seq.push({id:i,e,a:u,b:v},{id:j,e,a:v,b:u});
 }
 seq.sort((a,b)=>a.id-b.id);
 return [...solve(seq)];
}
for(let n=5;n<=45;n++)for(let k=1;k<=Math.min(6,(n-1)>>1);k++){
 const es=range(n).flatMap(i=>[[i,next(i,n)],[i+n,next(i,n)+n],[i,i+n]]);
 for(let rep=0;rep<4;rep++){
  const order=sh(es.map(e=>rnd(2)?e.slice():e.slice().reverse()));
  const w=order.flatMap(([u,v],i)=>[2*n+i,u,2*n+i,v,2*n+i]);
  const C=range(n).flatMap(i=>{
    const j=order.findIndex(e=>key(...e)===key(i,next(i,n)));
    assert(j>=0);return [[i,2*n+j],[2*n+j,next(i,n)]];
  });
  const p=selectCycle(w,C);check(w,p);++nWord;maxFeet=Math.max(maxFeet,w.length);
 }
}
console.log(JSON.stringify({nShape,nTemplate,nWord,maxFeet}));