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

function crosses(w,es) {
 const n=w.length,m=Math.max(...w)+1,removed=new Set(es.flat()),eat=Array(n).fill(0),spokes=new Set(),pair=[];
 for(const [i,j] of es) {
  assert.equal(w[i],w[next(j,n)]); assert.equal(w[j],w[next(i,n)]);
  pair.push([i,next(j,n)],[j,next(i,n)]);
  for(const v of [i,next(i,n),j,next(j,n)]) ++eat[v];
 }
 const back=range(n).filter(i=>eat[i]===2); assert(back.length<=1);
 for(const v of range(n)) if(eat[v]===1)spokes.add(v);
 const all=w.flatMap((c,i)=>[[i,next(i,n)],[i,n+c]]);
 const edges=all.filter((_,i)=>i%2===0?!removed.has(i/2):spokes.has((i-1)/2));
 const adj=range(n+m).map(()=>[]);
 for(const [a,b] of edges){adj[a].push(b);adj[b].push(a);}
 assert(adj.every((a,i)=>a.length===(i<n&&!back.includes(i)?2:(a.length?2:0))));
 const start=range(n).find(i=>adj[i].length);
 const walk=[start];let v=start,p=-1;
 do {const u=adj[v].find(x=>x!==p);p=v;v=u;if(v!==start)walk.push(v);} while(v!==start);
 assert.equal(walk.length,edges.length);
 assert.equal(walk.length,new Set(walk).size);
 const N=walk.length, V=new Set(walk), index=new Map(all.map(([a,b],i)=>[key(a,b),i]));
 const core=walk.map((v,i)=>index.get(key(v,walk[next(i,N)])));
 const seen=new Set(core), insert=new Map;
 for(let i=0;i<all.length;i++) if(!seen.has(i)) {
   const v=all[i].find(v=>V.has(v)); assert.notEqual(v,undefined);
   if(!insert.has(v))insert.set(v,[]);insert.get(v).push(i);
 }
 const ham=walk.flatMap((v,i)=>[...(insert.get(v)||[]),core[i]]);
 assert.equal(ham.length,2*n); assert.equal(new Set(ham).size,ham.length);
 assert(ham.every((i,j)=>all[i].some(v=>all[ham[next(j,ham.length)]].includes(v))));
 assert(ham.some((i,j)=>i%2===1&&ham[next(j,ham.length)]%2===1));
 return back.length;
}

function choose(D,mark,fixed){
 const N=new Set(D.map(d=>d.e)).size;
 const safe=(u,v)=>{const x=D[u],y=D[v];return x.e===y.e&&x.id!==mark&&y.id!==mark&&x.id!==fixed&&y.id!==fixed;};
 if(N===2){
   const x=D.find(d=>d.id===fixed) || D.find(d=>d.e===D.find(d=>d.id===mark).e&&d.id!==mark);
   const y=D.find(d=>d.e!==x.e&&d.a===x.a&&d.b===x.b);
   assert(y);const S=new Set([x.id,y.id]);verify(D,S,mark,fixed);return S;
 }
 let at=-1,dist=0;
 for(let i=0;i<D.length;i++){
   const j=next(i,D.length),k=next(j,D.length);
   if(safe(i,j)){at=i;dist=1;break;}
   if(D[j].id===mark&&safe(i,k)){at=i;dist=2;break;}
 }
 assert(at>=0);
 const Z=D.slice(at).concat(D.slice(0,at)),x=Z[0],y=Z[dist],T=Z.slice(1,dist).concat(Z.slice(dist+1));
 const u=x.a,v=x.b;assert.equal(y.a,v);assert.equal(y.b,u);
 const f=x=>x===v?u:x, J=T.map(d=>({...d,a:f(d.a),b:f(d.b)}));
 const S=choose(J,mark,fixed),A=aux(J,S,u);
 const ends=range(A.length).filter(i=>A[i].length===1);
 const label=i=>T[i>>1][i%2?'b':'a'];assert.equal(ends.length,2);
 const x1=ends.find(i=>label(i)===u);assert(x1!==undefined);
 const [p,z]=walk(A,x1);assert(!z&&p.length===A.length&&label(p.at(-1))===v);
 const alpha=A.length-1,beta=0;assert.equal(Math.abs(p.indexOf(alpha)-p.indexOf(beta)),1);
 S.add((p.indexOf(alpha)<p.indexOf(beta)?y:x).id);
 verify(D,S,mark,fixed);return S;
}
function verify(D,S,mark,fixed){
 assert(!S.has(mark));if(fixed!==null)assert(S.has(fixed));
 assert.equal(S.size,new Set(D.map(d=>d.e)).size);
 noCollision(D,S);
 const A=aux(D,S),[p,h]=walk(A,0);assert(h&&p.length===A.length);
}
const stats={marked:0,mixed:0,literalMarked:0,literalCross:0,literalMixed:0,maxFeet:0};
let rng=139741;function rr(n){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return (rng>>>0)%n;}
function makeAndInsert(k,mixed){
 const kk=k-1,B=dyck(kk),pat=B[rr(B.length)],bits=rr(1<<kk),raw=make(pat,kk,range(kk),bits);
 const perm=sh(range(k)),e=perm[0],rev=rr(2);
 const s=rr(raw.length+1),t=mixed?-1:(s+1+rr(raw.length+1))%(raw.length+2);
 const L=raw.length+(mixed?1:2);let p=0;const D=range(L).map(id=>{
   let a,o;
   if(id===s||id===t){a=e;o=rev^+(id===t);}
   else {const d=raw[p++];a=perm[d.e+1];o=(bits>>d.e&1)^+(pat[p-1]<0);}
   return {e:a,id,a:o?next(a,k):a,b:o?a:next(a,k)};
 });
 return [D,s];
}
for(let k=2;k<=10;k++)for(let j=0;j<3500;j++){
  const [A,u]=makeAndInsert(k,false);choose(A,u,null);++stats.marked;
  const [B,v]=makeAndInsert(k,true);choose(B,null,v);++stats.mixed;
}
function ringFromEdges(n,E){
 const d=range(n).map(()=>[]);for(const [a,b] of E){d[a].push(b);d[b].push(a);}
 d.forEach(sh);
 const s=[0],out=[];while(s.length){const a=d[s.at(-1)];if(a.length)s.push(a.pop());else out.push(s.pop());}
 assert.equal(out.length,2*E.length+1);return out.reverse().slice(0,-1);
}
function handles(w,P,markArc,singleArc){
 const I=new Map;w.forEach((v,i)=>I.set(v+':'+w[next(i,w.length)],i));
 const D=[],pair=[];
 for(let e=0;e<P.length;e++){
  const [a,b]=P[e],u=I.get(a+':'+b),v=I.get(b+':'+a);
  assert(u!==undefined&&v!==undefined);D.push({a,b,id:u,e},{a:b,b:a,id:v,e});
  pair.push([u,v].sort((a,b)=>a-b));
 }
 let mk=null,fx=null;
 if(markArc){mk=I.get(markArc.join(':'));assert(mk!==undefined);}
 if(singleArc){const [a,b]=singleArc;fx=I.get(a+':'+b);assert(fx!==undefined);D.push({a,b,id:fx,e:P.length});}
 for(let i=0;i<pair.length;i++)for(let j=i+1;j<pair.length;j++){
  if(cross(pair[i],pair[j])&&!pair[i].includes(mk)&&!pair[j].includes(mk)){
   crosses(w,[pair[i],pair[j]]);++stats.literalCross;return;
  }
 }
 const S=choose(D.sort((a,b)=>a.id-b.id),mk,fx);check(w,[...S]);
 ++stats[fx===null?"literalMarked":"literalMixed"];
 stats.maxFeet=Math.max(stats.maxFeet,w.length);
}
for(let n=4;n<=32;n++)for(let j=0;j<30;j++){
 const E=range(n).flatMap(i=>[[i,next(i,n)],[i+n,next(i,n)+n],[i,i+n]]);
 const P=E.slice(0,n*3).filter(([a,b])=>a<n&&b<n);
 const w=ringFromEdges(n*2,E),p=P[j%n],mk=j%2?p:[p[1],p[0]];
 handles(w,P,mk,null);
}
for(let n=7;n<=37;n++){
 const s=range(n).map(i=>[i,(i+1)%n]); // pair edges on a cycle
 const d=range(n).map(i=>[next(i,n),modN(i-1,n),modN(i+2,n)]);
 d.forEach(sh);
 const st=[0],out=[];while(st.length){const a=d[st.at(-1)];if(a.length)st.push(a.pop());else out.push(st.pop());}
 const w=out.reverse().slice(0,-1);assert.equal(w.length,3*n);
 handles(w,s.slice(0,2),null,[0,2]);
}
function modN(i,n){return (i+n)%n;}
const B=[0,5,6,7,3,4,5,7,1,6,2,5,3,6,4,7,0,1,2,3,1,0,2,4];
const D=[16,17,20,21].map(i=>({a:B[i],b:B[next(i,B.length)],id:i,e:i===20?16:i}));
for(const i of [16,20]){
 const adj=aux(D,new Set([i,17,21])),[p,sc]=walk(adj,0);
 assert(sc&&p.length===6&&adj.length===8);
}
const k=range(24);
let other=false;
for(let i=0;i<k.length&&!other;i++)for(let j=i+1;j<k.length&&!other;j++)for(let v=j+1;v<k.length&&!other;v++){
 try {check(B,[i,j,v]); other=[i,j,v];} catch(e) { if(e.code!=="ERR_ASSERTION")throw e; }
}
assert(other);console.log(JSON.stringify({stats,blockedWord:B,otherCuts:other}));