'use strict';
const ok=(x,s)=>{if(!x)throw Error(s);}, R=n=>Array.from({length:n},(_,i)=>i);
const key=(a,b)=>a<b?a+':'+b:b+':'+a,ring=V=>V.map((x,i)=>[x,V[(i+1)%V.length]]);
const n=18,k=7,slots=R(k).map(i=>2*i), left=R(k).map(i=>n+2*i), right=left.map(v=>v+1),N=n+2*k;
const H=R(n).flatMap(x=>slots.includes(x)?[x,left[slots.indexOf(x)],right[slots.indexOf(x)]]:[x]);
const B=[0,1,2].map(j=>R(n).filter(i=>i%3===j)),T=left.concat(right);
const full=ring(H).concat(...B.map(ring),ring(T)),dict=new Set(full.map(([a,b])=>key(a,b)));
ok(dict.size===2*N,'simple');const Adj=R(N).map(()=>[]);for(const [a,b] of full){Adj[a].push(b);Adj[b].push(a);}
ok(Adj.every(a=>a.length===4),'degree');
for(let a=0;a<N;++a)for(let b=a+1;b<N;++b)for(let c=b+1;c<N;++c){
 const gone=new Set([a,b,c]),s=R(N).find(z=>!gone.has(z)),vis=new Set([s]),q=[s];
 while(q.length)for(const w of Adj[q.pop()])if(!gone.has(w)&&!vis.has(w)){vis.add(w);q.push(w);}
 ok(vis.size===N-3,'not 4-connected');
}
const reduced=ring(R(n)).concat(...B.map(ring)),A=R(n).map(()=>[]);
reduced.forEach(([a,b],id)=>{A[a].push([b,id]);A[b].push([a,id]);});
let checked=0,max=0,multi=0,witness;
function lift(V,S){
 const present=slots.map(j=>S.includes(j));if(!present[0])return; ++checked;
 const routes=new Map();let blocks=0,length=0;
 for(let a=0;a<k;++a)if(present[a]){
  let t=a;while(t+1<k&&!present[t+1])++t;
  if(t>a){++blocks;length=Math.max(length,t-a);}
  routes.set(slots[a],left.slice(a,t+1).concat(right.slice(a,t+1).reverse()));
 }
 const W=[];
 for(let j=0;j<n;++j){const a=V[j],id=S[j];W.push(a);if(routes.has(id)){const p=routes.get(id);W.push(...(a===id?p:p.slice().reverse()));}}
 ok(W.length===N&&new Set(W).size===N&&ring(W).every(([a,b])=>dict.has(key(a,b))),'rail lift');
 if(length>max){max=length;witness={V,W,missing:present.map((b,i)=>b?-1:i).filter(i=>i>=0)};}
 if(blocks>=2)++multi;
}
function go(x,I,V,S){if(V.length===n){for(const [y,e] of A[x])if(y===0&&e>S[0])lift(V,S.concat(e));return;}
 for(const [y,e] of A[x])if(!(I>>y&1))go(y,I|(1<<y),V.concat(y),S.concat(e));}
go(0,1,[0],[]);
ok(checked>0&&max>=5,'long omitted block');
console.log(JSON.stringify({N,k,checked,max,multi,deletedTriples:N*(N-1)*(N-2)/6,witness}));