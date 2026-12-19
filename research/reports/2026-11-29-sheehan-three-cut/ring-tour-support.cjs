'use strict';
const assert=require('node:assert/strict');
const pet=Array.from({length:5},(_,i)=>[[i,(i+1)%5],[i,i+5],[i+5,(i+2)%5+5]]).flat();
const ports=[1,4,5];
const hk=new Map(pet.map(([x,y],i)=>[Math.min(x,y)+','+Math.max(x,y),i]));
const key=(x,y)=>Math.min(x,y)+','+Math.max(x,y);
function rings(start,ban){
 function walk(p,seen){
  if(p.length===10-ban.length)return hk.has(key(p.at(-1),start))?[p]:[];
  return Array.from({length:10},(_,j)=>j).flatMap(j=>!seen.has(j)&&hk.has(key(p.at(-1),j))?
    walk([...p,j],new Set([...seen,j])):[]);
 }
 return walk([start],new Set([start,...ban]));
}
assert.equal(rings(0,[]).length,0);
const nine=rings(1,[0])[0];assert(nine);
function make(t){
 const e=[], w=[], B=2*t;
 const p=Array.from({length:B},(_,u)=>{
  const base=u<t?0:t,j=u-base;
  return [base+(j+t-1)%t,base+(j+1)%t,u<t?u+t:u-t];
 });
 const ID=(u,v)=>u*9+v-1, pair=new Map();
 const add=(a,b)=>{const i=e.length;e.push([a,b]);pair.set(key(a,b),i);return i;};
 for(let u=0;u<B;u++){
  for(const [x,y] of pet)if(x&&y)add(ID(u,x),ID(u,y));
  for(let j=0;j<3;j++)if(p[u][j]>u){const v=p[u][j];add(ID(u,ports[j]),ID(v,ports[p[v].indexOf(u)]));}
 }
 const ring=Array.from({length:t},(_,i)=>i).concat(Array.from({length:t},(_,i)=>2*t-1-i));
 const tally=new Uint8Array(e.length);
 const used=(a,b)=>{const ix=pair.get(key(a,b));assert(ix!==undefined);const d=tally[ix]++;assert(d<2);w.push(2*ix+d);};
 for(let j=0;j<B;j++){
  const u=ring[j], v=ring[(j+1)%B], prev=ring[(j+B-1)%B];
  const a=ports[p[u].indexOf(prev)],b=ports[p[u].indexOf(v)],c=ports.find(x=>x!==a&&x!==b);
  const circle=rings(0,[c])[0];
  assert(circle!==undefined);
  const path=circle.slice(1);
  if(path[0]!==a)path.reverse();
  assert.equal(path[0],a);assert.equal(path.at(-1),b);
  const anchor=path.find(x=>hk.has(key(x,c)));
  assert(anchor!==undefined);
  for(let k=0;k<path.length;k++){
   if(path[k]===anchor){used(ID(u,anchor),ID(u,c));used(ID(u,c),ID(u,anchor));}
   if(k+1<path.length)used(ID(u,path[k]),ID(u,path[k+1]));
  }
  used(ID(u,b),ID(v,ports[p[v].indexOf(u)]));
 }
 return {m:9*B,e,w,rep:e.flatMap(x=>[x,x]),groups:B};
}
function cutTo(m,e,dst){
 const A=Array.from({length:m},()=>new Int16Array(m));
 for(const [u,v] of e){A[u][v]++;A[v][u]++;}
 let flow=0;
 for(;;){
  const par=new Int16Array(m).fill(-1),q=[0];par[0]=0;
  for(let i=0;i<q.length&&par[dst]===-1;i++){const u=q[i];for(let v=0;v<m;v++)if(A[u][v]>0&&par[v]<0){par[v]=u;q.push(v);}}
  if(par[dst]<0)return flow;
  for(let v=dst;v!==0;v=par[v]){A[par[v]][v]--;A[v][par[v]]++;}
  flow++;
 }
}
function rootFromEuler(m,E,used){
 const half=E.flat(),N=E.length,S=new Set(used), wr=Array.from({length:m},()=>[]), nr=Array.from({length:m},()=>[]);
 for(let d=0;d<2*N;d++)(S.has(d>>1)?wr:nr)[half[d]].push(d);
 const mate=new Int32Array(2*N).fill(-1);
 const add=(a,b)=>{mate[a]=b;mate[b]=a;};
 function tours(adj,fn){
  const z=new Set();
  for(let v=0;v<m;v++){
   const st=[[v,-1]],circ=[];
   while(st.length){
    const [u,k]=st.at(-1);let d=adj[u].pop();
    while(d!==undefined&&z.has(d>>1))d=adj[u].pop();
    if(d===undefined){st.pop();if(k>=0)circ.push(k);}
    else {z.add(d>>1);st.push([half[d^1],d]);}
   }
   if(circ.length)fn(circ.reverse());
  }
  return z.size;
 }
 let wt=0;
 assert.equal(tours(wr.map(x=>x.slice()),c=>{
  wt++;for(let j=0;j<c.length;j++)add(c[(j+c.length-1)%c.length]^1,c[j]);
 }),S.size);
 assert.equal(wt,1);
 const ins=Array.from({length:m},()=>[]),outs=Array.from({length:m},()=>[]);
 assert.equal(tours(nr.map(x=>x.slice()),c=>{for(const d of c){outs[half[d]].push(d);ins[half[d^1]].push(d^1);}}),N-S.size);
 for(let i=0;i<m;i++){
  assert.equal(ins[i].length,outs[i].length);
  if(ins[i].length===2){add(...ins[i]);add(...outs[i]);}
  else if(ins[i].length){assert.equal(ins[i].length,1);add(ins[i][0],outs[i][0]);}
 }
 function classes(){
  const cc=new Int32Array(2*N).fill(-1);let c=0;
  for(let j=0;j<2*N;j++)if(cc[j]<0){
   let d=j;
   do{cc[d]=cc[d^1]=c;d=mate[d^1];}while(d!==j);
   c++;
  }
  return {cc,c};
 }
 let merges=0,preserves=0;
 for(let i=0;i<m;i++){
  if(!ins[i].length)continue;
  const a=wr[i][0], b=mate[a],d=ins[i][0],e=mate[d];
  assert.equal(half[a],i);assert.equal(half[b],i);assert.equal(half[d],i);assert.equal(half[e],i);
  const {cc,c}=classes(), target=c-Number(cc[a]!==cc[d]);
  add(a,d);add(b,e);
  if(classes().c!==target){add(a,e);add(b,d);}
  assert.equal(classes().c,target);
  if(target<c)merges++;else preserves++;
 }
 assert.equal(classes().c,1);
 const w=[], ring=[];
 let d=0;do{w.push(half[d]);ring.push(S.has(d>>1));d=mate[d^1];}while(d!==0);
 assert.equal(w.length,N);assert.equal(N,3*m);
 const absent=w.map((_,j)=>!ring[j]&&!ring[(j+N-1)%N]);
 const spokes=w.map((_,j)=>ring[j]!==ring[(j+N-1)%N]);
 assert(!absent.some((u,j)=>u&&absent[(j+1)%N]));
 const usedLeaves=w.map((_,j)=>!absent[j]).filter(Boolean).length;
 const activeCenters=ins.filter(x=>x.length).length;
 for(let i=0;i<m;i++)assert.equal(w.filter((x,j)=>x===i&&spokes[j]).length,ins[i].length?2:0);
 const rootEdges=w.map((x,i)=>[i,(i+1)%N,ring[i]]).concat(w.map((x,i)=>[i,N+x,spokes[i]]));
 const first=ring.indexOf(true);
 const seen=new Set([first]);const stack=[first];while(stack.length){
   const v=stack.pop();for(const [a,b,ok] of rootEdges)if(ok&&(a===v||b===v)){
    const u=a===v?b:a;if(!seen.has(u)){seen.add(u);stack.push(u);}
   }
 }
 assert.equal(seen.size,activeCenters+usedLeaves);
 assert(rootEdges.every(([a,b])=>seen.has(a)||seen.has(b)));
 const deg=new Uint8Array(N+m);for(const [a,b,ok] of rootEdges)if(ok){deg[a]++;deg[b]++;}
 for(const i of seen)assert.equal(deg[i],2);
 assert.equal(usedLeaves,S.size+activeCenters);
 return {merges,preserves,usedLeaves};
}
let edgeFlows=0,totalSplices=0,roots=0;
for(const t of [3,4,5,6,8,10,12,16]){
 const {m,e,w,rep,groups}=make(t);
 assert(e.length===3*m/2&&new Set(w).size===w.length);
 for(let v=1;v<m;v++){assert.equal(cutTo(m,e,v),3);edgeFlows++;}
 const f=rootFromEuler(m,rep,w);
 const extra=f.usedLeaves-2*m;
 assert.equal(extra,groups);roots++;totalSplices+=f.merges+f.preserves;
 console.log(JSON.stringify({t,m,quotientMinCut:6,extra,...f}));
}
console.log(JSON.stringify({nine,patchCycles:ports.map(p=>rings(0,[p])[0]),edgeFlows,totalSplices,roots}));
let seed=0x891a52d1, extraCases=0, extraSplices=0, sixStates=0;
const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>9)%n;};
for(let m=6;m<=20;m++)for(let rep=0;rep<10;rep++){
 const perm=()=>{const x=Array.from({length:m},(_,i)=>i);for(let i=m-1;i;i--){const j=rng(i+1);[x[i],x[j]]=[x[j],x[i]];}return x;};
 const cyc=xs=>xs.map((u,i)=>[u,xs[(i+1)%xs.length]]);
 const p=perm(),q=perm(),r=perm(),k=3+rng(m-5);
 const E=cyc(p).concat(cyc(q),cyc(r.slice(0,k)),cyc(r.slice(k)));
 const a=(rep%4===0?m:rep%4===1?2*m:rep%4===2?2*m+k:3*m);
 const W=Array.from({length:a},(_,i)=>i);
 const stats=rootFromEuler(m,E,W);
 if(a>2*m)sixStates+=a===3*m?m:k;
 extraSplices+=stats.merges+stats.preserves;extraCases++;
}
console.log(JSON.stringify({extraCases,extraSplices,sixStates}));
