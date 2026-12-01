"use strict";
function assert(b,m){if(!b)throw Error(m);}
const range=n=>Array.from({length:n},(_,i)=>i);
function dominance(points, queries, columns) {
  const counts = queries.map(() => 0n);
  function process(data, query, coordinate) {
    if (data.length === 0 || query.length === 0) return;
    if (coordinate === columns.length) {
      for (const entry of query) counts[entry.index] += BigInt(data.length);
      return;
    }
    const column = columns[coordinate];
    const records = [...data, ...query].sort((a, b) => {
      if (a.values[column] < b.values[column]) return -1;
      if (a.values[column] > b.values[column]) return 1;
      return Number(a.isQuery) - Number(b.isQuery);
    });
    const middle = Math.floor(records.length / 2);
    const low = records.slice(0, middle);
    const high = records.slice(middle);
    const lowData = low.filter(entry => !entry.isQuery);
    const highQueries = high.filter(entry => entry.isQuery);
    process(lowData, low.filter(entry => entry.isQuery), coordinate);
    process(high.filter(entry => !entry.isQuery), highQueries, coordinate);
    process(lowData, highQueries, coordinate + 1);
  }
  process(
    points.map(values => ({ values, isQuery: false })),
    queries.map((values, index) => ({ values, index, isQuery: true })),
    0
  );
  return counts;
}

function upper(A,k){
 let i=0,j=A.length;
 while(i<j){const t=(i+j)>>1; if(A[t]<=k)i=t+1;else j=t;}
 return i;
}
function stab(vals){
 const ranks=[...new Set(vals)].sort((a,b)=>a<b?-1:a>b?1:0);
 const index=new Map(ranks.map((a,i)=>[a,i]));
 let N=1;while(N<ranks.length)N*=2;
 const lists=range(2*N).map(()=>[]);
 for(let i=0;i+1<vals.length;i++){
   let a=index.get(vals[i]),b=index.get(vals[i+1]);if(a>b)[a,b]=[b,a];
   for(a+=N,b+=N;a<b;a>>=1,b>>=1){
     if(a&1)lists[a++].push(i+1);
     if(b&1)lists[--b].push(i+1);
   }
 }
 return k=>{
   let j=upper(ranks,k)-1, path=[],size=0;
   if(j>=0)for(j+=N;j;j>>=1){size+=lists[j].length;path.push(j);}
   return {size,each:f=>{for(const i of path)for(const s of lists[i])f(s);}};
 };
}
function exact(A,B,gates,orders,theta,cap) {
 const X=A.length,Y=B.length,r=orders.length;
 const family=orders.map((o,f)=>gates.flatMap((g,index)=>g.f===f?[index]:[]));
 const vs=gates.map(g=>orders[g.f].map(y=>g.v[y]));
 const stabs=vs.map(stab);
 const ranks=orders.map(o=>{const inv=Array(Y);o.forEach((y,i)=>inv[y]=i);return inv;});
 const pts=range(Y).map(y=>ranks.map(a=>BigInt(a[y])).concat(-B[y]));
 const requests=[], row=Array(X).fill(0n);
 let hits=0,kept=0,fallback=0,boxes=0,stabsAsked=0;
 const actual=(x,y)=>A[x]+B[y]+gates.reduce((s,g)=>s+(g.v[y]<=g.t[x]?g.w:0n),0n)>=theta;
 for(let x=0;x<X;x++){
  let P=1,failed=false;
  const groups=family.map(gs=>{
   if(failed)return [];
   const deltas=new Map(); let s=0n;
   for(const i of gs){
    const t=gates[i].t[x],w=gates[i].w,vs0=vs[i], ans=stabs[i](t);
    if(vs0[0]<=t)s+=w;
    stabsAsked++;
    // The replay verifies the oracle against literal adjacent comparisons.
    const slow=range(Y-1).flatMap(j=>(vs0[j]<=t)!==(vs0[j+1]<=t)?[j+1]:[]);
    assert(ans.size===slow.length,'wrong stabbing count');
    const got=[];
    if(ans.size>cap){failed=true;return [];}
    ans.each(at=>{
      got.push(at);
      const delta=vs0[at]<=t?w:-w;
      deltas.set(at,(deltas.get(at)??0n)+delta);
      hits++;
    });
    assert(got.sort((a,b)=>a-b).join(",")===slow.join(","),'wrong stabbing report');
   }
   const out=[];let lo=0;
   for(const [at,delta] of [...deltas.entries()].sort(([a],[b])=>a-b)){
     out.push([lo,at-1,s]);lo=at;s+=delta;
   }
   out.push([lo,Y-1,s]); P*=out.length;
   if(P>cap)failed=true;
   return out;
  });
  if(failed){
    fallback++;
    row[x]=BigInt(range(Y).filter(y=>actual(x,y)).length);
    continue;
  }
  kept++;
  function product(f,R,offset){
    if(f<r){for(const [l,h,s] of groups[f])product(f+1,R.concat([[l,h]]),offset+s);return;}
    boxes++;
    for(let mask=0;mask<1<<r;mask++){
      const q=R.map(([lo,hi],t)=>BigInt((mask>>t&1)?lo-1:hi));
      if(q.some(x=>x<0n))continue;
      let sign=1n;for(let n=mask;n;n&=n-1)sign=-sign;
      requests.push({q:q.concat(A[x]+offset-theta),x,sign});
    }
  }
  product(0,[],0n);
 }
 const counts=dominance(pts,requests.map(x=>x.q),range(r+1));
 requests.forEach((o,i)=>row[o.x]+=o.sign*counts[i]);
 for(let x=0;x<X;x++){
   const want=BigInt(range(Y).filter(y=>actual(x,y)).length);
   assert(row[x]===want,'row box count incorrect');
 }
 return {rows:X,right:Y,boxes,queries:requests.length,stabsAsked,hits,kept,fallback};
}
let seed=0xa19afc71;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>11)%n;}
function shuffle(xs){for(let i=xs.length-1;i>0;i--){const j=rand(i+1);[xs[i],xs[j]]=[xs[j],xs[i]];}return xs;}
function dot(weights,mask){return weights.reduce((s,w,i)=>s+(((mask>>i)&1)?w:0n),0n);}
const sums={}; let cases=0;
for(let test=0;test<480;test++){
 const a=1+rand(4),b=1+rand(4),X=1<<a,Y=1<<b,r=1+rand(4),cap=1+rand(70);
 const make=cnt=>range(cnt).map(()=>BigInt(rand(15)-7));
 const mode=test%4;
 const large=mode===3?1n<<133n:1n;
 const ord=range(r).map(()=>shuffle(range(Y)));
 const gates=range(1+rand(14)).map((_,i)=>{
  const f=rand(r),w=BigInt(rand(17)-8),z=make(b),u=make(a);
  const q=ord[f].reduce((p,y,j)=>{p[y]=j;return p;},[]);
  return {f,w,v:range(Y).map(y=>(mode===0?BigInt(q[y]):dot(z,y))*large),
   t:range(X).map(x=>(dot(u,x)+BigInt(i-7))*large)};
 });
 const A=range(X).map(()=>BigInt(rand(31)-15)),B=range(Y).map(()=>BigInt(rand(31)-15));
 const got=exact(A,B,gates,ord,BigInt(rand(19)-9),cap);
 for(const [k,v] of Object.entries(got))sums[k]=(sums[k]??0)+v;
 cases++;
}
console.log(JSON.stringify({cases,sums}));

function bidirectional(A,B,gates,Rorders,Lorders,theta,cap,answer) {
 const X=A.length,Y=B.length;
 const rr=Rorders.map(r=>{const o=[];r.forEach((y,i)=>o[y]=i);return o;});
 const lr=Lorders.map(r=>{const o=[];r.forEach((x,i)=>o[x]=i);return o;});
 function side(V,orders,locals){
   const vals=V.map(g=>orders[g.f].map(i=>g.v[i]));
   const stabs=vals.map(stab);
   const gs=orders.map((_,f)=>V.flatMap((g,i)=>g.f===f?[i]:[]));
   const out=[],bad=new Set();
   for(let i=0;i<locals.length;i++){
     let p=1,fail=false;
     const intervals=gs.map((group,f)=>{
       if(fail)return [];
       const deltas=new Map();let s=0n;
       for(const j of group){
         const g=V[j],t=g.t[i],v=vals[j],a=stabs[j](t);
         if(a.size>cap){fail=true;return [];}
         if(v[0]<=t)s+=g.w;
         a.each(k=>deltas.set(k,(deltas.get(k)??0n)+(v[k]<=t?g.w:-g.w)));
       }
       const bins=[];let lo=0;
       for(const [k,delta] of [...deltas.entries()].sort((a,b)=>a[0]-b[0])){
         bins.push([lo,k-1,s]);lo=k;s+=delta;
       }
       bins.push([lo,orders[f].length-1,s]);p*=bins.length;
       if(p>cap)fail=true;
       return bins;
     });
     if(fail){bad.add(i);continue;}
     function boxes(j,ends,s){
       if(j===intervals.length){out.push({who:i,ends,s});return;}
       for(const [l,h,o] of intervals[j])boxes(j+1,ends.concat([[l,h]]),s+o);
     }
     boxes(0,[],locals[i]);
   }
   return {out,bad};
 }
 const r=side(gates.filter(g=>g.side===0),Rorders,A);
 const l=side(gates.filter(g=>g.side===1).map(g=>({...g,v:g.t.map(x=>-x),t:g.v.map(y=>-y)})),Lorders,B);
 const pts=l.out.map(({who:y,ends,s})=>
   rr.flatMap(r=>[BigInt(r[y]),-BigInt(r[y])]).concat(
     ends.flatMap(([lo,hi])=>[BigInt(lo),-BigInt(hi)]),-s));
 const qs=r.out.map(({who:x,ends,s})=>
   ends.flatMap(([lo,hi])=>[BigInt(hi),-BigInt(lo)]).concat(
     lr.flatMap(r=>[BigInt(r[x]),-BigInt(r[x])]),s-theta));
 const count=dominance(pts,qs,range(2*(rr.length+lr.length)+1));
 const countSigned=Array(r.out.length).fill(0n), d=rr.length+lr.length;
 for(let mask=0;mask<(1<<d);mask++){
   let sign=1n;for(let bits=mask;bits;bits&=bits-1)sign=-sign;
   const pSigned=l.out.map(({who:y,ends,s})=>
      rr.map(z=>BigInt(z[y])).concat(
        ends.map(([lo,hi],i)=>BigInt((mask>>(rr.length+i)&1)?hi+1:lo)),-s));
   const qSigned=r.out.map(({who:x,ends,s})=>
      ends.map(([lo,hi],i)=>BigInt((mask>>i&1)?lo-1:hi)).concat(
        lr.map(z=>BigInt(z[x])),s-theta));
   dominance(pSigned,qSigned,range(d+1)).forEach((v,i)=>countSigned[i]+=sign*v);
 }
 assert(countSigned.every((v,i)=>v===count[i]),'signed dimension reduction disagrees');
 const sums=Array(X).fill(0n);
 r.out.forEach(({who},i)=>sums[who]+=count[i]);
 let brute=0;
 for(let x=0;x<X;x++)for(let y=0;y<Y;y++) if(r.bad.has(x)||l.bad.has(y)){
   if(answer(x,y))sums[x]++;brute++;
 }
 for(let x=0;x<X;x++)assert(sums[x]===BigInt(range(Y).filter(y=>answer(x,y)).length),'two-sided exact row');
 return {records:r.out.length+l.out.length,leftBad:r.bad.size,rightBad:l.bad.size,brute,checked:X*Y};
}
const both={};
for(let t=0;t<240;t++){
 const a=1+rand(4),b=1+rand(4),X=1<<a,Y=1<<b;
 const Rorders=range(1+rand(2)).map(()=>shuffle(range(Y)));
 const Lorders=range(1+rand(2)).map(()=>shuffle(range(X)));
 const A=range(X).map(()=>BigInt(rand(35)-17)),B=range(Y).map(()=>BigInt(rand(35)-17));
 const theta=BigInt(rand(31)-15),big=t%7===0?1n<<135n:1n;
 const gates=range(2+rand(11)).map(()=>{
   const side=rand(2),f=rand(side?Lorders.length:Rorders.length),w=BigInt(rand(17)-8);
   const l=range(a).map(()=>BigInt(rand(15)-7)*big),r=range(b).map(()=>BigInt(rand(15)-7)*big);
   const q=BigInt(rand(9)-4)*big;
   return {side,f,w,v:range(Y).map(y=>dot(r,y)),t:range(X).map(x=>dot(l,x)+q)};
 });
 const pred=(x,y)=>A[x]+B[y]+gates.reduce((s,g)=>s+(g.v[y]<=g.t[x]?g.w:0n),0n)>=theta;
 const got=bidirectional(A,B,gates,Rorders,Lorders,theta,1+rand(40),pred);
 for(const [k,v] of Object.entries(got))both[k]=(both[k]??0)+v;
}
console.log(JSON.stringify({bidirectionalCases:240,both}));

function minFamilyCover(a,b,edges) {
 const R=Array(b).fill(-1), L=Array(a).fill(-1);
 const adj=range(a).map(i=>edges.flatMap(([x,y])=>x===i?[y]:[]));
 function augment(x,seen) {
   for(const y of adj[x])if(!seen.has(y)){
     seen.add(y);
     if(R[y]<0||augment(R[y],seen)){
       L[x]=y;R[y]=x;return true;
     }
   }
   return false;
 }
 for(let x=0;x<a;x++)augment(x,new Set());
 const sx=new Set(range(a).filter(x=>L[x]<0)),sy=new Set(),queue=[...sx];
 for(const x of queue)for(const y of adj[x])if(L[x]!==y&&!sy.has(y)){
   sy.add(y);
   if(R[y]>=0&&!sx.has(R[y])){sx.add(R[y]);queue.push(R[y]);}
 }
 const X=range(a).filter(x=>!sx.has(x)),Y=[...sy];
 assert(X.length+Y.length===R.filter(x=>x>=0).length,'cover and matching differ');
 assert(edges.every(([x,y])=>X.includes(x)||Y.includes(y)),'missed class pair');
 return {X,Y};
}
let coverChecks=0;
for(const [a,b] of [[3,3],[4,3]]){
 const all=range(a).flatMap(i=>range(b).map(j=>[i,j]));
 for(let j=0;j<1<<all.length;j++){
   const e=all.filter((_,i)=>j>>i&1);
   const {X,Y}=minFamilyCover(a,b,e);
   let best=a+b;
   for(let m=0;m<1<<(a+b);m++)if(e.every(([x,y])=>((m>>x)|(m>>(a+y)))&1)){
     let count=0;for(let t=m;t;t&=t-1)count++;
     best=Math.min(best,count);
   }
   assert(best===X.length+Y.length,'order class cover not optimal');
   coverChecks++;
 }
}
console.log(JSON.stringify({coverChecks}));
