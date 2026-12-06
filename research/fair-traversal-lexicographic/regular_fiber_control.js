"use strict";
function range(n){return [...Array(n).keys()];}
function complete(n,offset){return range(n).flatMap(i=>range(i).map(j=>[offset+j,offset+i]));}
function cycle(n,offset){return range(n).map(i=>[offset+i,offset+(i+1)%n]);}
function matchings(edges,l){
  if(!l)return [[]];
  const result=[];
  function extend(start,used,pairs){
    if(pairs.length===l){result.push(pairs);return;}
    for(let i=start;i<edges.length;i++){
      const [u,v]=edges[i];
      if(used.has(u)||used.has(v))continue;
      extend(i+1,new Set([...used,u,v]),[...pairs,i]);
    }
  }
  extend(0,new Set(),[]);
  return result;
}
function euler(n,edges){
  const graph=range(n).map(()=>[]);
  edges.forEach(([u,v],i)=>{graph[u].push([v,i]);graph[v].push([u,i]);});
  const seen=new Set(),stack=[0],trail=[];
  while(stack.length){
    const top=stack.at(-1),bucket=graph[top];
    while(bucket.length&&seen.has(bucket.at(-1)[1]))bucket.pop();
    if(!bucket.length){trail.push(stack.pop());continue;}
    const [v,i]=bucket.pop();seen.add(i);stack.push(v);
  }
  if(trail.length!==edges.length+1||trail[0]!==trail.at(-1))throw Error("Euler");
  return trail.slice(0,-1);
}
let schedules=0, literalCycles=0;
for(const [m,edgeList] of [[7,[...cycle(3,0),...cycle(4,3)]],[10,[...complete(5,0),...complete(5,5)]],[4,complete(4,0)],[2,complete(2,0)]]){
  const delta=edgeList.length*2/m;
  const memberships=new Set(edgeList.map(([u,v])=>[Math.min(u,v),Math.max(u,v)].join(",")));
  for(const d of [1,2,3]){
    const r=Math.ceil(d/2), n=d+1;
    const den=m*d+delta, num=m*delta;
    if(num>(m-r)*den)continue;
    const base=complete(n,0);
    const levels=[...new Set([Math.floor(num/den),Math.ceil(num/den)])];
    let combined=0;
    for(const l of levels){
      const k=m-l, support=matchings(edgeList,l), usage=range(edgeList.length).map(()=>0);
      for(const matching of support)for(const i of matching)usage[i]++;
      if(!support.length||usage.some(x=>x*edgeList.length!==l*support.length))throw Error("local fairness");
      for(const v of range(m)){
        const sum=usage.reduce((acc,c,i)=>acc+(edgeList[i].includes(v)?c:0),0);
        if(sum*m!==2*l*support.length)throw Error("endpoint marginal");
      }
      const weight=levels.length===1?den:(l===levels[0]?levels[1]*den-num:num-levels[0]*den);
      combined+=weight*k;
      const list=[...base];
      if(d===1)list.push([0,1]);
      if(d===3)list.push([0,1],[2,3]);
      for(let i=r;i<k;i++)list.push(...cycle(n,0));
      const tour=euler(n,list);
      schedules++;
      for(let trial=0;trial<20;trial++){
        const paths=range(n).map((_,v)=>{
          const used=new Set();
          const pieces=support[(trial+v*3)%support.length].map(i=>{
            const [a,b]=edgeList[i];used.add(a);used.add(b);
            return (i+trial)%2?[b,a]:[a,b];
          });
          for(const v of range(m))if(!used.has(v))pieces.push([v]);
          return pieces;
        });
        const expanded=tour.flatMap(v=>paths[v].pop().map(u=>[v,u]));
        if(expanded.length!==n*m||new Set(expanded.map(x=>x.join(","))).size!==n*m)throw Error("vertex use");
        for(let i=0;i<expanded.length;i++){
          const [[v,x],[w,y]]=[expanded[i],expanded[(i+1)%expanded.length]];
          if(v===w&&!memberships.has([Math.min(x,y),Math.max(x,y)].join(",")))throw Error("bad edge");
        }
        literalCycles++;
      }
    }
    if(combined!==m*m*d)throw Error("external balance");
  }
}
console.log(JSON.stringify({schedules,literalCycles}));

let oddChecks=0;
for(const [m,excluded] of [[9,[...cycle(3,0),...cycle(6,3)]],[8,[[0,1],[2,3],[4,5],[6,7]]],[5,cycle(5,0)]]){
 const missing=new Set(excluded.map(([a,b])=>[Math.min(a,b),Math.max(a,b)].join(",")));
 const edges=complete(m,0).filter(z=>!missing.has(z.join(",")));
 const delta=edges.length*2/m;
 for(let mask=1;mask<1<<m;mask++){
  const s=range(m).filter(i=>mask&(1<<i)).length;
  if(!(s%2)||s<3)continue;
  const count=edges.filter(([a,b])=>(mask&(1<<a))&&(mask&(1<<b))).length;
  if(4*Math.floor(m/2)*count>(s-1)*m*delta)throw Error("odd-set inequality");
  oddChecks++;
 }
}
console.log(JSON.stringify({oddChecks}));

function bridgeBase(){
 const fix=o=>complete(4,o).filter(([u,v])=>u!==o||v!==o+1);
 return [...fix(0),[0,4],[1,4],...fix(5),[5,9],[6,9],[4,9]];
}
const cubic=bridgeBase(),edgeKey=(u,v)=>[Math.min(u,v),Math.max(u,v)].join(",");
const baseEdges=new Set(cubic.map(([u,v])=>edgeKey(u,v)));
if(cubic.length!==15||range(10).some(u=>cubic.filter(e=>e.includes(u)).length!==3))throw Error("not cubic");
if(cubic.filter(([u,v])=>(u<5)!==(v<5)).length!==1)throw Error("not a bridge");
for(const [m,d,fair] of [[2,0,false],[3,0,true],[3,2,false],[4,3,true]])
 if((m*m>=3*m+d)!==fair)throw Error("wrong bridge prediction");
let bridgeCycles=0;
for(const [m,delta,levels] of [[3,0,[0]],[4,3,[0,1]]]){
 const hedges=delta?complete(m,0):[],hset=new Set(hedges.map(([u,v])=>edgeKey(u,v)));
 const den=3*m+delta,num=m*delta;
 let weighted=0;
 for(const l of levels){
  const k=m-l,schedules=[...cubic,...cubic];
  // For degree 8 get a permutation matching on the cubic bipartite double cover.
  if(k===4){
   const right=new Set(),perm=[];
   function take(v){
    if(v===10)return true;
    for(const w of range(10))if(baseEdges.has(edgeKey(v,w))&&!right.has(w)){
     right.add(w);perm.push([v,w]);if(take(v+1))return true;
     right.delete(w);perm.pop();
    }
    return false;
   }
   if(!take(0))throw Error("double cover lacks matching");
   schedules.push(...perm);
  }
  if(range(10).some(u=>schedules.filter(e=>e.includes(u)).length!==2*k))throw Error("non-regular schedule");
  const tour=euler(10,schedules),supports=matchings(hedges,l);
  for(let trial=0;trial<20;trial++){
   const pieces=range(10).map((_,v)=>{
     const A=supports[(v+trial)%supports.length].map(i=>hedges[i]);
     const used=new Set(A.flat());
     return [...A,...range(m).filter(x=>!used.has(x)).map(x=>[x])];
   });
   const cycle=tour.flatMap(v=>pieces[v].pop().map(u=>[v,u]));
   if(cycle.length!==10*m||new Set(cycle.map(e=>e.join(","))).size!==10*m)throw Error("bridge cycle vertex use");
   let crossings=0;
   for(let i=0;i<cycle.length;i++){
    const [[u,x],[v,y]]=[cycle[i],cycle[(i+1)%cycle.length]];
    if(u===v?!hset.has(edgeKey(x,y)):!baseEdges.has(edgeKey(u,v)))throw Error("bridge cycle edge");
    crossings+=Number((u<5)!==(v<5));
   }
   if(crossings<2||crossings%2)throw Error("bridge crossing parity");
   bridgeCycles++;
  }
  weighted+=(levels.length===1?den:l===0?den-num:num)*k;
 }
 if(weighted!==m*m*3)throw Error("bridge fixture balancing");
}
console.log(JSON.stringify({bridgeCycles,bridgeThresholdFixtures:4}));

let oddCycles=0,packingChecks=0;
for(const d of [3,5]){
 const n=1<<d,m=(d+1)/2,delta=m-1;
 const base=range(n).flatMap(u=>range(d).filter(t=>!(u&(1<<t))).map(t=>[u,u|(1<<t)]));
 const allowed=new Set(base.map(([u,v])=>edgeKey(u,v)));
 const num=m*delta,den=m*d+delta;
 if(n/2<d)throw Error("hypercube quotient too small");
 for(let direction=0;direction<d;direction++){
  const bit=1<<direction;
  const matching=base.filter(([u,v])=>(u^v)===bit);
  // Deleting this matching leaves two connected (d-1)-cubes.
  if(matching.length!==n/2||matching.some(([u,v])=>!((u^v)&bit)))throw Error("bad matching");
  for(const b of [0,1]){
   const verts=range(n).filter(u=>Number(!!(u&bit))===b),seen=new Set([verts[0]]),stack=[verts[0]];
   while(stack.length){
    const u=stack.pop();
    for(const axis of range(d))if(axis!==direction){
     const v=u^(1<<axis);
     if(!seen.has(v)){seen.add(v);stack.push(v);}
    }
   }
   if(seen.size!==n/2)throw Error("disconnected quotient side");
  }
  // One distinct original matched edge per one-edge quotient tree.
  for(let i=0;i<matching.length;i++){
   const force=i<d?1:0,denFree=den*(d-force),numFree=num*d;
   if(numFree>denFree || (d-force)*numFree*den!==num*d*denFree)throw Error("marginal");
   packingChecks++;
  }
  for(let trial=0;trial<16;trial++){
   const forced=trial%d,removedV=new Set(),removedE=new Set(),inSchedule=[...base];
   for(const [i,[u,v]] of matching.entries()){
    const probDen=den*(d-(i<d?1:0));
    const remove=i!==forced && ((trial*991+i*17+11)%probDen<num*d);
    if(remove){
     removedE.add(edgeKey(u,v));removedV.add(u);removedV.add(v);
    }else inSchedule.push([u,v]);
   }
   const schedule=inSchedule.filter(([u,v])=>!removedE.has(edgeKey(u,v)));
   if(range(n).some(v=>schedule.filter(e=>e.includes(v)).length!==2*(m-Number(removedV.has(v)))))throw Error("mixed visit count");
   const tour=euler(n,schedule);
   const paths=range(n).map((_,v)=>{
    const a=(v+trial)%m,b=(a+1)%m;
    return removedV.has(v)?[[a,b],...range(m).filter(i=>i!==a&&i!==b).map(i=>[i])]:range(m).map(i=>[i]);
   });
   const C=tour.flatMap(v=>paths[v].pop().map(i=>[v,i]));
   if(C.length!==n*m||new Set(C.map(x=>x.join(","))).size!==n*m)throw Error("mixed visit vertex use");
   for(let i=0;i<C.length;i++){
    const [[u,x],[v,y]]=[C[i],C[(i+1)%C.length]];
    if(u===v?x===y:!allowed.has(edgeKey(u,v)))throw Error("mixed visit edge");
   }
   oddCycles++;
  }
 }
 // Twice the expected incidences, over denominator d*den,
 // is 2*(m*den-num); divide by m² and obtain 2/den.
 if(m*den-num!==m*m*d)throw Error("external balance");
 if(num!==complete(m,0).length*2)throw Error("internal balance");
}
console.log(JSON.stringify({oddCycles,packingChecks}));
