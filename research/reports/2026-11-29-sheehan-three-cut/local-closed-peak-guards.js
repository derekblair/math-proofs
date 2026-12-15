"use strict";
const assert=(ok,msg)=>{if(!ok)throw Error(msg);};
const rng=n=>Array.from({length:n},(_,i)=>i), key=(a,b)=>Math.min(a,b)+","+Math.max(a,b);
const T=[[0,3,6],[1,4,7],[2,5,8],[9,11,13],[10,12,14],[15,17,19],[16,18,20],[21,23,25],[22,24,26]];
const guard=[3,7,5,9,10,15,16,21,22], active=[0,1,2], n=3*T.length, U=rng(n);
const S=new Set(active.map(i=>guard[i])), G=new Map(T.flatMap((v,i)=>v.map(x=>[x,i])));
const N=(v,d)=>(v+n+d)%n;
const near=new Set([...S].flatMap(v=>[N(v,-1),N(v,1)]));
assert([...S].every(v=>!near.has(v))&&[...near].every(v=>active.includes(G.get(v))),"closure or independence");
assert(guard.includes(9)&&guard.includes(10),"global original required guards conflict");
const ring=v=>v.map((u,i)=>[u,v[(i+1)%v.length]]);
const banned=T.map((t,i)=>t.filter(x=>x!==guard[i]));
const gone=new Set(banned.map(e=>key(...e)));
const repair=[[1,3],[2,5],[4,7],[6,8],[0]].flatMap(B=>B.length===1?[banned[B[0]]]:[0,1].map(k=>[banned[B[0]][k],banned[B[1]][k]]));
const initial=U.flatMap(i=>[i,n+i]);
const graph=ring(initial).concat(ring(U.map(i=>n+i)),T.flatMap(ring).filter(e=>!gone.has(key(...e))),repair);
const H=new Set(ring(initial).map(e=>key(...e))), edges=new Set(graph.map(e=>key(...e)));
assert(!edges.has(key(...banned[3]))&&!edges.has(key(...banned[4])),"incompatible corners are both truly missing");
function A(E,m){const adj=rng(m).map(()=>[]);for(let [u,v] of E){adj[u].push(v);adj[v].push(u);}return adj;}
const adj=A(graph,2*n); assert(adj.every(v=>v.length===4)&&edges.size===graph.length,"not simple quartic");
const B=A(graph.filter(e=>!H.has(key(...e))),2*n);
function comp(all,adj,skip=[]) {
 let left=new Set(all.filter(x=>!skip.includes(x))), ans=[];
 for(let a of left){const seen=new Set([a]);for(let x of seen)for(let y of adj[x])if(left.has(y))seen.add(y);
  for(let y of seen)left.delete(y);ans.push([...seen]);}
 return ans;
}
const comps=comp(rng(2*n),B);
const red=ring(U), redSet=new Set(red.map(e=>key(...e)));
const artificial=active.flatMap(i=>T[i].filter(v=>near.has(v)).map(v=>[guard[i],v,i]));
const art=new Map(artificial.map(([u,v,g])=>[key(u,v),g]));
const X=A(red.concat(artificial.map(x=>x.slice(0,2))),n);
const fixed=red.filter(([u,v])=>!S.has(u)&&!S.has(v)).map(e=>key(...e));
const fset=new Set(fixed); let dfsCheck=0;
function solve(gc,which){const pf=key(gc,N(gc,which));
  function visit(seq){
   ++dfsCheck;
   if(seq.length===n){
    if(!X[seq.at(-1)].includes(0))return;
    const C=ring(seq), Cset=new Set(C.map(e=>key(...e)));
    if(!Cset.has(pf)||!fixed.every(e=>Cset.has(e))||!C.some(e=>art.has(key(...e))))return;
    return seq;
   }
   const v=seq.at(-1), p=seq.at(-2), must=X[v].filter(w=>w!==p&&fset.has(key(v,w)));
   for(let w of X[v])if(!seq.includes(w)&&(v===0||!must.length||must.includes(w))){let c=visit([...seq,w]);if(c)return c;}
  }
  const Q=visit([0]);assert(Q,"unable to locate alternate");
  const qE=ring(Q), two=new Set([...S].filter(v=>qE.filter(e=>e.includes(v)&&art.has(key(...e))).length===2));
  const J=Q.flatMap((v,i)=>{
    let w=Q[(i+1)%n], j=art.get(key(v,w)), u=two.has(v)?n+G.get(v):v;
    return j===undefined||two.has(v)||two.has(w)?[u]:[u,n+j];
  });
  const jE=ring(J), on=new Set(J), jset=new Set(jE.map(e=>key(...e)));
  const parent=U.map(v=>[v,n+G.get(v),v]).concat(red.map(([v,w],i)=>[v,w,n+i]));
  const parentID=new Map(parent.map(([u,v,i])=>[key(u,v),i]));
  assert(on.size===J.length&&jE.every(e=>parentID.has(key(...e)))&&parent.every(([u,v])=>on.has(u)||on.has(v)),"invalid parent alternate");
  const take=new Map(J.map(x=>[x,[]]));
  const rv=which===1?gc:N(gc,-1), e=n+rv, f=n+(which===1?N(gc,-1):gc);
  let assign=new Map();
  for(let v of two)assign.set(v,n+G.get(v));
  for(let v of U)if(!S.has(v)&&!near.has(v))assign.set(v,v);
  if(!jset.has(key(gc,N(gc,which===1?-1:1))))assign.set(f,N(gc,which===1?-1:1));
  for(let [u,v,i] of parent)if(!jset.has(key(u,v))) {
    const g=assign.get(i)??(on.has(u)?u:v); assert(on.has(g)&&(g===u||g===v),"bad passive assignment");take.get(g).push(i);
  }
  const L=jE.flatMap(([u,v])=>[...take.get(u),parentID.get(key(u,v))]), lE=ring(L);
  const lset=new Set(lE.map(x=>key(...x)));
  assert(lset.has(key(gc,e))&&U.every(x=>S.has(x)||near.has(x)||[n+x,n+N(x,-1)].every(y=>lset.has(key(x,y)))),"lost marked line edges");
  assert(L.length===2*n&&new Set(L).size===2*n&&lE.every(e=>edges.has(key(...e))&&!gone.has(key(...e))),"invalid line alternate");
  return {gc,which,J,L};
}
let vertexChecks=0;
const labels=rng(2*n);
for(let i=0;i<2*n;i++)for(let j=i+1;j<2*n;j++)for(let k=j+1;k<2*n;k++){
 assert(comp(labels,adj,[i,j,k]).length===1,"found vertex 3-cut");
 ++vertexChecks;
}
const boundary=U=>graph.reduce((c,[i,j])=>c+(U.has(i)!==U.has(j)),0);
let cutTests=0;
for(let a=0;a<2*n;a++)for(let len=2;len<=2*n-2;len++) {
 const side=new Set(labels.slice(0,len).map(i=>initial[(i+a)%(2*n)]));
 assert(boundary(side)>4,"found nontrivial red-two edge cut");++cutTests;
}
for(let z=1;z<(1<<comps.length)-1;z++) {
 const side=new Set(comps.flatMap((l,i)=>z>>i&1?l:[]));
 if(side.size>=2&&side.size<=2*n-2){assert(boundary(side)>4,"found nontrivial zero-blue edge cut");++cutTests;}
}
const claws=labels.reduce((s,i)=>s+adj[i].flatMap((u,pos)=>adj[i].slice(pos+1).flatMap((v,j)=>adj[i].slice(pos+j+2).filter(w=>![[u,v],[v,w],[u,w]].some(e=>edges.has(key(...e)))))).length,0);
const answers=[...S].flatMap(v=>[-1,1].map(w=>solve(v,w)));
console.log({order:2*n,blue:comps.map(x=>x.length),alternates:answers.length,dfsCheck,vertexChecks,cutTests,claws,oneAlternate:answers[0]});
