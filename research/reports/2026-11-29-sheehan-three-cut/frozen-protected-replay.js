"use strict";
const assert = require("node:assert/strict");
const num=(a,b)=>a<b?a*65536+b:b*65536+a;
const range=n=>Array.from({length:n},(_,i)=>i);
function cyclesAt(adj,g) {
  const out=[];
  for(let a=0;a<adj.length;a++){
    const used=new Set([a]), path=[a];
    function rec(x) {
      if(path.length===g){
        if(adj[x].has(a)&&path[1]<x)out.push(path.slice());
        return;
      }
      for(const y of adj[x]) if(y>a&&!used.has(y)){
        used.add(y);path.push(y);rec(y);path.pop();used.delete(y);
      }
    }
    rec(a);
  }
  return out;
}
function build(target,h) {
  const m=2*h, n=2*m, k=2*Math.ceil(target/4), ell=k/2;
  assert.equal(h%2,1);
  assert.ok(m>=k*target);
  const selected=range(k).map(i=>i*target);
  const red=range(n).map(i=>[i,(i+1)%n]);
  const frozenA=range(ell).map(i=>[2*selected[i],2*selected[i+ell]]);
  const frozenB=range(ell).map(i=>[2*selected[i+ell]+1,2*selected[(i+1)%ell]+1]);
  const frozen=[...frozenA,...frozenB];
  const frozenSet=new Set(frozen.map(([x,y])=>num(x,y)));
  const allA=range(m).map(i=>2*i), allB=range(m).map(i=>2*i+1);
  const activeA=new Set(frozenA.flat());
  const unselectedA=allA.filter(x=>!activeA.has(x));
  const partition=[frozenA.flat().concat(unselectedA.slice(0,h-k)),unselectedA.slice(h-k),allB];
  let seed=0x620c071f;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>9)%n;};
  const mix=(xs,pairs)=>{
    const paired=new Set(pairs.flat());
    const blocks=pairs.concat(xs.filter(x=>!paired.has(x)).map(x=>[x]));
    for(let i=blocks.length-1;i>0;i--){const j=rnd(i+1);[blocks[i],blocks[j]]=[blocks[j],blocks[i]];}
    return blocks.flat();
  };
  const blue=[mix(partition[0],frozenA),mix(partition[1],[]),mix(partition[2],frozenB)];
  const adj=range(n).map(()=>new Set()), redSet=new Set(), col=new Map();
  function add(x,y){assert.ok(!adj[x].has(y));adj[x].add(y);adj[y].add(x);}
  function del(x,y){assert.ok(adj[x].delete(y));assert.ok(adj[y].delete(x));}
  for(const [x,y] of red){add(x,y);redSet.add(num(x,y));}
  for(let c=0;c<3;c++)for(let i=0;i<blue[c].length;i++){
    const x=blue[c][i],y=blue[c][(i+1)%blue[c].length];
    add(x,y);col.set(num(x,y),c);
  }
  const fixed=range(n).map(()=>new Set());
  for(const [x,y] of [...red,...frozen]){fixed[x].add(y);fixed[y].add(x);}
  for(let g=3;g<target;g++)assert.equal(cyclesAt(fixed,g).length,0);
  const marked=num(0,n-1);
  const dropped=new Set(selected.map(i=>num(2*i,2*i+1)));
  function alt() {
    const aa=range(n).map(()=>[]);
    for(const [x,y] of red.filter(([x,y])=>!dropped.has(num(x,y))).concat(frozen)){
      aa[x].push(y);aa[y].push(x);
    }
    assert.ok(aa.every(es=>es.length===2));
    assert.ok(aa[0].includes(n-1));
    const visited=new Set([0]), q=[0];
    for(const v of q)for(const w of aa[v])if(!visited.has(w)){visited.add(w);q.push(w);}
    assert.equal(visited.size,n);
  }
  alt();
  let rewires=0, initial=0;
  for(let g=3;g<target;g++){
    const todo=cyclesAt(adj,g);initial+=todo.length;
    for(const C of todo) {
      if(!C.every((x,i)=>adj[x].has(C[(i+1)%g])))continue;
      const bad=C.map((x,i)=>[x,C[(i+1)%g]]).find(([x,y])=>!redSet.has(num(x,y))&&!frozenSet.has(num(x,y)));
      assert.ok(bad);
      const [x,y]=bad;
      const near=new Set([x,y]);let layer=[x,y];
      for(let depth=0;depth<g;depth++){
        const next=[];
        for(const z of layer)for(const t of adj[z])if(!near.has(t)){near.add(t);next.push(t);}
        layer=next;
      }
      const c=col.get(num(x,y)), B=blue[c];
      let j=B.indexOf(x);
      if(B[(j+1)%B.length]!==y)j=B.indexOf(y);
      const ring=B.slice(j).concat(B.slice(0,j)), a=ring[0],b=ring[1];
      const u=ring.findIndex((u,i)=>i>=2 && i+1<ring.length &&
        !near.has(u) && !near.has(ring[i+1]) && !frozenSet.has(num(u,ring[i+1])));
      if(u<0) throw Error('no distant free edge in this finite test: '+JSON.stringify([target,h,g,c,near.size]));
      const v=ring[u+1],w=ring[u];
      del(a,b);del(w,v);add(a,w);add(b,v);
      col.delete(num(a,b));col.delete(num(w,v));col.set(num(a,w),c);col.set(num(b,v),c);
      blue[c]=[a,...ring.slice(1,u+1).reverse(),...ring.slice(u+1)];
      rewires++;
    }
    assert.equal(cyclesAt(adj,g).length,0);
  }
  for(let g=3;g<target;g++)assert.equal(cyclesAt(adj,g).length,0);
  assert.ok(adj.every(es=>es.size===4));
  assert.ok(blue.every(B=>B.every((x,i)=>adj[x].has(B[(i+1)%B.length]))));
  assert.ok(frozen.every(([x,y])=>adj[x].has(y)));
  alt();
  return {target,n,k,rewires,initial,componentSizes:blue.map(B=>B.length)};
}
const out=[[3,23],[4,37],[5,301],[6,701],[7,1601],[8,4001]].map(([g,n])=>build(g,n));
console.log(JSON.stringify(out));

function twentyFixture(){
  const n=20, red=range(n).map(i=>[i,(i+1)%n]);
  const C=[[0,2,4],[6,8,10,12,14,16,18],[1,9,5,19,3,15,7,13,17,11]];
  const blue=C.flatMap(A=>A.map((i,j)=>[i,A[(j+1)%A.length]]));
  const rset=new Set(red.map(([a,b])=>num(a,b)));
  assert.equal(rset.size+blue.length,new Set(red.concat(blue).map(([a,b])=>num(a,b))).size);
  const cutCounts={2:0,4:0,6:0};
  const spans=(edges,vs)=>{
    const A=new Map(vs.map(x=>[x,[]]));
    for(const [u,v] of edges){A.get(u).push(v);A.get(v).push(u);}
    if(![...A.values()].every(ns=>ns.length===2))return false;
    const visited=new Set([vs[0]]),q=[vs[0]];
    for(const x of q)for(const y of A.get(x))if(!visited.has(y)){visited.add(y);q.push(y);}
    return visited.size===vs.length;
  };
  function matching(U,minus,evalMatch){
    if(!U.size){evalMatch(minus);return;}
    const i=U.values().next().value;
    for(const j of [(i+n-1)%n,(i+1)%n]){
      if(!U.has(j)||num(i,j)===num(0,n-1))continue;
      const V=new Set(U);V.delete(i);V.delete(j);
      matching(V,minus.concat([[i,j]]),evalMatch);
    }
  }
  function search(i,left,plus,U){
    if(left===0){
      matching(U,[],minus=>{
        if(!spans(plus.concat(minus),[...U]))return;
        const dropped=new Set(minus.map(([x,y])=>num(x,y)));
        if(spans(red.filter(([x,y])=>!dropped.has(num(x,y))).concat(plus),range(n)))
          cutCounts[plus.length]++;
      });
      return;
    }
    for(let j=i;j+left<=blue.length;j++){
      const [a,b]=blue[j];
      if(U.has(a)||U.has(b))continue;
      const V=new Set(U);V.add(a);V.add(b);
      search(j+1,left-1,plus.concat([[a,b]]),V);
    }
  }
  for(const k of [2,4,6])search(0,k,[],new Set());
  assert.equal(cutCounts[2],0);
  assert.equal(cutCounts[4],0);
  assert.ok(cutCounts[6]>0);
  return cutCounts;
}
console.log(JSON.stringify({mixedTwenty:twentyFixture()}));
