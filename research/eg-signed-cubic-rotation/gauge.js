"use strict";
const assert = require("node:assert/strict");
const n=8, p=3, directions=[1,2,4];
const key=(u,v)=>Math.min(u,v)*n+Math.max(u,v);
const edges=[], edgeIndex=new Map();
for(let u=0;u<n;u++) for(const x of directions) if(u<(u^x)){
  edgeIndex.set(key(u,u^x),edges.length); edges.push([u,u^x]);
}
const flags=Array.from({length:2*n*p},(_,i)=>i);
const flag=(u,k,b)=>2*(p*u+k)+b;
const decode=f=>[Math.floor(f/(2*p)),Math.floor(f/2)%p,f%2];
const bit=(x,k)=>(x>>k)&1;
function cross(f,t){
  const [u,k,b]=decode(f),v=u^directions[k];
  return flag(v,k,1^b^bit(t,edgeIndex.get(key(u,v))));
}
function corner(f,r){
  const [u,k,b]=decode(f);
  return flag(u,(k+((b^bit(r,u))?2:1))%3,1^b);
}
const P=(f,r,t)=>corner(cross(f,t),r);
function C(f,g){
  const [u,k,b]=decode(f); return flag(u,k,b^bit(g,u));
}
function twist(t,g){
  for(let i=0;i<edges.length;i++){
    const [u,v]=edges[i]; t^=(bit(g,u)^bit(g,v))<<i;
  }
  return t;
}
function faces(r,t){
  const s=new Set();let c=0;
  for(const f of flags) if(!s.has(f)){
    c++;let x=f;
    do{assert.ok(!s.has(x));s.add(x);x=P(x,r,t);}while(x!==f);
  }
  assert.equal(c%2,0); return c/2;
}
function parent(v){return v&(v-1);}
function normalize(t){
  let g=0;
  for(let v=1;v<n;v++){
    const u=parent(v),e=edgeIndex.get(key(u,v));
    g|=(bit(g,u)^bit(t,e))<<v;
  }
  return [g,twist(t,g)];
}
let identities=0, source=new Map();
for(let t=0;t<2**edges.length;t++){
  // All switching generators; their composition covers every vertex subset.
  for(let u=0;u<n;u++){
    const g=1<<u,tg=twist(t,g);
    for(const f of flags){
      assert.equal(C(cross(f,t),g),cross(C(f,g),tg));
      assert.equal(C(corner(f,0),g),corner(C(f,g),g));
      assert.equal(C(P(f,0,t),g),P(C(f,g),g,tg)); identities+=3;
    }
  }
  const [g,nt]=normalize(t);
  for(let v=1;v<n;v++)assert.equal(bit(nt,edgeIndex.get(key(parent(v),v))),0);
  assert.equal(faces(0,t),faces(g,nt));
  source.set(nt,1+(source.get(nt)||0));
}
assert.equal(source.size,32);
assert.deepEqual([...new Set(source.values())],[128]);
console.log(JSON.stringify({twists:4096,switchings:32768,identities,normalTreeTwists:source.size,preimagesPerTreeTwist:128}));
