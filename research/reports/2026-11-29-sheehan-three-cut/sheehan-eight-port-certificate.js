'use strict';
const assert = require('node:assert/strict');
const witness = [262,421,422,430,434,445,446,447,454,455,469,471,477,540,542,547,564,565,570,571,574,575,587,593,595,597,599,660,662,667,684,685,690,691,694,695,698,707,713,715,717,719,753,755,756,758,761,763,764,766,795,796,797,819,820,821];
const vertices = [0,1,2,3,4,5,6,7];
function matchings(v) {
  if (!v.length) return [[]];
  const [a,...r]=v;
  return r.flatMap((b,j)=> matchings(r.filter((_,k)=>k!==j)).map(m=>[[a,b],...m]));
}
const all=matchings(vertices);
assert.equal(all.length,105);
assert.equal(witness.length,56);
assert.equal(new Set(witness).size,56);
function parts(id) {
  const paths=all[Math.floor(id/8)], colors=vertices.map(()=>-1);
  const col=paths.map((_,k)=>k===0?0:(id%8>>(k-1))&1);
  for(const [j,[a,b]] of paths.entries()) colors[a]=colors[b]=col[j];
  return {paths,colors,col};
}
function groups(edges) {
  const a=new Map();
  for (const [x,y] of edges) {
    if(!a.has(x))a.set(x,new Set());
    if(!a.has(y))a.set(y,new Set());
    a.get(x).add(y); a.get(y).add(x);
  }
  const components=[];
  while(a.size) {
    const stack=[a.keys().next().value], got=new Set();
    while(stack.length){
      const u=stack.pop();
      if(got.has(u))continue;
      got.add(u); stack.push(...a.get(u)); a.delete(u);
    }
    components.push([...got].sort((x,y)=>x-y));
  }
  return components;
}
function completion(id,matching) {
  const {paths,colors,col}=parts(id);
  if(matching.some(([a,b])=>colors[a]!==colors[b]))return null;
  const closeColor=matching.map(([a])=>colors[a]);
  for(const c of [0,1]) {
    const edges=[...paths.filter((_,j)=>col[j]===c),...matching.filter((_,j)=>closeColor[j]===c)];
    if(groups(edges).length>1)return null;
  }
  return closeColor;
}
let equations=0;
for(const M of all) {
  const rows=witness.map(id=>completion(id,M)).filter(x=>x!==null);
  for (let i=0;i<4;i++) for(let j=i+1;j<4;j++) for(const same of [false,true]) {
    assert.equal(rows.filter(r=>(r[i]===r[j])===same).length % 2,0);
    equations++;
  }
}
const original=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]];
const marked=[[4,5],[6,7]];
const pairKey=([a,b])=>[a,b].sort((x,y)=>x-y).join('');
const pathsFound=[], covers=[];
let reference=0;
for(const A of original) for(const id of witness) {
  const c=completion(id,[...A,...marked]);
  if(!c||c[2]!==c[3])continue;
  const m=c[2], use=A.filter((_,j)=>c[j]===m);
  if(use.length===1) {
    const key=pairKey(use[0]); assert.ok(key==='01'||key==='02');
    pathsFound.push(key);
    if(key==='01') {reference++;assert.equal(id,434);}
  } else if(use.length===2) {
    const {paths,col}=parts(id);
    const comp=groups([...paths.filter((_,j)=>col[j]===m),...marked]);
    const pairing=comp.map(g=>g.filter(x=>x<4)).map(pairKey).sort();
    assert.deepEqual(pairing,['02','13']);
    covers.push(pairing);
  }
}
assert.equal(reference,1);
function perms(x){return x.length?x.flatMap((j,k)=>perms(x.filter((_,i)=>i!==k)).map(a=>[j,...a])):[[]];}
const companion=perms([0,1,2,3]).filter(x=>x.some((j,i)=>i>0&&pairKey([j,x[i-1]])==='02'));
assert.deepEqual([...new Set(companion.map(x=>pairKey([x[0],x[3]])))].sort(),['01','03','12','13','23']);
const markedCovers=original.filter(M=>M.some(e=>pairKey(e)==='02'));
assert.equal(markedCovers.length,1);
assert.deepEqual(markedCovers[0].map(pairKey),['02','13']);
console.log(JSON.stringify({types:840,equations,witnessWeight:witness.length,reference,allowedPaths:[...new Set(pathsFound)],allowedCovers:covers.length}));
