"use strict";
function edge(a,b){return a<b?a+","+b:b+","+a;}
function checkMap(faces){
 const edgeFaces=new Map(), adjacent=new Map();
 for(let f=0;f<faces.length;f++){
  const cycle=faces[f];
  if(new Set(cycle).size!==cycle.length||cycle.length<3)throw Error("face simplicity");
  for(let i=0;i<cycle.length;i++){
   const a=cycle[i],b=cycle[(i+1)%cycle.length],e=edge(a,b);
   if(!edgeFaces.has(e))edgeFaces.set(e,[]);
   edgeFaces.get(e).push(f);
   if(!adjacent.has(a))adjacent.set(a,new Set());
   if(!adjacent.has(b))adjacent.set(b,new Set());
   adjacent.get(a).add(b);
   adjacent.get(b).add(a);
  }
 }
 if([...edgeFaces.values()].some(fs=>fs.length!==2)||[...adjacent.values()].some(ns=>ns.size!==3))throw Error("incidence");
 for(let i=0;i<faces.length;i++)for(let j=0;j<i;j++){
  const common=faces[i].filter(x=>faces[j].includes(x));
  if(common.length>2||common.length===2&&!edgeFaces.get(edge(...common))?.every(f=>f===i||f===j))
    throw Error("face intersection");
 }
 for(const [v,neighbors] of adjacent){
  const link=[];
  for(const cycle of faces)if(cycle.includes(v)){
   const i=cycle.indexOf(v),l=cycle.length;
   link.push(edge(cycle[(i+l-1)%l],cycle[(i+1)%l]));
  }
  const n=[...neighbors];
  if(new Set(link).size!==3||![edge(n[0],n[1]),edge(n[0],n[2]),edge(n[1],n[2])].every(e=>link.includes(e)))
    throw Error("vertex link");
 }
 const all=[...adjacent.keys()], seen=new Set([all[0]]), stack=[all[0]];
 while(stack.length)for(const w of adjacent.get(stack.pop()))if(!seen.has(w)){seen.add(w);stack.push(w);}
 if(seen.size!==all.length||all.length-edgeFaces.size+faces.length!==1)throw Error("surface");
 return adjacent;
}
function projectiveDual(){
 const points=[0,1,2,3,4,5], triplets=[];
 for(const i of points)for(const j of points)for(const k of points)if(i<j&&j<k)triplets.push([i,j,k]);
 const used=new Map(), facets=[];
 function build(start){
  if(facets.length===10)return used.size===15&&[...used.values()].every(x=>x===2);
  for(let k=start;k+10-facets.length<=triplets.length;k++){
   const t=triplets[k], keys=[edge(t[0],t[1]),edge(t[0],t[2]),edge(t[1],t[2])];
   if(keys.some(e=>used.get(e)===2))continue;
   for(const e of keys)used.set(e,(used.get(e)??0)+1);
   facets.push(t);
   if(build(k+1))return true;
   facets.pop();
   for(const e of keys)used.set(e,used.get(e)-1);
  }
  return false;
 }
 if(!build(0))throw Error("triangulation");
 const faces=[];
 for(const i of points){
  const around=facets.map((t,k)=>t.includes(i)?k:-1).filter(k=>k>=0);
  const ring=[around[0]];
  while(ring.length<around.length){
   const last=ring.at(-1),next=around.find(k=>!ring.includes(k)&&facets[k].filter(x=>facets[last].includes(x)).length===2);
   if(next===undefined)throw Error("point link");
   ring.push(next);
  }
  faces.push(ring);
 }
 checkMap(faces);
 return faces;
}
function expand(faces,v){
 const map=checkMap(faces);
 const next=Math.max(...map.keys())+1;
 const ports=new Map([...map.get(v)].map((x,i)=>[x,next+i]));
 const out=faces.map(cycle=>cycle.flatMap((w,i)=>w!==v?[w]:[
   ports.get(cycle[(i+cycle.length-1)%cycle.length]),ports.get(cycle[(i+1)%cycle.length])]));
 out.push([...ports.values()]);
 checkMap(out);
 return {faces:out,ports:[...ports.values()]};
}
function findCycle(G,limit){
 for(const start of G.keys()){
  const path=[start],used=new Set(path);
  function extend(v){
   for(const w of G.get(v)){
    if(path.length===limit&&w===start)return true;
    if(path.length<limit&&w>start&&!used.has(w)){
     used.add(w);path.push(w);
     if(extend(w))return true;
     used.delete(w);path.pop();
    }
   }
   return false;
  }
  if(extend(start))return path;
 }
 return null;
}
function checkedExample(){
 const base=projectiveDual(), core=expand(base,0);
 const H=checkMap(core.faces), [u]=core.ports;
 const outside=[...H.keys()].filter(x=>!core.ports.includes(x));
 const x=outside.find(x=>[...H.get(x)].some(y=>outside.includes(y)));
 const y=[...H.get(x)].find(y=>outside.includes(y));
 const z=outside.find(w=>w!==x&&w!==y);
 const unmarked=[u,x,y,z], marked=[...H.keys()].filter(v=>!unmarked.includes(v));
 let faces=core.faces;
 for(const v of marked)faces=expand(faces,v).faces;
 const G=checkMap(faces);
 const originalTriangles=faces.filter(f=>f.length===3);
 if(originalTriangles.length!==8||G.size!==28||new Set(originalTriangles.flat()).size!==24||H.size!==12)throw Error("example scope");
 if(unmarked.some(v=>originalTriangles.some(f=>f.includes(v))))throw Error("unmarked mismatch");
 const cycle4=findCycle(G,4), cycle8=findCycle(G,8), cycle16=findCycle(G,16);
 if(cycle4||(!cycle8&&!cycle16))throw Error("dyadic example");
 return {originalOrder:G.size,quotientOrder:H.size,unmarked,originalFaces:faces,quotientFaces:core.faces,cycle8,cycle16};
}

console.log(JSON.stringify(checkedExample(),null,2));

