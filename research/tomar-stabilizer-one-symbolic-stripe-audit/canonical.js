'use strict';
// The original affine equations ignore labels on the radial triples.
// Canonicalize their stronger, six-colored incidence hypergraph.
const key=(W,map)=>W.map(group=>group.map(edge=>edge.map(x=>map[x]).sort((a,b)=>a-b).join('')).sort().join(',')).join(';');
function canonical(W){
 const H=W.flatMap((group,t)=>group.map(edge=>({edge,t})));
 if(H.length!==12||H.some(h=>new Set(h.edge).size!==3))throw Error('bad affine signature');
 const incident=Array.from({length:9},(_,i)=>H.filter(h=>h.edge.includes(i)));
 let nodes=0;
 function visit(parts){
  nodes++;
  for(;;){
   const colors=Array(9);
   parts.forEach((g,i)=>g.forEach(v=>colors[v]=i));
   const split=parts.flatMap(g=>{
    const aux=new Map();
    for(const v of g){
     const s=incident[v].map(({t,edge})=>t+':'+edge.filter(x=>x!==v).map(x=>colors[x]).sort((a,b)=>a-b).join(',')).sort().join(';');
     if(!aux.has(s))aux.set(s,[]);
     aux.get(s).push(v);
    }
    return [...aux.keys()].sort().map(s=>aux.get(s));
   });
   if(split.length===parts.length)break;
   parts=split;
  }
  if(parts.length===9){
   const map=Array(9);parts.forEach(([x],i)=>map[x]=i);
   return key(W,map);
  }
  const i=parts.findIndex(g=>g.length>1);
  let best=null;
  for(const z of parts[i]){
   const candidate=visit(parts.slice(0,i).concat([[z],parts[i].filter(v=>v!==z)],parts.slice(i+1)));
   if(best===null||candidate<best)best=candidate;
  }
  return best;
 }
 return {key:visit([Array.from({length:9},(_,i)=>i)]),nodes};
}
module.exports={canonical};
