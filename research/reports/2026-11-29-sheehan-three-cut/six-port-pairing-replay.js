"use strict";
const range=n=>Array.from({length:n},(_,i)=>i);
const edges=p=>p.slice(1).map((v,i)=>[p[i],v]);
const ring=p=>edges(p.concat(p[0]));
const G=ring(range(20)).concat(...[[2,6,0,8,4,12,14],[10,16,18],[5,1,9,3,7,11,15,17,19,13]].map(ring));
const W=range(10), K=G.filter(([u,v])=>W.includes(u)&&W.includes(v));
const adjacent=(E,x,y)=>E.some(([u,v])=>x===u&&y===v||x===v&&y===u);
function visit(E,v,A) {for(let u of A)for(let w of v)if(!A.has(w)&&adjacent(E,u,w))A.add(w);return A;}
function* walks(path, unused) {
 if(!unused.length){yield path;return;}
 for(let w of unused)if(adjacent(K,path.at(-1),w))yield* walks([...path,w],unused.filter(u=>u!==w));
}
const P=[...walks([0],W.slice(1))], U=P.filter(p=>p.at(-1)===9);
const h=P.filter(p=>adjacent(K,p.at(-1),0)).length/2;
const T=[[[2,4],[5,7]],[[2,7],[4,5]],[[2,5],[4,7]]];
const fill=(p,t)=>{
 const C=K.filter(([u,v])=>!adjacent(edges(p),u,v));
 const parts=t.map(([u,v])=>[visit(C,W,new Set([u])),v]);
 return parts.every(([part,v])=>part.has(v))&&new Set(parts.flatMap(([part])=>[...part])).size===10;
};
const counts=T.map(t=>U.filter(p=>fill(p,t)).length);
const alt=[0,1,2,6,5,4,8,7,3,9];
const valid=U.some(p=>p.every((x,i)=>x===alt[i]))&&fill(alt,T[0]);
const cut=[1,3,6,8], residual=W.filter(i=>!cut.includes(i));
const remaining=K.filter(([u,v])=>residual.includes(u)&&residual.includes(v));
if(h!==0||counts.join()!=="6,4,6"||!valid||remaining.flat().join()!=="4,5") throw Error("certificate mismatch");
console.log({h,counts,valid,cut,residual,remaining});
