"use strict";
const assert=require("node:assert/strict");
let seed=7575281;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
function one(B,u,v,l,mat) {
 const q=B.length, used=new Set(), block=[];
 for(const e of mat.filter(e=>!e.includes(u)&&!e.includes(v)).slice(0,l-2)){block.push(e);for(const x of e)used.add(x)}
 assert.equal(block.length,l-2);
 for(let x=0;x<q;++x)if(!used.has(x))block.push([x]);
 const N=block.length,U=block.findIndex(a=>a[0]===u),V=block.findIndex(a=>a[0]===v);
 const A=Array.from({length:N+1},(_,i)=>Array.from({length:N+1},(_,j)=>
 i===j?false:i===N?(j===U||j===V):j===N?(i===U||i===V):block[i].every(x=>block[j].every(y=>!B[x][y]))));
 const missing=[];
 for(let i=0;i<N;++i)for(let j=i+1;j<N;++j)if(!A[i][j]){missing.push([i,j]);A[i][j]=A[j][i]=true}
 let C=[N,U,...Array.from({length:N},(_,i)=>i).filter(i=>i!==U&&i!==V),V];
 while(missing.length) {
  const [a,b]=missing.pop();A[a][b]=A[b][a]=false;
  const ia=C.indexOf(a),ib=C.indexOf(b),m=N+1;
  if((ia+1)%m!==ib&&(ib+1)%m!==ia)continue;
  const sign=(ia+1)%m===ib?-1:1;
  const P=Array.from({length:m},(_,i)=>C[(ia+sign*i+m)%m]);
  assert.equal(P.at(-1),b);
  const j=P.findIndex((x,i)=>i<m-1&&A[x][b]&&A[a][P[i+1]]);
  assert(j>=0);
  C=[...P.slice(0,j+1),...P.slice(j+1).reverse()];
  assert(C.every((x,i)=>A[x][C[(i+1)%m]]));
 }
 const r=C.indexOf(N),m=N+1;
 let p=Array.from({length:N},(_,i)=>C[(r+i+1)%m]).flatMap(i=>block[i]);
 if(p[0]!==u)p.reverse();
 assert.equal(p[0],u);assert.equal(p.at(-1),v);assert.equal(p.length,q);assert.equal(new Set(p).size,q);
 assert.equal(p.slice(1).filter((x,i)=>B[x][p[i]]).length,l-2);
}
let paths=0,small=0,arith=0;
for(let q=13;q<=67;q++)for(let rep=0;rep<10;++rep){
 const l=2+rand(Math.floor((q-5)/3)),D=Math.min(q>>3,(q-l-1)>>2);
 const B=Array.from({length:q},()=>Array(q).fill(false)), deg=Array(q).fill(0);
 const ord=Array.from({length:q},(_,i)=>i);
 for(let j=ord.length-1;j>0;--j){const k=rand(j+1);[ord[j],ord[k]]=[ord[k],ord[j]]}
 let e=0;
 for(const x of ord)for(const y of ord)if(x<y&&deg[x]<D&&deg[y]<D&&rand(rep===0?30:4)===0){B[x][y]=B[y][x]=true;++deg[x];++deg[y];++e}
 const used=new Set(),mat=[];
 for(const x of ord)if(!used.has(x)){const y=ord.find(y=>!used.has(y)&&B[x][y]);if(y!==undefined){used.add(x);used.add(y);mat.push([x,y])}}
 if(mat.length<l){assert(e<=2*(l-1)*D);++small}
 else for(let i=0;i<24;++i){const u=rand(q),v=(u+1+rand(q-1))%q;one(B,u,v,l,mat);++paths}
}
for(let k=13;k<=3000;++k)for(let l=2;l<k-1;++l){
 const n=2*k-1,q=n-l,D=q/8,goal=l*((k-1)>>2);
 if(q-l-1>=4*D){assert(l*q/2-2*(l-1)*D>=goal);assert(l*(q-1)>=goal)}
 else assert(l*(l-1)/2-1>=goal)
 ++arith;
}
console.log({paths,small,arith});
