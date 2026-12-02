"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const E={
 theta:[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],
 b1:[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],
 b2:[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]],
 k4:[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]]
};
const Lorder=[[2,7],[2,1],[7,6],[1,6],[2,3],[7,8],[3,8],[1,0],[6,5],[0,5],[3,4],[8,9],[4,9]];
const Korder=[[0,1],[0,2],[1,2],[0,3],[1,3],[2,3]];
const mod=(x,n)=>((x%n)+n)%n, key=x=>x.join(",");
function leftModel({kind,a,b,s,t}){
  let A=[],u,v;
  if(kind===0||kind===1){
    const X=kind===0?27:9,Y=kind===0?3:9;
    for(let x=0;x<X;x++)for(let y=0;y<Y;y++)A.push([x,y]);
    const move=(m,n)=>([x,y])=>[mod(x+m,X),mod(y+n,Y)];
    if(kind===1){u=move(1,0);v=move(0,1);}
    else if(a<9){u=move(1,0);v=move(a,1);}
    else {u=move(3*(a-9),1);v=move(1,0);}
  }else if(kind===2||kind===5){
    const X=kind===2?9:27;
    for(let x=0;x<X;x++)for(let y=0;y<3;y++)for(let z=0;z<3;z++)A.push([x,y,z]);
    const e=([x,y,z])=>[mod(x+1,X),y,mod(z+(x===X-1?s:0),3)];
    const f=([x,y,z])=>[x,mod(y+1,3),mod(z+x+(y===2?t:0),3)];
    const lead=kind===2?3:9,ef=(k,g)=>{let h=f(g);for(let i=0;i<k;i++)h=e(h);return h;};
    if(a<lead){u=e;v=g=>ef(a,g);}
    else{u=g=>ef(3*(a-lead),g);v=e;}
  }else{
    assert.equal(kind,3);
    for(let x=0;x<3;x++)for(let y=0;y<3;y++)for(let z=0;z<3;z++)for(let w=0;w<3;w++)A.push([x,y,z,w]);
    // Left multiplication in u^x v^y c^z d^w coordinates.
    u=([x,y,z,w])=>[mod(x+1,3),y,z,mod(w+(x===2?s:0),3)];
    v=([x,y,z,w])=>[x,mod(y+1,3),mod(z+x,3),mod(w+a*x*(x-1)/2+b*x*y+(y===2?t:0),3)];
  }
  const ids=new Map(A.map((x,i)=>[key(x),i]));
  assert.equal(ids.size,A.length);
  const U=A.map(x=>ids.get(key(u(x)))),V=A.map(x=>ids.get(key(v(x))));
  for(const P of [U,V]){assert(P.every(Number.isInteger));assert.equal(new Set(P).size,A.length);}
  const iu=[],iv=[];U.forEach((y,x)=>iu[y]=x);V.forEach((y,x)=>iv[y]=x);
  // Store the inverse of the walked gain, so each original right move
  // is checked by the corresponding inverse LEFT permutation.
  return {move:(i,g)=>g===0?i:g===1?iu[i]:g===-1?U[i]:g===2?iv[i]:V[i],order:A.length};
}
let allCases=0,allPhases=0;
for(const path of process.argv.slice(2)){
 const data=JSON.parse(fs.readFileSync(path,"utf8")),name=data[0].name;
 const hist={},have=new Set();let cases=0,phases=0;
 assert(E[name]); const fallback=name==="theta"?[8]:name==="k4"?[0,1,2,5,9]:[];
 for(const t of data){
   assert.equal(t.name,name);assert.equal(t.p,3);assert([0,1,2,3,5].includes(t.kind));
   assert([8,16,32].includes(t.D));assert(t.source==="ladder"||t.source==="k4");
   if(name==="k4")assert.equal(t.source,"k4");
   const h=[t.kind,t.a,t.b,t.s,t.t].join(",");assert(!have.has(h));have.add(h);
   const M=leftModel(t),ends=new Map(),occ=new Set();
   function pathOne(u,v,W){
     assert.equal(W.length,t.D+1);
     if(!ends.has(u)){assert.equal(ends.size,0);ends.set(u,[W[0],0]);occ.add([W[0],0].join(","));}
     let [site,g]=ends.get(u);assert.equal(site,W[0]);
     for(let i=1;i<W.length;i++){
       const f=E[name].find(([a,b])=>a===W[i-1]&&b===W[i]||a===W[i]&&b===W[i-1]);assert(f);
       g=M.move(g,f[2]*(f[0]===W[i-1]?1:-1));
       const k=key([W[i],g]),terminal=i===W.length-1;
       if(terminal&&ends.has(v)){assert.equal(k,key(ends.get(v)));continue;}
       assert(!occ.has(k));occ.add(k);
       if(terminal)ends.set(v,[W[i],g]);
     }
   }
   if(t.paths){
     const edges=t.source==="ladder"?Lorder:Korder;
     assert.equal(t.paths.length,edges.length);
     edges.forEach(([u,v],i)=>pathOne(u,v,t.paths[i]));
   }else{
     assert.equal(t.source,"ladder");
     for(let i=0;i<4;i++)pathOne(i,i+1,t.top);
     for(let i=0;i<5;i++)pathOne(i,5+i,t.rung);
     for(let i=0;i<4;i++)pathOne(5+i,6+i,t.bottom);
   }
   assert.equal(ends.size,t.source==="ladder"?10:4);
   assert.equal(occ.size,t.source==="ladder"?13*t.D-3:6*t.D-2);
   cases++;phases+=occ.size;const h2=t.source+","+t.D;hist[h2]=(hist[h2]??0)+1;
 }
 const expect=new Set();
 for(let a=0;a<12;a++){
    if(fallback.includes(a)){for(let t=0;t<3;t++)expect.add([5,a,0,0,t].join(","));}
    else expect.add([0,a,0,0,0].join(","));
 }
 expect.add("1,0,0,0,0");
 for(let a=0;a<4;a++)for(let s=0;s<3;s++)for(let t=0;t<3;t++)expect.add([2,a,0,s,t].join(","));
 for(const [a,b] of [[1,0],[1,1],[1,2],[0,1]])for(let s=0;s<3;s++)for(let t=0;t<3;t++)expect.add([3,a,b,s,t].join(","));
 assert.deepEqual([...have].sort(),[...expect].sort());
 allCases+=cases;allPhases+=phases;console.log(JSON.stringify({name,cases,phases,hist}));
}
assert.equal(allCases,352);
console.log(JSON.stringify({allCases,allPhases}));
