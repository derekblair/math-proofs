"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const rows=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const target={
 theta:{root:1,E:[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]]},
 b1:{root:0,E:[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]]},
 b2:{root:0,E:[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]]}
};
const mod=(a,p)=>((a%p)+p)%p;
let cases=0,phasesChecked=0;const hist={};
for(const [name,T] of Object.entries(target)){
 const entries=rows.filter(x=>x.name===name),casesSeen=new Set();
 for(const {p,kind,a,b,D,top,bottom,rung} of entries){
   assert(p===5||p===7);
   assert(kind===0||kind===1);
   assert(kind?a>=0&&a<p&&b>=0&&b<p:b===0&&a>=0&&a<=p);
   assert(D===16||D===32);
   const k=[p,kind,a,b].join(",");assert(!casesSeen.has(k));casesSeen.add(k);
   // In class two, v^y u^x d^z uses d=c^-1 instead of the searcher's
   // u^x v^y c^z convention. Right multiplication uses x*new_y.
   const norm=([x,y,z])=>[mod(x,p),mod(y,p),mod(z-a*Math.floor(x/p)-b*Math.floor(y/p),p)];
   const advance=(s,g)=>{
     if(!g)return s;
     const [x,y,z]=s,d=Math.sign(g),i=Math.abs(g);
     if(kind)return i===1?norm([x+d,y,z]):norm([x,y+d,z+x*d]);
     if(a===p)return i===1?[x,mod(y+d,p),0]:[mod(x+d,p*p),y,0];
     return i===1?[mod(x+d,p*p),y,0]:[mod(x+a*d,p*p),mod(y+d,p),0];
   };
   const read=(W,start)=>{
     assert.equal(W[0],T.root);assert.equal(W.at(-1),T.root);assert.equal(W.length,D+1);
     let g=start;const q=[[W[0],g]];
     for(let i=1;i<W.length;i++){
       const u=W[i-1],v=W[i],e=T.E.find(([x,y])=>x===u&&y===v||y===u&&x===v);assert(e);
       g=advance(g,e[2]*(e[0]===u?1:-1));q.push([v,g]);
     }return q;
   };
   const eq=(x,y)=>x.join(",")===y.join(",");
   const paths=[],Tops=[[0,0,0]],Bots=[];
   for(let i=0;i<4;i++){
       const S=read(top,Tops.at(-1));paths.push({u:i,v:i+1,S});Tops.push(S.at(-1)[1]);
   }
   for(let i=0;i<5;i++){
       const S=read(rung,Tops[i]);paths.push({u:i,v:5+i,S});Bots.push(S.at(-1)[1]);
   }
   for(let i=0;i<4;i++){
       const S=read(bottom,Bots[i]);assert(eq(S.at(-1)[1],Bots[i+1]));
       paths.push({u:5+i,v:6+i,S});
   }
   assert.equal(paths.length,13);
   const ends=new Map(),occ=new Set();
   for(const {u,v,S} of paths)S.forEach(([f,x],i)=>{
       const key=[f,...x].join(","),e=i===0?u:i===D?v:null;
       if(e!==null&&ends.has(e)){assert.equal(key,ends.get(e));return;}
       if(e!==null)ends.set(e,key);
       assert(!occ.has(key));occ.add(key);
   });
   assert.equal(ends.size,10);assert.equal(occ.size,13*D-3);
   cases++;phasesChecked+=occ.size;const h=[p,kind,D].join(",");hist[h]=(hist[h]??0)+1;
 }
 for(const p of [5,7]){
   for(let a=0;a<=p;a++)assert(casesSeen.has([p,0,a,0].join(",")));
   for(let a=0;a<p;a++)for(let b=0;b<p;b++)assert(casesSeen.has([p,1,a,b].join(",")));
 }
 assert.equal(entries.length,88);
}
assert.equal(cases,264);assert.equal(rows.length,cases);
console.log(JSON.stringify({cases,phasesChecked,hist}));
