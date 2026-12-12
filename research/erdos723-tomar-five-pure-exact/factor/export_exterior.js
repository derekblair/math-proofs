"use strict";
const charts = [{"q":[0,1,2,3,4,5,6,7,8,9],"variants":[[28672,2336,1156,530,73]],"orbit":12},{"q":[0,1,2,3,4,5,6,7,9,8],"variants":[[28672,2336,1154,532,73]],"orbit":360},{"q":[0,1,2,3,4,5,6,8,9,7],"variants":[[28672,2336,1153,532,74]],"orbit":240},{"q":[0,1,2,3,4,5,8,9,6,7],"variants":[[28672,2208,1281,530,76]],"orbit":1440},{"q":[0,1,2,3,4,6,7,8,5,9],"variants":[[28672,1312,2180,521,82]],"orbit":720},{"q":[0,1,2,3,4,6,7,9,5,8],"variants":[[28672,1312,2178,521,84]],"orbit":1440},{"q":[0,1,2,3,4,8,7,6,5,9],"variants":[[28672,1184,2308,521,82]],"orbit":180},{"q":[0,1,2,3,5,4,8,9,6,7],"variants":[[28672,2208,769,1042,76]],"orbit":480},{"q":[0,1,2,3,5,8,7,9,6,4],"variants":[[28672,672,2114,1041,268]],"orbit":480},{"q":[0,1,2,3,5,8,9,6,7,4],"variants":[[28672,2128,772,1057,138]],"orbit":480},{"q":[0,1,2,3,9,8,7,6,5,4],"variants":[[28672,648,2114,1057,276]],"orbit":60},{"q":[0,1,2,6,4,5,3,8,9,7],"variants":[[14336,16672,1153,532,74]],"orbit":720},{"q":[0,1,2,6,4,8,7,5,3,9],"variants":[[14336,1184,16644,529,74]],"orbit":1440},{"q":[0,1,2,6,5,8,3,9,7,4],"variants":[[14336,16480,642,1041,268]],"orbit":1440},{"q":[0,1,2,6,5,8,7,9,3,4],"variants":[[14336,672,16450,1041,268]],"orbit":1440},{"q":[0,1,5,8,9,3,7,4,6,2],"variants":[[6272,8272,1281,16418,524]],"orbit":288}];

const V=Array.from({length:5},(_,i)=>i);
const Eb=V.flatMap(i=>V.filter(j=>j>i).map(j=>[i,j]));
const pair=Eb.map(([i,j])=>(1<<i)|(1<<j)), lookup=new Map(pair.map((m,i)=>[m,i]));
const E=[], ep=Array.from({length:10},()=>new Int8Array(10).fill(-1));
for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)if(!(pair[i]&pair[j])){
 ep[i][j]=ep[j][i]=E.length;E.push([i,j]);
}
const missing=e=>31^(pair[E[e][0]]|pair[E[e][1]]);
const S=E.map((_,e)=>{
 const label=31-Math.clz32(missing(e));
 return 3*label+E.slice(0,e).filter((_,f)=>missing(e)===missing(f)).length;
});
const remaining=pair.map((p,u)=>V.filter(q=>!(p>>q&1)).map(q=>{
 const v=lookup.get(31^(p|(1<<q))), excluded=S[ep[u][v]];
 return [q*3,q*3+1,q*3+2].filter(s=>s!==excluded);
}));
const options=remaining.map((list,u)=>Array.from({length:4},(_,k)=>{
 const a=[list[0][0],list[1][k&1],list[2][k>>1]];
 const b=[list[0][1],list[1][1^(k&1)],list[2][1^(k>>1)]];
 const constraints=[[0,1],[0,2],[1,2]].map(([i,j])=>[
  lookup.get((1<<Math.floor(a[i]/3))|(1<<Math.floor(a[j]/3))),
  (1<<((a[i]%3)*3+a[j]%3))|(1<<((b[i]%3)*3+b[j]%3))
 ]);
 return {u,a,b,constraints};
}));
const goodMask=Array.from({length:512},(_,m)=>{
 for(let a=0;a<3;a++){
  if([0,1,2].every(b=>m>>(3*a+b)&1))return false;
  if([0,1,2].every(b=>m>>(3*b+a)&1))return false;
 }
 return true;
});
function contexts(charts){
 return charts.map(({q,variants})=>{
  if(variants.length!==1)throw Error("bad chart");
  const zero=variants[0];
  const used=[0,0,0,0,0];
  for(let z=0;z<5;z++)for(let e=0;e<15;e++)if(zero[z]>>e&1)used[z]|=1<<S[e];
  const at=pair.map((p,u)=>V.filter(z=>!(pair[q.indexOf(u)]>>z&1)));
  return {q,used,at,zero,good:0,external:0};
 });
}
const perm3=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
function zeroAssignments(ctx,left,emit){
 const avail=left.map((ys,u)=>{
  const zs=ctx.at[u], opts=[];
  for(const p of perm3){
   const rows=zs.map((z,j)=>[z,ys[p[j]]]);
   if(rows.every(([z,b])=>!(ctx.used[z]&b)))opts.push(rows);
  }
  return opts;
 });
 const occupied=ctx.used.slice();
 let n=0;
 const choices=Array(10);
 function visit(mask){
  if(!mask){
   if(occupied.some(s=>s!==32767))throw Error("failed singleton cover");
   n++;
   if(emit)emit(choices);
   return;
  }
  let selected=-1,opts;
  for(let j=0;j<10;j++)if(mask>>j&1){
   const cand=avail[j].filter(a=>a.every(([z,b])=>!(occupied[z]&b)));
   if(!cand.length)return;
   if(!opts||cand.length<opts.length){selected=j;opts=cand;}
   if(opts.length===1)break;
  }
  for(const r of opts){
   for(const [z,b] of r)occupied[z]|=b;
   choices[selected]=r;
   visit(mask^(1<<selected));
   for(const [z,b] of r)occupied[z]^=b;
  }
 }
 visit(1023);
 return n;
}
function exterior(charts,emit=null){
 const state=contexts(charts), used=new Uint16Array(10);
 let viable=0;
 const chosen=Array(10);
 function recurse(j){
  if(j===10){
   viable++;
   const remain=Eb.map(([a,b],u)=>{
    const list=[];
    for(let i=0;i<9;i++)if(!(used[u]>>i&1))list.push((1<<(3*a+Math.floor(i/3)))|(1<<(3*b+i%3)));
    if(list.length!==3)throw Error("not a leftover perfect matching");
    return list;
   });
   for(const [index,c] of state.entries()){
    const n=zeroAssignments(c,remain,emit?out=>emit(index,c,chosen,out):null);
    c.good+=Number(n>0);c.external+=n;
   }
   return;
  }
  for(const o of options[j]){
   if(o.constraints.some(([f,m])=>(used[f]&m)||!goodMask[used[f]|m]))continue;
   chosen[j]=o;
   for(const [f,m] of o.constraints)used[f]|=m;
   recurse(j+1);
   for(const [f,m] of o.constraints)used[f]^=m;
  }
 }
 recurse(0);
 return {viable,counts:state.map(c=>[c.good,c.external])};
}

function ambient(ctx,chosen,assignment,twins) {
 const lines=[];
 const B2=u=>20+u,B3=u=>30+u,C=s=>5+s;
 for(const [z,k] of Eb) {
  const i=lookup.get((1<<z)|(1<<k)),u=ctx.q[i];
  lines.push([z,k,B2(u),B3(u)]);
 }
 for(let z=0;z<5;z++)for(let e=0;e<15;e++)if(ctx.zero[z]>>e&1) {
  const [u,v]=E[e];lines.push([z,C(S[e]),B2(u),B2(v)]);
 }
 for(const {u,a,b} of chosen)for(const row of [a,b])lines.push([B2(u),...row.map(C)]);
 for(let u=0;u<10;u++)for(const [z,mask] of assignment[u]){
  const t=Array.from({length:15},(_,i)=>i).filter(i=>mask>>i&1);
  lines.push([z,B3(u),...t.map(C)]);
 }
 for(let u=0;u<10;u++)lines.push([B2(u),...pair.map((m,v)=>m&pair[u]?-1:B3(v)).filter(v=>v>=0)]);
 for(let e=0;e<15;e++){
  const [u,v]=E[e],p=Math.floor(S[e]/3),omit=twins[p][S[e]%3];
  lines.push([B3(u),B3(v),...perm3[0].filter(i=>i!==omit).map(i=>C(3*p+i))]);
  for(const r of [u,v])lines.push([B3(r),C(3*p+omit),...Eb[r].map(a=>B2(lookup.get((1<<a)|(1<<p))))]);
 }
 const seen=new Set();
 const labels=[0,0,0,0,0,...V.flatMap(j=>[1<<j,1<<j,1<<j]),...pair,...pair.map(m=>31^m)];
 for(const row of lines){
  if(row.length!==4||new Set(row).size!==4)throw Error("bad block");
  for(let p=0;p<5;p++)if(![1,4].includes(row.filter(x=>labels[x]>>p&1).length))throw Error("bad incidence");
  for(const [i,a] of row.entries())for(const b of row.slice(i+1)){
   const id=Math.min(a,b)*40+Math.max(a,b);
   if(seen.has(id))throw Error("repeated point pair");
   seen.add(id);
  }
 }
 if(lines.length!==130||seen.size!==780)throw Error("wrong ambient design");
 return {lines,labels};
}


const fs=require("fs"), path=require("path"), out=process.argv[2]||".";
fs.mkdirSync(out,{recursive:true});
const state=contexts(charts);
const file=[],count=Array(charts.length).fill(0);
for(const [i,c] of state.entries()){
 const f=path.join(out,String(i).padStart(2,"0")+".bin");
 file.push(fs.openSync(f,"w"));
}
const x=exterior(charts,(i,c,a,b)=>{
 const {lines}=ambient(c,a,b,V.map(()=>perm3[0]));
 if(count[i]===0){
  const tags=[0,0,0,0,0,...V.flatMap(j=>[1<<j,1<<j,1<<j]),...pair,...pair.map(m=>31^m)];
  const template=[];
  for(let p=0;p<5;p++)for(let k=0;k<6;k++){
   const copy=V.map(j=>perm3[j===p?k:0]);
   const D=ambient(c,a,b,copy).lines.slice(85);
   const subset=D.filter(vec=>vec.every(x=>tags[x]>>p&1));
   if(subset.length!==9)throw Error("wrong template");
   template.push(subset);
  }
  fs.writeFileSync(path.join(out,String(i).padStart(2,"0")+".txt"),[...c.q,...c.zero].join(" ")+"\n");
  if(i===0)fs.writeFileSync(path.join(out,"templates.bin"),Buffer.from([...tags,...template.flat(2)]));
 }
 fs.writeSync(file[i],Buffer.from(lines.slice(0,85).flat()));
 count[i]++;
});
for(const f of file)fs.closeSync(f);
console.log(JSON.stringify({count,viable:x.viable}));
