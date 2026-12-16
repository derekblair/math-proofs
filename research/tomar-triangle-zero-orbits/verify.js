"use strict";

const n=8,V=Array.from({length:n},(_,i)=>i);
const allE=V.flatMap(a=>V.filter(b=>b>a).map(b=>[a,b]));
const edgeId=V.map(a=>V.map(b=>allE.findIndex(([x,y])=>x===Math.min(a,b)&&y===Math.max(a,b))));
const bit=i=>1<<i;
const norm=A=>A.reduce((m,k)=>m|bit(k),0);
const K=(1<<28)-1;
const perms=[];
function perm(p,used){
 if(p.length===n){perms.push(allE.map(([x,y])=>edgeId[p[x]][p[y]]));return;}
 for(const i of V)if(!(used>>i&1))perm(p.concat(i),used|bit(i));
}
perm([],0);
const seen=new Set(),shapes=[];
const degree=V.map(()=>3);
function pick(i,options,k,L,go){
 if(!k){go(L);return;}
 for(let j=i;j<=options.length-k;j++)pick(j+1,options,k-1,L.concat(options[j]),go);
}
function gen(i,edges){
 if(i===n){
  const m=norm(edges);
  if(seen.has(m)) return;
  const orbit=new Set(perms.map(p=>norm(edges.map(x=>p[x]))));
  for(const x of orbit)seen.add(x);
  shapes.push({edges,orbit:orbit.size});
  return;
 }
 const opts=V.filter(j=>j>i&&degree[j]>0);
 pick(0,opts,degree[i],[],L=>{
  for(const j of L)degree[j]--;
  gen(i+1,edges.concat(L.map(j=>edgeId[i][j])));
  for(const j of L)degree[j]++;
 });
}
gen(0,[]);
function factors(edges){
 const rem=K^norm(edges), rows=[];
 function matching(S,E){
  if(!S){rows.push(E);return;}
  const a=31-Math.clz32(S&-S),rest=S^bit(a);
  for(let b=a+1;b<n;b++)if(rest>>b&1&&rem>>edgeId[a][b]&1){
   matching(rest^bit(b),E|bit(edgeId[a][b]));
  }
 }
 matching(255,0);
 let count=0;
 function search(left){
  if(!left){count++;return;}
  const e=left&-left;
  for(const m of rows)if((m&left)===m&&(m&e))search(left^m);
 }
 search(rem);return count;
}
function packets(edges){
 const rows=[];
 const edgeMask=k=>allE[k].reduce((s,v)=>s|bit(v),0);
 pick(0,edges,4,[],G=>{
  if(G.some(x=>G.filter(y=>y!==x&&(edgeMask(x)&edgeMask(y))).length>1))return;
  rows.push(norm(G));
 });
 let count=0;
 function search(left){
  if(!left){count++;return;}
  const e=left&-left;
  for(const m of rows)if((m&left)===m&&(m&e))search(left^m);
 }
 search(norm(edges));return count;
}
const answer=shapes.map(s=>({edges:s.edges.map(i=>allE[i]),orbit:s.orbit,factorizations:factors(s.edges),partitions:packets(s.edges)}));


function lineFactorizations(E){
 const mask=K^norm(E), matches=[];
 function match(remaining,edges){
  if(!remaining){matches.push(edges);return;}
  const a=31-Math.clz32(remaining&-remaining),rest=remaining^bit(a);
  for(let b=a+1;b<8;b++)if(rest>>b&1&&mask>>edgeId[a][b]&1){
   match(rest^bit(b),edges|bit(edgeId[a][b]));
  }
 }
 match(255,0);
 const out=[];
 function exact(left,current){
  if(!left){out.push(current.slice().sort((a,b)=>a-b));return;}
  for(const r of matches)if((r&left)===r&&(r&(left&-left)))exact(left^r,current.concat(r));
 }
 exact(mask,[]);
 return out;
}
function allowedPackets(E){
 const vertexMasks=allE.map(e=>norm(e));
 const lists=new Map();
 const rowOrder=[[0,1,2,3],[1,0,3,2],[2,3,0,1],[3,2,1,0]];
 const canon=a=>Math.min(...rowOrder.map(q=>q.reduce((s,k,i)=>s+(a[k]<<(5*i)),0)));
 const decode=i=>[0,1,2,3].map(k=>i>>(5*k)&31);
 pick(0,E,4,[],G=>{
  const x=new Set(),mask=norm(G);
  for(const a of G)for(const b of G)if(a!==b)for(const c of G)if(c!==a&&c!==b){
   const d=G.find(z=>z!==a&&z!==b&&z!==c);
   if((vertexMasks[a]&vertexMasks[b])||(vertexMasks[a]&vertexMasks[c])||
      (vertexMasks[b]&vertexMasks[d])||(vertexMasks[c]&vertexMasks[d]))continue;
   x.add(canon([a,b,c,d]));
  }
  if(x.size)lists.set(mask,[...x].map(decode));
 });
 const packs=[];
 function exact(left,current){
  if(!left){packs.push(current);return;}
  for(const r of lists.keys())if((r&left)===r&&(r&(left&-left)))exact(left^r,current.concat(r));
 }
 exact(norm(E),[]);
 const assignments=packs.flatMap(([a,b,c])=>[[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]]);
 return {lists,assignments,canon};
}
const planeSides=[3,5,9];
const imageMask=(g,S)=>{let m=0;for(;S;S&=S-1)m|=bit(g[31-Math.clz32(S&-S)]);return m;};
function factorOrbits(E) {
 const H=norm(E);
 const factors=lineFactorizations(E);
 const aut=perms.filter(g=>imageMask(g,H)===H);
 const seen=new Set(), data=[];
 const packets=allowedPackets(E);
 for(const fs of factors){
  const k=fs.join(",");
  if(seen.has(k))continue;
  const stabilizer=[];
  for(const g of aut){
   const map=fs.map(r=>imageMask(g,r));
   const tk=map.slice().sort((a,b)=>a-b).join(",");
   seen.add(tk);
   if(tk!==k)continue;
   const pi=map.map(a=>fs.indexOf(a)), to=[], swap=[];
   for(const p of planeSides){
    const t=imageMask(pi,p), j=planeSides.findIndex(m=>m===t||m===(15^t));
    if(j<0)throw Error("invalid induced side");
    to.push(j);swap.push(t!==planeSides[j]);
   }
   stabilizer.push({g,to,swap});
  }
  let numerator=0;
  for(const {g,to,swap} of stabilizer){
   let fixed=0;
   for(const tuple of packets.assignments){
    if(tuple.some((m,j)=>imageMask(g,m)!==tuple[to[j]]))continue;
    let contribution=1, done=0;
    for(let s=0;s<3;s++)if(!(done>>s&1)){
     let j=s;
     const cycle=[];
     do{cycle.push(j);done|=bit(j);j=to[j];}while(j!==s);
     let good=0;
     for(const row of packets.lists.get(tuple[s])){
      const target=packets.canon(row);
      let a=row;
      for(const z of cycle){
       a=a.map(t=>g[t]);
       if(swap[z])a=[a[0],a[2],a[1],a[3]];
      }
      if(packets.canon(a)===target)good++;
     }
     contribution*=good;
    }
    fixed+=contribution;
   }
   numerator+=fixed;
  }
  if(numerator%stabilizer.length)throw Error("nonintegral orbit census");
  data.push({stabilizer:stabilizer.length,orbits:numerator/stabilizer.length});
 }
 if(seen.size!==factors.length)throw Error("bad factorization action");
 return {aut:aut.length,factors:factors.length,assigned:packets.assignments.length,data,
  count:data.reduce((a,b)=>a+b.orbits,0)};
}
const result=shapes.map(s=>factorOrbits(s.edges));

function explicitShapeCheck(E) {
 const F=lineFactorizations(E)[0], H=norm(E), packet=allowedPackets(E);
 const aut=perms.filter(g=>imageMask(g,H)===H&&F.every(x=>F.includes(imageMask(g,x))));
 const fix=(g,configuration)=>{
  const pi=F.map(m=>F.indexOf(imageMask(g,m))), result=[];
  for(let j=0;j<3;j++){
   const p=imageMask(pi,planeSides[j]);
   const t=planeSides.findIndex(a=>a===p||a===(p^15));
   const a=configuration[j].map(x=>g[x]);
   result[t]=packet.canon(p===planeSides[t]?a:[a[0],a[2],a[1],a[3]]);
  }
  return result.join(",");
 };
 const representatives=new Set();
 let raw=0;
 function visit(rows,j,R){
  if(j===3){
   raw++;representatives.add(aut.map(g=>fix(g,rows)).sort()[0]);
   return;
  }
  for(const a of packet.lists.get(R[j]))visit(rows.concat([a]),j+1,R);
 }
 packet.assignments.forEach(R=>visit([],0,R));
 return {raw,canonical:representatives.size};
}

const cross=explicitShapeCheck(shapes[2].edges);
if(result.map(x=>x.count).join()!=="2426,22218,50632,11344,12336,13248"||
 result.reduce((s,r)=>s+r.count,0)!==112204||cross.raw!==33744||cross.canonical!==16872)throw Error("unexpected census");
if(!process.argv.includes("--emit-representatives"))console.log(JSON.stringify({result,cross,total:112204},null,2));

if (process.argv.includes("--representatives") || process.argv.includes("--emit-representatives")) {
 const emit=process.argv.includes("--emit-representatives");
 const summary=[];
 for(const [i,{edges:E}] of shapes.entries()){
  const H=norm(E), fses=lineFactorizations(E), packet=allowedPackets(E);
  const aut=perms.filter(g=>imageMask(g,H)===H);
  const factorSeen=new Set();
  const cases=[];
  for(const fs of fses){
   if(factorSeen.has(fs.join(",")))continue;
   const st=[];
   for(const g of aut){
    const f=fs.map(x=>imageMask(g,x));
    factorSeen.add(f.slice().sort((x,y)=>x-y).join(","));
    if(!f.every(x=>fs.includes(x)))continue;
    const pi=f.map(x=>fs.indexOf(x)), to=[], flips=[];
    for(const m of planeSides){
     const x=imageMask(pi,m);
     to.push(planeSides.findIndex(y=>y===x||y===(15^x)));
     flips.push(x!==planeSides[to.at(-1)]);
    }
    st.push([g,to,flips]);
   }
   const seen=new Set();
   let raw=0, number=0;
   for(const R of packet.assignments){
    for(const a of packet.lists.get(R[0]))for(const b of packet.lists.get(R[1]))for(const c of packet.lists.get(R[2])){
     raw++;
     const rows=[a,b,c], key=rows.map(packet.canon).join(",");
     if(seen.has(key))continue;
     number++;
     let canonical=null;
     for(const [g,to,flip] of st){
      const codes=[];
      for(let j=0;j<3;j++){
       const z=rows[j].map(x=>g[x]);
       codes[to[j]]=packet.canon(flip[j]?[z[0],z[2],z[1],z[3]]:z);
      }
      const k=codes.join(",");
      seen.add(k);
      if(canonical===null||k<canonical)canonical=k;
     }
     if(emit)console.log(JSON.stringify({shape:i+1,cubicEdgeMask:H,complementMatchingMasks:fs,rectangleCodes:canonical.split(",").map(Number)}));
    }
   }
   if(seen.size!==raw||number!==result[i].data[cases.length].orbits)throw Error("explicit orbit expansion disagreement");
   cases.push({raw,classes:number});
  }
  summary.push(cases);
 }
 if(!emit)console.log(JSON.stringify({explicitAll:true,summary,total:summary.flat().reduce((a,b)=>a+b.classes,0)},null,2));
}
