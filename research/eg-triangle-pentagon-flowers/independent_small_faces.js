const first=[[0,1,4,5,2],[0,2,7,8,9,3],[0,3,10,11,12,1]];
function accept(f){
 const deg=new Map(), used=new Map(), wedges=new Set(), es=[];
 for(const p of f){
  let e=new Set();es.push(e);
  for(let i=0;i<p.length;i++){
   const a=p[i], b=p[(i+1)%p.length], c=p[(i+p.length-1)%p.length];
   const id=(x,y)=>Math.min(x,y)*32+Math.max(x,y);
   const k=id(a,b), w=a*1024+id(b,c);
   if(wedges.has(w))return;wedges.add(w);
   e.add(k);used.set(k,(used.get(k)||0)+1);
   if(used.get(k)>2)return;
   for(const [x,y] of [[a,b],[b,a]]){
    if(!deg.has(x))deg.set(x,0);
    const mask=deg.get(x)|(1<<y);
    if(mask.toString(2).replaceAll("0","").length>3)return;
    deg.set(x,mask);
   }
  }
 }
 for(let i=0;i<f.length;i++)for(let j=0;j<i;j++){
  const iv=f[i].filter(v=>f[j].includes(v));
  if(iv.length>2)return;
  if(iv.length===2){
   const k=Math.min(...iv)*32+Math.max(...iv);
   if(!es[i].has(k)||!es[j].has(k))return;
  }
 }
 return deg;
}
function witness(g){
 for(const n of [4,8,16]) for(const [r] of g){
  function dfs(v,seen,d){
   if(d===n)return !!(g.get(v)&(1<<r));
   let avail=g.get(v)&~seen;
   while(avail){const a=avail&-avail;avail^=a;const u=31-Math.clz32(a);
    if(u>r&&dfs(u,seen|a,d+1))return true;
   }return false
  }
  if(dfs(r,1<<r,1))return n;
 }
 return 0;
}
function* extensions(f,u,v,L,parent){
 const old=new Set(f.flat());let z=1+Math.max(...old);
 function* inject(p,next){
  if(p.length===L-1){yield [u,...p.slice(1),v];return}
  for(let w=0;w<=next;w++)if((w>=z||old.has(w))&&w!==v&&!p.includes(w)&&!parent.includes(w))
   yield* inject([...p,w],next+(w===next));
 }
 yield* inject([u],z);
}

let states=[first], stats=[];
for(const [u,v] of [[1,4],[4,5],[5,2]]){
 let next=[], admissible=0;
 for(const fs of states)for(const p of extensions(fs,u,v,6,fs[0])){
   let h=accept([...fs,p]);if(!h)continue;
   admissible++;
   if(!witness(h))next.push([...fs,p]);
 }
 states=next;stats.push([admissible,states.length]);
}
if(JSON.stringify(stats)!=="[[9,1],[15,1],[5,1]]")throw Error(JSON.stringify(stats));
let fs=states[0], edges=new Map();
for(let i=0;i<fs.length;i++)for(let j=0;j<fs[i].length;j++){
 let u=fs[i][j],v=fs[i][(j+1)%fs[i].length];const k=Math.min(u,v)*32+Math.max(u,v);
 if(edges.has(k))edges.set(k,null);
 else edges.set(k,[i,j]);
}
let byType={};
for(const val of edges.values()){
 if(!val)continue;
 const [i,j]=val, p=fs[i],u=p[j],v=p[(j+1)%p.length];
 const c=p.findIndex((a,k)=>fs[0].includes(a)&&fs[0].includes(p[(k+1)%p.length]));
 const offset=(j-c+6)%6;
 if(![2,3,4].includes(offset))throw Error('bad boundary offset');
 let row=[];
 for(const L of [3,5,6]){
  let admissible=0,surv=0;
  for(const g of extensions(fs,u,v,L,p)){
   let h=accept([...fs,g]);if(!h)continue;
   admissible++;if(!witness(h))surv++;
  }
  row.push([admissible,surv]);
 }
 if(JSON.stringify(row)!==(offset===3?'[[1,0],[23,0],[85,1]]':'[[1,0],[7,0],[17,0]]'))throw Error(JSON.stringify(row));
 byType[offset]=(byType[offset]||0)+1;
}
if(JSON.stringify(byType)!=='{"2":5,"3":5,"4":5}')throw Error(JSON.stringify(byType));
console.log(stats,byType);

const tri=[];
function count(f,u,v,L,p){
 let a=0, b=0, last;
 for(const q of extensions(f,u,v,L,p)){let g=accept([...f,q]);if(!g)continue;
  a++;if(!witness(g)){b++;last=q;}}
 return [a,b,last];
}
for(const [p,q,L] of [[5,5,5],[5,5,6],[5,6,6],[6,6,6]]){
 let fresh=4;
 const range=k=>Array.from({length:k},()=>fresh++);
 const f=[[0,1,2],[0,2,...range(p-3),3],[0,3,...range(q-3),1]];
 const [a,b,last]=count(f,1,2,L,f[0]);tri.push([a,b]);
 if(p!==6){if(b)throw Error("triangle flower");continue;}
 if(b!==1)throw Error("666");f.push(last);
 const d=new Map();
 for(const x of f)for(let i=0;i<x.length;i++){
  let u=x[i],v=x[(i+1)%x.length], k=Math.min(u,v)*32+Math.max(u,v);
  d.set(k,d.has(k)?null:[x,u,v]);
 }
 const boundary=[...d.values()].filter(Boolean);
 if(boundary.length!==9||boundary.some(([x,u,v])=>count(f,u,v,3,x).slice(0,2).toString()!=="1,0"))throw Error("triangle extensions");
}
console.log(tri, "all nine additional triangle sides audited");
