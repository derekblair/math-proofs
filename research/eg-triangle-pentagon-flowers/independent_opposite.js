const first=[[0,1,4,5,6,2],[0,2,7,8,9,3],[0,3,10,11,12,1]];
function accept(f){
 const deg=new Map(), used=new Map(), wedges=new Set(), es=[];
 for(const p of f){
  let e=new Set();es.push(e);
  for(let i=0;i<6;i++){
   const a=p[i], b=p[(i+1)%6], c=p[(i+5)%6];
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
function* extensions(f,u,v){
 let z=1+Math.max(...f.flat());
 function* inject(p,next){
  if(p.length===5){yield [u,...p.slice(1),v];return}
  for(let w=0;w<=next;w++)if(w!==v&&!p.includes(w))
   yield* inject([...p,w],next+(w===next));
 }
 yield* inject([u],z);
}
let counts=[0,0,0,0];
for(const p of extensions(first,4,5)){
 let fs=[...first,p],g=accept(fs);if(!g)continue;counts[0]++;
 if(witness(g))continue;counts[1]++;
 for(const q of extensions(fs,5,6)){
  let h=accept([...fs,q]);if(!h)continue;counts[2]++;
  if(!witness(h))counts[3]++;
 }
}
if(counts.toString()!=="61,14,118,0")throw Error(String(counts));
console.log(counts);
