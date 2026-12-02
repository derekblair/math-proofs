"use strict";
const n=5, permutations=[],edges=[];
function order(p){
 if(p.length===n){const q=p.slice();p.forEach((u,i)=>q[u]=i);permutations.push(q);return;}
 for(let i=0;i<n;i++)if(!p.includes(i))order([...p,i]);
}
order([]);
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
let checks=0,conflicts=0;const seen=new Set;
for(let mask=0;mask<1<<edges.length;mask++){
 const a=Array(n).fill(0);
 edges.forEach(([u,v],i)=>{if(mask>>i&1)a[u]|=1<<v;});
 for(let u=n-1;u>=0;u--)for(let v=u+1;v<n;v++)if(a[u]>>v&1)a[u]|=a[v];
 const id=a.join(",");if(seen.has(id))continue;seen.add(id);
 const le=(u,v)=>u===v||!!(a[u]>>v&1);
 const extensions=permutations.filter(p=>a.every((r,u)=>a.every((_,v)=>!(r>>v&1)||p[u]<p[v])));
 const pairs=[];
 for(let u=0;u<n;u++)for(let v=0;v<n;v++)if(!le(u,v)&&!le(v,u))pairs.push([u,v]);
 for(const [x,y] of pairs)for(const [z,w] of pairs){
  const empty=extensions.every(o=>!(o[y]<o[x]&&o[w]<o[z]));
  if(empty!==(le(x,w)&&le(z,y)))throw Error("Conflict characterization");
  checks++;if(empty)conflicts++;
 }
}
if(seen.size!==357||checks!==48448||conflicts!==7220)throw Error("Coverage");
console.log({posets:seen.size,checks,conflicts});
