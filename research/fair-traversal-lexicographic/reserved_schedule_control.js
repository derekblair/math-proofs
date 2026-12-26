"use strict";
const range=n=>[...Array(n).keys()];
const choose=(n,test)=>range(n).flatMap(i=>range(i).filter(j=>test(j,i)).map(j=>[j,i]));
function cutSize(edges,mask){return edges.reduce((s,[u,v])=>s+Number(((mask>>u)&1)!==((mask>>v)&1)),0);}
for(const d of [3,5,7]){
  const h=d+2,n=2*h;
  const missing=new Set(["0,1","1,2","2,3","3,4"]);
  for(let i=5;i<h;i+=2)missing.add(i+","+(i+1));
  const half=choose(h,(u,v)=>!missing.has(u+","+v));
  const edges=[...half,...half.map(([u,v])=>[u+h,v+h]),...[1,2,3].map(u=>[u,u+h])];
  const degrees=range(n).map(v=>edges.filter(e=>e.includes(v)).length);
  if(degrees.some(x=>x!==d))throw Error("base degree");
  const m=Math.ceil(2*d/3), b=2*m-d;
  // A proper cut and its complement have the same crossing count.
  let oddMin=Infinity,min=Infinity, checkedCorrelated=0;
  const delta=m-1, denom=m*d+delta, reserveFree=2*m*m-denom;
  const correlated=reserveFree>=0&&3*reserveFree>=denom&&m-Math.ceil(d/2)<=Math.floor(m/3);
  for(let mask=1;mask<1<<(n-1);mask++){
    const cut=cutSize(edges,mask);
    min=Math.min(min,cut);
    if(cut%2){
      oddMin=Math.min(oddMin,cut);
      if(cut*b<d)throw Error("residual odd cut");
      if(correlated){if(cut*reserveFree<denom)throw Error("correlated reserve cut");checkedCorrelated++;}
    }
  }
  if(oddMin!==3||min!==3)throw Error("seam");
  console.log(JSON.stringify({d,n,m,oddMin,checkedCuts:(1<<(n-1))-1, correlated,checkedCorrelated}));
}
const w=[2,2,3,3,2,2,3,3],D=5,n=w.length;
const x=w.map((u,i)=>2*u*w[(i+1)%n]);
const schedules=[Math.floor(x[0]/D),Math.ceil(x[0]/D)].map(t=>{
  const a=[t];
  for(let i=1;i<n;i++)a.push(2*w[i]-a.at(-1));
  if(a[0]+a.at(-1)!==2*w[0]||a.some(v=>v<1))throw Error("connected schedule");
  return a;
});
const selector=[D-(x[0]%D),x[0]%D];
if(x.some((u,i)=>u!==schedules[0][i]*selector[0]+schedules[1][i]*selector[1]))throw Error("mean");
console.log(JSON.stringify({w,D,x,schedules,selector}));

const ms=[4,4,6,6],degree=12;
const targets=ms.map((m,i)=>2*m*ms[(i+1)%4]);
const samples=[{visits:[4,4,5,5],e:[4,4,6,4],weight:1}, {visits:[3,3,5,5],e:[2,4,6,4],weight:2}];
for(let i=0;i<4;i++){
 if(samples.some(({visits,e})=>e[i]<2||e[i]+e[(i+3)%4]!==2*visits[i]))throw Error("unequal reserved degree");
 if(4*samples.reduce((t,{e,weight})=>t+e[i]*weight,0)!==targets[i])throw Error("unequal external mean");
 if(4*samples.reduce((t,{visits,weight})=>t+(ms[i]-visits[i])*weight,0)!==2*ms[i])throw Error("unequal internal mean");
}
console.log(JSON.stringify({ms,degree,samples}));
