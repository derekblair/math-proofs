"use strict";
const assert=require("node:assert/strict");
function prep(d){
  const n=1<<d,A=new Map();
  for(let x=1;x<n;x++)for(let y=x+1;y<n;y++){
    let z=0,i=0;
    for(let u=0;u<d;u++)for(let v=u+1;v<d;v++){
      const bit=((x>>u&1)*(y>>v&1))^((y>>u&1)*(x>>v&1));z|=bit<<i++;
    }
    A.set(z,new Set([x,y,x^y]));
  }
  return A;
}
const out=[];
for(const d of [4,5,6]){
  const A=prep(d),X=[...A.keys()].sort((x,y)=>x-y),U=new Set();
  for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++){
    const x=X[i],y=X[j];if(!A.has(x^y))continue;
    for(let k=j+1;k<X.length;k++){
      const z=X[k];if(z===(x^y))continue;
      const v=[x,y,z,x^y,x^z,y^z,x^y^z];
      if(v.every(q=>A.has(q)))U.add(v.sort((a,b)=>a-b).join(","));
    }
  }
  let star=0,clique=0;
  for(const row of U){
    const planes=row.split(",").map(q=>A.get(+q));
    const meeting=[...planes[0]].filter(x=>planes.every(p=>p.has(x)));
    const span=new Set([0]);
    for(const p of planes)for(const u of p)for(const v of [...span])span.add(u^v);
    if(meeting.length){assert.equal(meeting.length,1);assert.equal(span.size,16);star++;}
    else{assert.equal(span.size,8);clique++;}
  }
  out.push([d,A.size,U.size,star,clique]);
}
assert.deepEqual(out,[[4,35,30,15,15],[5,155,620,465,155],[6,651,11160,9765,1395]]);
console.log(JSON.stringify(out));
