"use strict";
const literal=[];
const n=14;
function near(pattern){
 const A=Array.from({length:n},()=>[]);
 const add=(u,v)=>{A[u].push([v,1]);A[v].push([u,-1]);};
 for(let j=1;j<=12;j++)add(0,j);
 if(pattern===0)add(0,13);
 if(pattern===1)add(13,0);
 if(pattern===2)add(1,13);
 if(pattern===3)add(13,1);
 return A;
}
function key(A){
 function E(v,p,s){return "("+A[v].filter(([w])=>w!==p).map(([w,d])=>(s*d===1?"+":"-")+E(w,v,s)).sort().join("")+")";}
 return A.flatMap((_,v)=>[E(v,-1,1),E(v,-1,-1)]).sort()[0];
}
for(let p=0;p<4;p++){
 const T=near(p),d=Math.max(...T.flatMap(r=>[-1,1].map(s=>r.filter(e=>e[1]===s).length)));
 if(d!==(p===0?13:12))throw Error("near-star degree");
 literal.push({name:["pure","mixed","outward terminal","reverse terminal"][p],key:key(T),d});
}
if(new Set(literal.map(x=>x.key)).size!==4)throw Error("distinct patterns");
for(let n=4;n<=100;n++){
 const N=2*n-3,d=n-2;
 if(Math.ceil((N-2)/2)!==d||N-1!==2*d||d<2)throw Error("degree arithmetic");
 for(let p=0;p<N;p++){
  let seen=0;
  for(let q=0;q<N;q++)if(p!==q&&((q-p+N)%N)<=d)seen++;
  if(seen!==d)throw Error("cyclic regular witness");
 }
}
console.log(JSON.stringify({literal,arithmeticOrders:[4,100]},null,2));
