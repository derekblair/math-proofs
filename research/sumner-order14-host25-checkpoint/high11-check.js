"use strict";
const n=14,edges=[];
for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(b>=12)edges.push([a,b]);
const S=new Set(),classes={},literal=[];
function code(A){
 function E(v,p,s){return "("+A[v].filter(([w])=>w!==p).map(([w,d])=>(s*d===1?"+":"-")+E(w,v,s)).sort().join("")+")";}
 return A.flatMap((_,v)=>[E(v,-1,1),E(v,-1,-1)]).sort()[0];
}
let raw=0;
for(let l=0;l<edges.length;l++)for(let r=l+1;r<edges.length;r++)for(let sign=0;sign<4;sign++){
 const A=Array.from({length:n},()=>[]);function arc(v,w,d){A[v].push([w,d]);A[w].push([v,-d]);}
 for(let i=1;i<=11;i++)arc(0,i,1);arc(...edges[l],sign&1?1:-1);arc(...edges[r],sign&2?1:-1);
 const seen=new Set([0]),Q=[0];
 for(let i=0;i<Q.length;i++)for(const [v] of A[Q[i]])if(!seen.has(v)){seen.add(v);Q.push(v);}
 if(Q.length!==n)continue;
 const sigma=Math.max(...A.flatMap(E=>[-1,1].map(s=>E.filter(([,d])=>d===s).length)));
 if(sigma!==11)continue;raw++;
 const k=code(A);if(S.has(k))continue;S.add(k);
 const opp=Math.max(...A.flatMap(E=>[-1,1].flatMap(s=>E.some(([x,e])=>e===s&&A[x].length===1)?[E.filter(([,d])=>d===-s).length]:[])));
 classes[opp]=(classes[opp]??0)+1;
 literal.push({k,opp});
}
literal.sort((a,b)=>a.k<b.k?-1:a.k>b.k?1:0);
console.log(JSON.stringify({raw,keys:S.size,classes,literal},null,2));
