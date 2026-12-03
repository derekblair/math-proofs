"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const exact={"ladder":[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],"barbell2":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]],"strip3":[[0,1,0],[1,2,0],[2,3,0],[0,4,0],[1,5,0],[2,6,0],[3,7,0],[4,5,1],[5,6,0],[6,7,2]]};
const base=[[0,1,-1],[1,2,-1],[2,3,-1],[3,4,-1],[0,5,-1],[1,6,-1],[2,7,-1],[3,8,-1],[4,9,-1],[5,6,0],[6,7,1],[7,8,2],[8,9,3]];
const sign=k=>k?-1:1,power=n=>n>=4&&(n&(n-1))===0;
function factors(z){let n=Math.abs(z);const r=[];for(let p=2;p*p<=n;p++)if(n%p===0){r.push(p);while(n%p===0)n/=p;}if(n>1)r.push(n);return r;}
function chart(check,w){
 const id=[0,0],x=[0,1],y=[1,check.t],raw=check.swap?[id,y,x]:[id,x,y],edges=new Map();
 const mul=([,x,s],[b,y,t])=>[b,x+sign(s)*y,s^t],inv=([a,x,s])=>[a,-sign(s)*x,s];
 for(const [a,b,k] of exact[check.type]){const [u,r]=raw[k];edges.set(a+":"+b,[b,u,r]);edges.set(b+":"+a,inv([a,u,r]));}
 function walk(a,W){const v=[a];for(const b of W){const g=edges.get(a[0]+":"+b);assert(g);v.push(a=mul(a,g));}return v;}
 assert(power(w.W.length));assert.equal(w.bridge.length,w.W.length+1);assert.equal(w.bridge[0],w.W[w.start]);
 const C=walk([w.W[0],0,0],[...w.W.slice(1),w.W[0]]);assert.deepEqual(C.pop(),C[0]);
 const P=walk(C[w.start],w.bridge.slice(1)),h=mul(P.at(-1),inv(C[w.end])),Y=C.map(a=>mul(h,a));assert.deepEqual(Y[w.end],P.at(-1));
 const all=[...C,...P.slice(1,-1),...Y];assert.equal(new Set(all.map(a=>a.join(","))).size,all.length);
 const bad=new Set();for(let i=0;i<all.length;i++)for(let j=0;j<i;j++)if(all[i][0]===all[j][0]&&all[i][2]===all[j][2])for(const p of factors(all[i][1]-all[j][1]))if(p!==2)bad.add(p);
 return bad;
}
const atlas=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),rules=new Map();let locals=0;
for(const r of atlas){
 const k=[r.type,r.t,r.swap].join(":");assert(!rules.has(k));assert(r.charts.length);
 let bad=null;for(const w of r.charts){const v=chart(r,w);locals++;bad=bad===null?v:new Set([...bad].filter(p=>v.has(p)));}
 assert.deepEqual([...bad].sort((a,b)=>a-b),r.remains);rules.set(k,bad);
}
for(const n of Object.keys(exact))for(const t of [0,1])for(const s of [false,true])assert(rules.has([n,t,s].join(":")));
const primes=[3,5,7,11];
for(const p of rules.values())for(const q of p)assert(primes.includes(q));
function uncovered(p,R){
 const offset=g=>g>>1,angle=g=>g&1,mod=x=>(x%p+p)%p,
 same=(a,b)=>mod((angle(a)?offset(b):0)-(angle(b)?offset(a):0))===0;
 const first=R.find(angle);if(first!==1)return false;
 const w=R.find(g=>!same(g,first));if(w===undefined||offset(w)!==1)return false;
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(!same(R[i],R[j])){
  const d=j-i, type=d===3?"barbell2":d===1?"ladder":R[i+1]===0?"strip3":null;
  if(type){
   const swap=angle(R[i])===0,t=angle(R[swap?i:j]);
   if(!rules.get([type,t,swap].join(":")).has(p))return false;
  }
 }
 return true;
}
function finite(p,z){
 const F=(v,x,s)=>(v*p+x)*2+s,M=x=>(x%p+p)%p,N=20*p,adj=new Map();
 for(let x=0;x<p;x++)for(let s=0;s<2;s++)for(const [u,v,k] of base){
  const g=k<0?0:z.R[k],y=M(x+sign(s)*(g>>1)),a=F(u,x,s),b=F(v,y,s^(g%2));
  adj.set(a*N+b,k+2);adj.set(b*N+a,-k-2);
 }
 const {x,y,P,e}=z.found;
 assert(power(x.length)&&power(y.length)&&power(x.length+y.length+2*(P.length-1)));
 const all=[...x,...y,...P.slice(1,-1)];assert(all.every(i=>Number.isInteger(i)&&i>=0&&i<N));assert.equal(new Set(all).size,all.length);
 assert(x.includes(P[0]));assert(y.includes(P.at(-1)));
 for(let i=1;i<P.length;i++)assert(adj.has(P[i-1]*N+P[i]));
 function raw(w){const v=[0,0,0,0];for(let i=0;i<w.length;i++){const k=adj.get(w[i]*N+w[(i+1)%w.length]);assert(k!==undefined);if(Math.abs(k)>1)v[Math.abs(k)-2]+=Math.sign(k);}return v;}
 const a=raw(x),b=raw(y);assert.deepEqual([a,b],e);for(let i=0;i<4;i++)for(let j=0;j<i;j++)assert.equal(a[i]*b[j],a[j]*b[i]);
}
const packets=process.argv.slice(3).flatMap(path=>JSON.parse(fs.readFileSync(path,"utf8"))),seen=new Set();
for(const {p,row:z} of packets){assert(primes.includes(p));assert(uncovered(p,z.R));const k=p+":"+z.R.join(",");assert(!seen.has(k));seen.add(k);finite(p,z);}
let n=0;const counts={};
for(const p of primes){let count=0;
 for(let a=0;a<2*p;a++)for(let b=0;b<2*p;b++)for(let c=0;c<2*p;c++)for(let d=0;d<2*p;d++)if(uncovered(p,[a,b,c,d])){assert(seen.has(p+":"+[a,b,c,d].join(",")));count++;}
 n+=count;counts[p]=count;
}
assert.equal(n,seen.size);
console.log(JSON.stringify({localTemplates:atlas.length,localCharts:locals,finite:counts,totalFinite:n}));
