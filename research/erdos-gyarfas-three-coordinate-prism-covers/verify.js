"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const literal=JSON.parse(fs.readFileSync(process.argv[2]??"heisenberg-fixture.json","utf8"));
const {p,block16,extra}=literal,block17=[...block16,extra], N=17;
assert.equal(block16.length,16);
for(let d=2;d*d<=p;d++)assert.notEqual(p%d,0);
const I=n=>Array.from({length:n},(_,i)=>i), mod=x=>(x%p+p)%p;
const witness=[1,2,5,4,3,0,1,4,3,0,1,2,5,4,1,0,3,4,5,2,1,4,5,2,1,0,3,4,5,2,1,4,3,0,1,4,5,2,1,4,3,0,1,2,5,4,1,0,3,4,1,0,3,4,1,0,3,4,1,2,5,4,3,0];
function rows(n,colors,bch){
 const R=I(2*n).map(()=>[]);
 function connect(u,v,a,b,c){
  if(bch){const w=mod(2*c-a*b);R[u].push([v,a,b,w]);R[v].push([u,mod(-a),mod(-b),mod(-w)]);}
  else{R[u].push([v,a,b,c]);R[v].push([u,mod(-a),mod(-b),mod(a*b-c)]);}
 }
 for(let i=0;i<n;i++)connect(i,n+i,0,0,0);
 for(let i=0;i+1<n;i++){connect(i,i+1,0,0,0);connect(n+i,n+i+1,...colors[i]);}
 return R;
}
const enc=(v,x,y,z)=>((v*p+x)*p+y)*p+z;
function literalCycle(W,R,bch){
 const seen=new Set();let x=0,y=0,z=0;
 for(let k=0;k<W.length;k++){
  const u=W[k],v=W[(k+1)%W.length], e=R[u].find(e=>e[0]===v);
  assert(e);const h=enc(u,x,y,z);if(seen.has(h))return false;seen.add(h);
  const [,a,b,c]=e;z=mod(z+c+x*b-(bch?y*a:0));x=mod(x+a);y=mod(y+b);
 }
 return !(x||y||z);
}
// Direct exact lift; meet at one lifted midpoint and check interiors.
function direct(R,s,L){
 let half=0,meet=0;
 const start=enc(s,0,0,0), S=new Set([start]),P=[start],D=new Map();
 (function run(v,k,x,y,z){
  if(!k){
   half++;
   const e=P.at(-1), B=D.get(e)??[];
   for(const a of B){meet++;assert(a.some(w=>S.has(w)),"literal direct short cycle");}
   if(!B.length)D.set(e,B);B.push(P.slice(1,-1));return;
  }
  for(const [u,a,b,c] of R[v]){
   const u1=(x+a)%p,u2=(y+b)%p,u3=(z+c+x*b)%p,g=enc(u,u1,u2,u3);
   if(S.has(g))continue;
   S.add(g);P.push(g);run(u,k-1,u1,u2,u3);P.pop();S.delete(g);
  }
 })(s,L/2,0,0,0);
 return {half,meet};
}
// Independent anti-symmetric multiplication and nonbacktracking enumeration.
function separate(R,s,L){
 let half=0,meet=0;
 const P=[s],D=new Map();
 (function run(v,prev,k,x,y,z){
  if(!k){
   half++;
   const e=enc(v,x,y,z),B=D.get(e)??[];
   for(const a of B){meet++;assert(!literalCycle(P.concat(a.slice(1,-1).reverse()),R,true),"literal independent short cycle");}
   if(!B.length)D.set(e,B);B.push(P.slice());return;
  }
  for(const [u,a,b,c] of R[v])if(u!==prev){
   P.push(u);run(u,v,k-1,(x+a)%p,(y+b)%p,mod(z+c+x*b-y*a));P.pop();
  }
 })(s,-1,L/2,0,0,0);
 return {half,meet};
}
const result={prismBlocks:2,windows:0,negativeChecks:0,witnessChecks:0,directHalf:0,directPairs:0,independentHalf:0,independentPairs:0};
for(const B of [block16,block17]){
 for(let i=0;i<B.length;i++){
  const labels=I(16).map(d=>B[(i+d)%B.length]);
  const [a,b]=labels;assert.notEqual(mod(a[0]*b[1]-a[1]*b[0]),0);
  for(const alt of [false,true]){
   assert(literalCycle(witness,rows(3,[a,b],alt),alt));result.witnessChecks++;
  }
  result.windows++;
  const R=rows(N,labels,false), T=rows(N,labels,true);
  for(const L of [4,8,16,32])for(const root of [0,N]){
   const a=direct(R,root,L),b=separate(T,root,L);
   result.negativeChecks++;
   result.directHalf+=a.half;result.directPairs+=a.meet;
   result.independentHalf+=b.half;result.independentPairs+=b.meet;
  }
 }
}
console.log(JSON.stringify(result));
