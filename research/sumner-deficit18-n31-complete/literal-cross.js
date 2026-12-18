"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
function read(A,v,p){
 const C=A[v].filter(([w])=>w!==p).map(([w,sgn])=>({sgn,...read(A,w,v)}));
 const b=1+C.reduce((n,c)=>n+c.b,0), l=C.reduce((n,c)=>n+c.l,0)||1;
 const L=l+Number(C.length===1);let q=b;
 if(b>2){
  const cap=(b===16&&L<14)?31:2*b-2;
  if(L===2)q=b+Number([3,5,7].includes(b));
  else if(L===3&&b>=5)q=b+1;
  else q=Math.min(cap,Math.trunc((3*(b+L)-4)/2));
 }
 return {C,b,l,s:q-b};
}
function fits(J){
 let unused=J.reduce((x,z)=>x+z.b,0);
 for(const z of J.slice().sort((a,b)=>(2*b.s-b.i)-(2*a.s-a.i))){
  unused-=z.b;if(2*z.s-z.i>2*unused)return false;
 }
 return true;
}
function arm(T,i,O){
 const J=T.C.filter(z=>z.sgn===1).map(z=>({...z,i}));
 if(fits([...O,...J]))return true;
 return J.some((u,j)=>arm(u,i+1,[...O,...J.filter((_,k)=>j!==k)]));
}
const D=new Set();
for(const row of fs.readFileSync(process.argv[2],"utf8").trimEnd().split("\n")){
 const {A,key,k}=JSON.parse(row), t=read(A,0,-1), P=t.C.filter(u=>u.sgn===1);
 assert.deepEqual(P.map(u=>u.b).sort((a,b)=>a-b),[1,...k.split("+").map(Number)].sort((a,b)=>a-b));assert.equal(t.b,31);
 assert.ok(!D.has(key));D.add(key);
 assert.equal(t.C.filter(u=>u.sgn===-1&&u.b===1).length,13);
 assert.ok(!fits(P.map(u=>({...u,i:0}))));
 assert.ok(!P.some((u,i)=>arm(u,1,P.filter((_,j)=>j!==i).map(v=>({...v,i:0})))));
}
assert.equal(D.size,Number(process.argv[3]||2731));
console.log("All "+D.size+" distinct literals independently fail the pinned direct arm predicate.");
