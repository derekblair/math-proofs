"use strict";
const assert=require("node:assert/strict"), fs=require("node:fs");
const E={
  ladder:[[0,1,-1],[1,2,-1],[0,3,-1],[1,4,-1],[2,5,-1],[3,4,0],[4,5,1]],
  barbell1:[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,4,-1]],
  barbell2:[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,8,-1],[4,8,-1]]
};
const data=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
assert.deepEqual(data.map(r=>r.name).sort(),Object.keys(E).sort());
const id=()=>new Map([["",1n]]);
function mul(A,B){
 const C=new Map();
 for(const [a,x] of A)for(const [b,y] of B)if(a.length+b.length<=5){
   C.set(a+b,(C.get(a+b)??0n)+x*y);
 }
 return new Map([...C].filter(([,x])=>x!==0n));
}
const gen=(e)=>{const a=Math.abs(e)===1?"x":"y",s=id();for(let i=1;i<=(e<0?5:1);i++)s.set(a.repeat(i),e<0&&i%2?-1n:1n);return s;};
const val=(T,w)=>T.get(w)??0n;
const inverse=A=>A.slice().reverse().map(x=>-x);
function cyclicReduce(A){
 const B=[];
 for(const x of A){if(B.at(-1)===-x)B.pop();else B.push(x);}
 while(B.length>1&&B[0]===-B.at(-1)){B.shift();B.pop();}
 return B;
}
for(const {name,a,b,A,W,L,cap} of data){
 assert.equal(W.length,L);assert(L===64||L===128);
 assert.deepEqual(A,cyclicReduce(a.concat(b,inverse(a),inverse(b))));
 for(const C of [a,b]){
   const sums=[0,0];
   C.forEach(e=>sums[Math.abs(e)-1]+=Math.sign(e));assert.deepEqual(sums,[0,0]);
 }
 let P=id();const prefix=[], word=[], visited=new Set();
 for(let i=0;i<L;i++){
   const u=W[i],v=W[(i+1)%L], e=E[name].find(([a,b])=>a===u&&b===v||a===v&&b===u);
   assert(e);const q=[u,...["x","y","yx"].map(k=>Number(val(P,k)))];
   const k=q.join(",");assert(!visited.has(k));visited.add(k);prefix.push(q);
   if(e[2]>=0){const g=(e[2]+1)*(e[0]===u?1:-1);word.push(g);P=mul(P,gen(g));}
 }
 assert.deepEqual(word,A);
 assert.equal(val(P,""),1n);
 for(const [s,c] of P)if(s)assert.equal(s.length,5);
 assert(P.size>1);
 const bounds=[0,0,0];let comparisons=0;
 for(let i=0;i<L;i++)for(let j=0;j<i;j++)if(prefix[i][0]===prefix[j][0]){
   comparisons++;for(let d=1;d<=3;d++) bounds[d-1]=Math.max(bounds[d-1],Math.abs(prefix[i][d]-prefix[j][d]));
 }
 assert.deepEqual(bounds,cap);assert(bounds.every(x=>x<5));
 console.log(JSON.stringify({name,L,bounds,comparisons,firstNonzeroWeight:5}));
}
