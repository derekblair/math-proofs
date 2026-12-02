"use strict";
const assert=require("node:assert/strict"), fs=require("node:fs");
const E={
  ladder:[[0,1,-1],[1,2,-1],[0,3,-1],[1,4,-1],[2,5,-1],[3,4,0],[4,5,1]],
  barbell1:[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,4,-1]],
  barbell2:[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,8,-1],[4,8,-1]]
};
const data=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
assert.deepEqual(data.map(r=>r.name).sort(),["barbell1","barbell2"]);
const id=()=>new Map([["",1n]]);
function mul(A,B){
 const C=new Map();
 for(const [a,x] of A)for(const [b,y] of B)if(a.length+b.length<=3){
   C.set(a+b,(C.get(a+b)??0n)+x*y);
 }
 return new Map([...C].filter(([,x])=>x!==0n));
}
const gen=(e)=>{const a=Math.abs(e)===1?"x":"y",s=id();for(let i=1;i<=(e<0?3:1);i++)s.set(a.repeat(i),e<0&&i%2?-1n:1n);return s;};
const val=(T,w)=>T.get(w)??0n;
const inverse=A=>A.slice().reverse().map(x=>-x);
function cyclicReduce(A){
 const B=[];
 for(const x of A){if(B.at(-1)===-x)B.pop();else B.push(x);}
 while(B.length>1&&B[0]===-B.at(-1)){B.shift();B.pop();}
 return B;
}


const mons=["x","y","xx","xy","yx","yy"];
const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){const c=a%b;a=b;b=c;}return a;};
for(const {name,scale,cycles,bridge} of data){
 const states=[],seen=new Set(),lab=(v,P)=>[v,mons.map(x=>val(P,x))], key=([v,Q])=>v+"|"+Q.join(",");
 const put=(v,P)=>{const q=lab(v,P),k=key(q);assert(!seen.has(k));seen.add(k);states.push(q);};
 function step(a,b,P){
  const e=E[name].find(([x,y])=>x===a&&y===b||x===b&&y===a);
  assert(e);return e[2]<0?P:mul(P,gen((e[2]+1)*(e[0]===a?1:-1)));
 }
 function circuit(W,P){
   const start=key(lab(W[0],P));
   let Q=P, R=id();
   assert.equal(W.length,64);assert([0,4].includes(W[0]));
   for(let i=0;i<W.length;i++){
     if(i>0)put(W[i],Q);
     const j=(i+1)%W.length;
     Q=step(W[i],W[j],Q);R=step(W[i],W[j],R);
   }
   assert.equal(key(lab(W[0],Q)),start);
   assert(mons.every(k=>val(R,k)===0n));
   return ["xxy","xyy"].map(s=>val(R,s));
 }
 assert.equal(scale,16);assert.equal(bridge.length-1,scale*(name==="barbell1"?1:2));
 assert.equal(cycles[0][0],bridge[0]);assert.equal(cycles[1][0],bridge.at(-1));
 let P=id();put(bridge[0],P);
 const a=circuit(cycles[0],P);
 for(let i=1;i<bridge.length;i++){P=step(bridge[i-1],bridge[i],P);put(bridge[i],P);}
 const b=circuit(cycles[1],P);
 const det=a[0]*b[1]-a[1]*b[0];assert(det!==0n);
 let checks=0;const bad=new Set();
 for(let i=0;i<states.length;i++)for(let j=0;j<i;j++)if(states[i][0]===states[j][0]){
   checks++;let m=0n;for(let k=0;k<mons.length;k++)m=gcd(m,states[i][1][k]-states[j][1][k]);assert(m>0n);
   for(let p=2n;p<=m;p++)if(m%p===0n){bad.add(Number(p));while(m%p===0n)m/=p;}
 }
 console.log(JSON.stringify({name,scale,vertices:states.length,signatures:[a,b].map(q=>q.map(Number)),det:Number(det),checks,badPrimes:[...bad].sort((u,v)=>u-v)}));
}
