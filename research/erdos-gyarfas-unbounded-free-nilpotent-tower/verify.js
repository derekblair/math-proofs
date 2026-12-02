"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const {scale,arms}=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const E=[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]];
const id=()=>new Map([["",1n]]);
function times(A,B){const C=new Map();for(const [x,a] of A)for(const [y,b] of B)if(x.length+y.length<=3)C.set(x+y,(C.get(x+y)??0n)+a*b);return new Map([...C].filter(([,a])=>a));}
function gen(e){const R=id(),s=Math.abs(e)===1?"x":"y";if(e)for(let i=1;i<=(e<0?3:1);i++)R.set(s.repeat(i),e<0&&i%2?-1n:1n);return R;}
const mons=["x","y","xx","xy","yx","yy"];
const value=(P,x)=>P.get(x)??0n;
const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){const c=a%b;a=b;b=c;}return a;};
const interior=new Set(), states=[], n3=[], ends=[];
assert.equal(scale,16);assert.equal(arms.length,3);
arms.forEach((W,j)=>{
 const n=W.length-1;assert.equal(n,scale*(j===0?1:3));assert.equal(W[0],1);assert.equal(W[n],1);
 let P=id();
 for(let i=0;i<=n;i++){
   const q=mons.map(s=>value(P,s)),k=W[i]+"|"+q.join(",");
   if(i===0||i===n){ends.push(k);if(j===0)states.push([W[i],q]);}
   else {assert(!interior.has(k));interior.add(k);states.push([W[i],q]);}
   if(i<n){
    const e=E.find(([a,b])=>a===W[i]&&b===W[i+1]||a===W[i+1]&&b===W[i]);
    assert(e);P=times(P,gen(e[2]*(e[0]===W[i]?1:-1)));
   }
 }
 n3.push(["xxy","xyy"].map(s=>value(P,s)));
});
assert(ends[0]!==ends[1]);for(let i=0;i<ends.length;i++){assert.equal(ends[i],ends[i%2]);assert(!interior.has(ends[i]));}
assert.equal(new Set(arms.map(W=>W[1])).size,3);assert.equal(new Set(arms.map(W=>W.at(-2))).size,3);
const [x,y]=n3[1].map((a,i)=>a-n3[0][i]),[u,v]=n3[2].map((a,i)=>a-n3[0][i]);
const det=x*v-y*u;assert.equal(det,-8n);
let checks=0;const bad=new Set(),moduli=new Set();
for(let i=0;i<states.length;i++)for(let j=0;j<i;j++)if(states[i][0]===states[j][0]){
 checks++;let m=0n;for(let k=0;k<mons.length;k++)m=gcd(m,states[i][1][k]-states[j][1][k]);assert(m>0n);
 for(let d=2n;d<=m;d++)if(m%d===0n)moduli.add(Number(d));
 for(let p=2n;p<=m;p++)if(m%p===0n){bad.add(Number(p));while(m%p===0n)m/=p;}
}
console.log(JSON.stringify({scale,vertices:states.length,endpoints:ends.slice(0,2),differences:[[x,y],[u,v]].map(z=>z.map(Number)),det:Number(det),checks,badPrimes:[...bad].sort((a,b)=>a-b),badModuli:[...moduli].sort((a,b)=>a-b)}));
