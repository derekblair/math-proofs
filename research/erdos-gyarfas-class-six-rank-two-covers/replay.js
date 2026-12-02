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
 for(const [a,x] of A)for(const [b,y] of B)if(a.length+b.length<=7){
   C.set(a+b,(C.get(a+b)??0n)+x*y);
 }
 return new Map([...C].filter(([,x])=>x!==0n));
}
const gen=(e)=>{const a=Math.abs(e)===1?"x":"y",s=id();for(let i=1;i<=(e<0?7:1);i++)s.set(a.repeat(i),e<0&&i%2?-1n:1n);return s;};
const val=(T,w)=>T.get(w)??0n;
const inverse=A=>A.slice().reverse().map(x=>-x);
function cyclicReduce(A){
 const B=[];
 for(const x of A){if(B.at(-1)===-x)B.pop();else B.push(x);}
 while(B.length>1&&B[0]===-B.at(-1)){B.shift();B.pop();}
 return B;
}

const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){const c=a%b;a=b;b=c;}return a;};
for(const {name,a,b,A,W,L,class2fails} of data){
 assert.equal(W.length,L);assert(L===128||L===256);
 assert.deepEqual(A,cyclicReduce(a.concat(b,inverse(a),inverse(b))));
 // Cross check that each argument belongs to lower-central weight 3,
 // and that their degree-3 parts are proportional.
 const aa=a.reduce((q,e)=>mul(q,gen(e)),id()), bb=b.reduce((q,e)=>mul(q,gen(e)),id());
 for(const q of [aa,bb])for(const [s,c] of q)if(s.length>0)assert(s.length>=3);
 const keys=new Set([...aa.keys(),...bb.keys()].filter(s=>s.length===3));
 for(const k of keys)for(const j of keys)assert.equal(val(aa,k)*val(bb,j),val(aa,j)*val(bb,k));
 let P=id();const prefix=[],word=[], seen2=new Set(),seen3=new Set(); let collisions2=0;
 const mons=Array.from({length:3},(_,i)=>Array.from({length:2**(i+1)},(_,j)=>j.toString(2).padStart(i+1,"0").replaceAll("0","x").replaceAll("1","y"))).flat();
 for(let i=0;i<L;i++){
   const u=W[i],v=W[(i+1)%L],e=E[name].find(([a,b])=>a===u&&b===v||a===v&&b===u);
   assert(e);
   const q=mons.map(w=>val(P,w)), key2=u+"|"+q.slice(0,6).join(","),key3=u+"|"+q.join(",");
   if(seen2.has(key2))collisions2++;
   seen2.add(key2);assert(!seen3.has(key3));seen3.add(key3);prefix.push([u,q]);
   if(e[2]>=0){const g=(e[2]+1)*(e[0]===u?1:-1);word.push(g);P=mul(P,gen(g));}
 }
 assert.deepEqual(word,A);assert.equal(collisions2,class2fails);
 assert.equal(val(P,""),1n);assert(P.size>1);
 for(const [s] of P)if(s)assert.equal(s.length,7);
 const divisors=new Set();let comparisons=0,max=0n;
 for(let i=0;i<L;i++)for(let j=0;j<i;j++)if(prefix[i][0]===prefix[j][0]){
   comparisons++;let g=0n;
   for(let k=0;k<mons.length;k++){const d=prefix[i][1][k]-prefix[j][1][k];g=gcd(g,d);if(d>max)max=d;if(-d>max)max=-d;}
   assert(g>0n);
   for(let p=2n;p<=g;p++)if(g%p===0n){
     divisors.add(Number(p));while(g%p===0n)g/=p;
   }
 }
 console.log(JSON.stringify({name,L,comparisons,collisions2,largestDifference:Number(max),badPrimes:[...divisors].sort((a,b)=>a-b)}));
}
