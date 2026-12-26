const assert=require("node:assert/strict");
const C=(n,k)=>{let out=1n;for(let i=1n;i<=BigInt(k);i++)out=out*BigInt(n-k+Number(i))/i;return out;};
for(let a=1;a<=50;a++)for(let d=1;d<=50;d++){
 let q=0n;for(let h=0;h<=d;h++)q+=(1n<<BigInt(h))*C(a+h-1,h);assert(q>1n);
}
const n=8,V=Array.from({length:n},(_,i)=>i),blocks=V.map(a=>V.map(b=>{
 const s=a^b;return V.filter(x=>(x&~s)===(a&~s)).map(x=>[x,x^s]);
}));
let recover=0,units=0;
const f=(k,a,b)=>(201*k+17*a+23*b+7*a*b)%17-8;
const M=(a,b,c,d)=>f(1,a,c)*f(2,a,d)*f(3,b,c)*f(4,b,d);
for(const a of V)for(const b of V)for(const c of V)for(const d of V){
 let q=0;for(const [i,j] of blocks[a][b])for(const [k,l] of blocks[c][d])q+=(i===a&&k===c?1:0)*M(i,j,k,l);
 assert.equal(q+0,M(a,b,c,d)+0);recover++;
 const u=V.slice(0,3);if(a>=3||b>=3||c>=3||d>=3)continue;
 let nonzero=0;for(const i of u)for(const j of u)for(const k of u)for(const l of u){
  let w=Number(i===a&&k===c)*Number(j===b&&l===d);if(w){nonzero++;assert.deepEqual([i,j,k,l],[a,b,c,d]);}
 }assert.equal(nonzero,1);units++;
}
console.log(JSON.stringify({parityTailChecks:2500,coordinateRecoveries:recover,oneHotSpanningWitnesses:units}));
