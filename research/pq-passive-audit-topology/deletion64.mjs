import assert from 'node:assert/strict';
const ALL=(1n<<64n)-1n;
const BS=Array.from({length:64},(_,i)=>1n<<BigInt(i));
const rot=(x,h)=>((x<<h)|(x>>(64n-h)))&ALL;
const expand=x=>x|rot(x,1n)|rot(x,2n)|rot(x,62n)|rot(x,63n)|rot(x,32n);
const counts=[0,0,0,0,0], maxDepth=[0,0,0,0,0];
function dfs(k,last,S,d){
 if(!k){
  const H=ALL^S;
  let a=H&-H, dd=0;
  while(a!==H) {
   const t=expand(a)&H;
   assert(t!==a,'disconnected');
   a=t;dd++;
  }
  counts[d]++;maxDepth[d]=Math.max(maxDepth[d],dd);
  return;
 }
 for(let i=last;i<=64-k;i++)dfs(k-1,i+1,S|BS[i],d);
}
for(let k=0;k<=4;k++)dfs(k,0,0n,k);
assert.deepEqual(counts,[1,64,2016,41664,635376]);
console.log(JSON.stringify({counts,maxDepth,edges:160}));
