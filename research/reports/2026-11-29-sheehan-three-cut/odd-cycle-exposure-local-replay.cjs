'use strict';const assert=require('node:assert/strict');let checks=0, endpoints=0;
for(let n=3;n<=15;n+=2){
const f=(1<<n)-1, all=[];
for(let s=0;s<=f;s++){
 let occ=0;for(let i=0;i<n;i++)if(s>>i&1){let a=(1<<i)|(1<<((i+1)%n));if(occ&a){occ=-1;break;}occ|=a;}
 if(occ>=0&&((f^occ)&((f^occ)-1))===0)all.push([s,Math.log2(f^occ)]);
}
assert.equal(all.length,n);
for(let used=0;used<=f;used++){
 const e=Array(n).fill(0);for(const [m,j] of all)if(!(m&used))e[j]++;
 const want=Array(n).fill(0);
 if(!used)want.fill(1);
 else {
  const comp=[];
  for(let i=0;i<n;i++)if(used>>i&1){
   const c=[];let t=(i+1)%n;for(;;){c.push(t);if(used>>t&1)break;t=(t+1)%n;}
   if(c.length%2)comp.push(c);
  }
  if(comp.length===1)for(let i=0;i<comp[0].length;i+=2)want[comp[0][i]]=1;
 }
 assert.deepEqual(e,want);checks++;endpoints+=n;
}
}
console.log(JSON.stringify({checks,endpoints}));