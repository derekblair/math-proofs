'use strict';
const assert=require('node:assert/strict');
function exact(P,order,H,signed,balanced,tripleCounts) {
 const n=P.length, N0=H[0]-signed[0], M=Math.max(...signed.map(Math.abs));
 const closure=P.every((s,i)=>P.every((t,j)=>!(s>>j&1)||!(t&~s)));
 assert(closure);
 const c=Array.from({length:n},()=>Array(n).fill(0)),h=Array(n).fill(0),a=Array.from({length:n},(_,i)=>i);
 let N=0;
 // Brute all permutations, deliberately independent of the ideal-DP search.
 function perm(i){
  if(i===n){const r=Array(n);a.forEach((v,k)=>r[v]=k);
   if(P.some((s,u)=>r.some((v,j)=>(s>>j&1)&&v>r[u])))return;
   N++; for(let u=0;u<n;u++){h[u]+=r[u]+1;for(let v=0;v<n;v++)if(r[u]<r[v])c[u][v]++;}
   return;
  }
  for(let k=i;k<n;k++){[a[i],a[k]]=[a[k],a[i]];perm(i+1);[a[i],a[k]]=[a[k],a[i]];}
 }perm(0);
 assert(N===N0);
 assert.deepEqual(order.map(i=>h[i]),H);
 assert.deepEqual(H.map((v,i)=>v-(i+1)*N),signed);
 const seen=[0], add=new Set(seen);
 for(let t=0;t<seen.length;t++)for(let v=0;v<n;v++)
  if(v!==seen[t]&&!add.has(v)&&!(P[v]>>seen[t]&1)&&!(P[seen[t]]>>v&1)){seen.push(v);add.add(v);}
 assert.equal(seen.length,n);
 const all=[],maxBft=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  const x=order[i],y=order[j],p=c[y][x];
  assert(2*p<N); if(3*p>=N)all.push([x,y,p]);
  for(let k=j+1;k<n;k++)if(H[k]-H[i]<=2*N&&(Math.abs(signed[i])===M||Math.abs(signed[k])===M)){
   const z=order[k],r=[p,c[z][x],c[z][y]];
   if(r.some(v=>v!==0))maxBft.push([x,y,z,r]);
  }
 }
 assert.deepEqual(all,balanced);
 if(tripleCounts)assert.deepEqual(maxBft,tripleCounts);
 console.log({N,c,order,H,signed,M,all,maxBft});
}
exact([0,0,1,5,15,3],[0,1,2,3,5,4],[17,29,36,55,62,74],[4,3,-3,3,-3,-4],[[1,2,5],[3,5,5]]);
exact([0,1,0,1,13,5,11,63],[0,2,3,1,5,4,6,7],[160,282,405,474,633,702,825,947],[37,36,36,-18,18,-36,-36,-37],[[3,1,49],[5,4,49]],[[0,2,3,[37,0,38]],[4,6,7,[38,0,37]]]);