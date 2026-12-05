const result = (() => {

let rows=0, halfEdgeChecks=0, densityTight=0
for(let k=4;k<=300;k++){
 const n=2*k-1
 for(let l=1;l<=n;l++){
  const q=n-l
  const base=l*(2*n-1+Math.max(0,l-2))
  const def2=q>=k+1?l*(n+2*q-1):n*(n-1)
  if(l<=2){
   const loss=l===1?2:2
   if(2*(base-loss)+def2>2*l*(7*(k-1)-1))throw Error("two-light cases")
  }else{
   for(let a=0;a<=l;a++){
    const loss=(l-a)*Math.min(l-2,n-4)+a*(a-1)/2
    const extra=l===3&&loss===2?1:0
    if(2*(base-loss-extra)+def2>2*l*(7*(k-1)-1))throw Error("large cases")
    rows++
   }
  }
 }
}
for(let n=1;n<=6;n++){
 const e=[]
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)e.push([i,j])
 for(let m=0;m<(1<<e.length);m++){
  const adj=Array(n).fill(0);let count=0
  for(let i=0;i<e.length;i++)if(m>>i&1){
   const [u,v]=e[i];adj[u]|=1<<v;adj[v]|=1<<u;count++
  }
  function path(u,seen,len){
   if(len===5)return true
   for(let v=0;v<n;v++)if((adj[u]>>v&1)&&!(seen>>v&1)&&path(v,seen|(1<<v),len+1))return true
   return false
  }
  if(adj.some((_,i)=>path(i,1<<i,1)))continue
  if(2*count>3*n)throw Error("density")
  halfEdgeChecks++
  if(2*count===3*n){
   if(adj.some((neighbors,i)=>{
    const part=neighbors|(1<<i)
    return e.some(([u,v])=>((part>>u&1)&&(part>>v&1))&&!(adj[u]>>v&1))
   }))throw Error("equality")
   densityTight++
  }
 }
}
return {rows,halfEdgeChecks,densityTight}

})();
console.log(JSON.stringify(result));
