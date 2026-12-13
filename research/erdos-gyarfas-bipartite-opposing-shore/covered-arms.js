const printResult = x => console.log(JSON.stringify(x));
// Pair IDs 0=xy, 1=xz, 2=yz. Each weighted edge represents an internally private path.
const E=[[0,14],[0,90],[1,14],[1,32],[1,46],[2,14],[2,46]];
const m=[3,3,5], pow=n=>n>=4&&(n&(n-1))===0;
const path=[];const cyc=[];const covered=new Set;
for(let j=0;j<3;j++){
 for(let i=0;i<E.length;i++)if(E[i][0]===j)path.push([j,[i]]);
 for(let a=0;a<E.length;a++)for(let b=a+1;b<E.length;b++){
  const ma=E[a][0],mb=E[b][0];
  if(ma===j&&mb===j)cyc.push([a,b]);
  if(ma!==j&&mb!==j&&ma!==mb)path.push([j,[a,b]]);
 }
}
for(let i=0;i<E.length;i++)for(let j=i+1;j<E.length;j++)for(let k=j+1;k<E.length;k++)
 if(new Set([E[i][0],E[j][0],E[k][0]]).size===3)cyc.push([i,j,k]);
const mass=ids=>ids.reduce((a,i)=>a+E[i][1],0);
for(const ids of cyc)if(pow(mass(ids)))throw {ids,k:"cycle"};
for(const [j,ids] of path){
 const d=mass(ids);if(pow(d+m[j]+1))ids.forEach(i=>covered.add(i));
 for(let a=m[j];a<=14;a++)if(pow(d+a+2))throw {j,ids,a,k:"cross"};
}
if(covered.size!==E.length)throw {covered,k:"edge"};
for(let j=0;j<3;j++)if(!path.some(([k,is])=>k===j&&is.length===1&&mass(is)===14))throw j;
if(!path.some(([k,is])=>is.length===1&&mass(is)===32))throw 32;
printResult({E,paths:path.length,cycles:cyc.length,edgeCover:covered.size,
             vertices:3+E.reduce((n,[_,d])=>n+d-1,0)});
