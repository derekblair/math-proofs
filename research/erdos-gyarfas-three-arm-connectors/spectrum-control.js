const L=[5,7,7],R=[3,25,57],pow=x=>x>=4&&(x&(x-1))===0;
const U=L.map((x,i)=>x+R[i]);
if(!U.every(pow)||new Set(U).size!==3)throw U;
const paths=[],cyc=[], covered=new Set;
for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
 const k=3-i-j,m=i===0?3:5, rows=[
 [[i,j],L[i]+L[j]],[[3+i,3+j],R[i]+R[j]],
 [[i,k,3+k,3+j],L[i]+U[k]+R[j]],[[3+i,k,3+k,j],R[i]+U[k]+L[j]]];
 for(const [leg,d] of rows){
  if(pow(d+m+1))leg.forEach(x=>covered.add(x));
  for(let a=m;a<=14;a++)if(pow(d+a+2))throw {a,d};
 }
 paths.push(rows.map(z=>z[1]).sort((a,b)=>a-b));
 cyc.push(U[i]+U[j]);
}
if(cyc.some(pow)||covered.size!==6)throw {cyc,covered};
console.log({U,paths,cyc,cover:covered.size});
