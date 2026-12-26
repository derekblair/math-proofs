'use strict';
const must=x=>{if(!x)throw Error('mismatch')};
function balanced(n,m){const q=Math.floor(2*m/n),r=2*m%n;return n*q*q+r*(2*q+1)}
let graphs=0,feasible=0;
for(let n=1;n<=6;n++){
 const es=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)es.push([i,j]);
 for(let g=0;g<2**es.length;g++){
  const a=Array.from({length:n},()=>Array(n).fill(0));
  let m=0;es.forEach(([i,j],k)=>{if(g>>k&1){a[i][j]=a[j][i]=1;m++}});
  let p=true,old=true;
  for(const [i,j] of es){
   let b=a[i][j];for(let k=0;k<n;k++)b+=a[i][k]*a[j][k];
   if(b>1)p=false;
   for(let k=j+1;k<n;k++){
    if(a[i][j]*a[i][k]*a[j][k])old=false;
    for(let l=k+1;l<n;l++)if(a[i][j]*a[j][k]*a[k][l]*a[l][i]||a[i][j]*a[j][l]*a[l][k]*a[k][i]||a[i][k]*a[k][j]*a[j][l]*a[l][i])old=false;
   }
  }
  must(p===old);if(p){const sm=a.map(r=>r.reduce((x,y)=>x+y,0)**2).reduce((x,y)=>x+y,0);must(sm<=n*(n-1)&&balanced(n,m)<=sm);feasible++}graphs++;
 }
}
const rows=[[45,145,148],[46,150,153],[47,156,159],[48,162,164],[49,168,169]];
for(const [n,m,e] of rows)must(m<e&&balanced(n,e)<=n*(n-1)&&balanced(n,e+1)>n*(n-1));
console.log(JSON.stringify({graphs,feasible,rows}));
