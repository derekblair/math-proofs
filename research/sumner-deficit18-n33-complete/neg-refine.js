"use strict";
// Worst valid queue bound from mass/attached-leaf information alone.
const M=15,spec=[];
function leafCap(n,l){
 if(n<=2)return n;
 if(l===2)return n+Number([3,5,7].includes(n));
 let u=Math.min(2*n-2,Math.ceil(1.5*(n+l)-2),Math.ceil((9*n-5*l-9)/2));
 if(l===3&&n>=5)u=Math.min(u,n+1);
 return u;
}
for(let b=1;b<=M;b++)for(let l=1;l<=Math.max(1,b-1);l++){
 let u=b;
 if(b>=2){
  const x=[];
  if(l>=2)x.push(leafCap(b,l)); // root has at least two children.
  if(l<=Math.max(1,b-2))x.push(leafCap(b,l+1)); // root has one child.
  if(!x.length)throw Error('root degree bucket');
  u=Math.max(...x);
 }
 spec.push([b,l,u-b]);
}
const table=Array.from({length:M+1},()=>Array(M+1).fill(-1));
table[0][0]=0;
for(let s=0;s<=M;s++){
 const F=Array.from({length:M+1},()=>Array(M+1).fill(-1));F[0][0]=0;
 for(let m=1;m<=M;m++)for(let b=1;b<=m;b++){
  for(const [bb,l,d] of spec)if(bb===b){
   for(let q=0;q+l<=m;q++)if(F[m-b][q]>=0)
    F[m][q+l]=Math.max(F[m][q+l],F[m-b][q]+(d>=s?b:0));
  }
 }
 for(let m=1;m<=M;m++)for(let l=1;l<=m;l++)if(F[m][l]>0)
  table[m][l]=Math.max(table[m][l],F[m][l]+s-m);
}
for(let m=1;m<=M;m++)for(let l=1;l<=m;l++)
 if(table[m][l]<0||table[m][l]>Math.max(0,m-2))throw Error('forest queue envelope');
module.exports=(m,l)=>{const z=table[m]?.[l];if(z===undefined||z<0)throw Error('bad negative aggregate');return z;};
