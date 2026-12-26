"use strict";
const D=[[0,1,1,0],[0,0,1,1],[0,0,0,1],[1,0,0,0]], S=[1,3], W=3;
function best(A){
 const n=A.length,f=new Uint8Array(1<<n);
 for(let M=1;M<f.length;M++)for(let i=0;i<n;i++)if(M>>i&1){
  const B=M^(1<<i);let z=f[B];
  for(let j=0;j<n;j++)if(B>>j&1)z+=A[j][i];
  f[M]=Math.max(f[M],z);
 }
 return f.at(-1);
}
function id(A){return A.reduce((g,L,i)=>g+L.slice(i+1).reduce((a,b)=>a+b,0),0);}
if(id(D)!==5||best(D)!==id(D))throw Error("not a maximum order");
const rotate=[4,6,0,1,2,3,5]; // positions 0,1,2 are exterior; central starts at 3
const sc=(A,p)=>p.flatMap((v,i)=>p.slice(i+1).map(w=>A[v][w])).reduce((x,y)=>x+y,0);
let eligible=0,solitary=0,min=3,reverseEligible=0,distinct=0;
for(let m=0;m<32768;m++){
 const A=Array.from({length:7},()=>Array(7).fill(0));let b=0;
 for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){
  A[i][j]=i<3?((m>>b++)&1):D[i-3][j-3];A[j][i]=1-A[i][j];
 }
 if(b!==15)throw Error("completion size");
 const n=S.map(p=>[A[0][3+p],A[1][3+p],A[2][3+p]]),u=n[0].filter((x,j)=>x||n[1][j]).length;
 const one=n.every(L=>L[0]+L[1]+L[2]>=1);
 if(one&&u===1)solitary++;
 const diff=sc(A,[0,1,2,3,4,5,6])-sc(A,rotate);
 const agg=n.flat().reduce((a,b)=>a+b,0);
 if(diff!==2*(agg+2)-9)throw Error("literal crossing identity");
 if(best(A)===id(A)){
  eligible++;min=Math.min(min,u);
  if(!one||agg<3)throw Error("aggregate");
  const R=[...A].reverse().map(L=>[...L].reverse().map((b,k)=>k===L.length-1-A.indexOf(L)?0:1-b));
  const Q=S.map(p=>6-3-p);
  const right=Q.flatMap(p=>[R[p][4],R[p][5],R[p][6]]).reduce((x,y)=>x+y,0);
  if(best(R)!==id(R)||right!==agg)throw Error("dual reflection");
  reverseEligible++;
  if(n[0].join('')!==n[1].join(''))distinct++;
 }
}
if(!eligible||!solitary||min!==2)throw Error("no strict gain");
console.log(JSON.stringify({maxCentralScore:id(D),completions:32768,eligible,reverseEligible,
 individualFeasibleButUnionOnlyOne:solitary,medianSmallestUnion:min,distinctFavorableSets:distinct}));
