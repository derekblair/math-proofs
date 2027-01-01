'use strict';
const a=require('node:assert/strict');
const T=[161,151,139,128,117];
const f=[12,7,2,0,0];
const w=[];
for(let d=6;d<=10;d++){
 a.equal(d*d+T[d-6],8*d+137+f[d-6]);
 w.push(10*d+T[d-6]);
}
a.deepEqual(w,[221,221,219,218,217]);
for(let p=6;p<=10;p++)for(let q=6;q<=10;q++)if(p+q<=14)
 a.equal(f[p-6]+f[q-6],14+5*(14-p-q));
let valid209=0,max6=0;
for(let n6=0;n6<=47;n6++)for(let n7=0;n7<=47-n6;n7++)for(let n8=0;n8<=47-n6-n7;n8++){
 const n10=3*n6+2*n7+n8-5, n9=47-n6-n7-n8-n10;
 if(n10<0||n9<0)continue;
 const arr=[n6,n7,n8,n9,n10];
 a.equal(arr.reduce((s,v,i)=>s+v*(i+6),0),418);
 if(arr.reduce((s,v,i)=>s+v*((i+6)**2+T[i]),0)>209*47)continue;
 a(12*n6+7*n7+2*n8<=40);
 valid209++;max6=Math.max(max6,n6);
}
a.equal(valid209,119);a.equal(max6,3);
for(let k=16;k<=47;k++)for(let h=0;h<=2*k;h++)
 a(14*k+5*h>31*Math.floor((940-6*k-h)/2)-12878);
let tight=[];
for(let E=418;E<=425;E++)for(let H=0;H<=30;H++){
 const B=850-2*E-H;
 if(B<0||210+5*H>31*E-12878)continue;
 a(E>=423);a(434-E>6+850-2*E);
 if(64<=60+B)tight.push([E,H,B]);
}
a.deepEqual(tight,[[423,0,4]]);
a(8+(4-2)<434-423);
a(10+1<435-423);
for(let mm=0;mm<=423;mm++)if(218-mm<=6)a(mm>=212);
for(let m=0;m<=211;m++)a(2230-10*m>31*m-6439);
const edges=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
let fourCycles=0,noIndependentTriple=0;
for(let mask=0;mask<64;mask++){
 const g=Array.from({length:4},()=>Array(4).fill(0));
 for(const [k,[i,j]] of edges.entries())g[i][j]=g[j][i]=(mask>>k)&1;
 let tf=true,alpha2=true;
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++){
   if(g[i][j]&&g[j][k]&&g[i][k])tf=false;
   if(!g[i][j]&&!g[j][k]&&!g[i][k])alpha2=false;
 }
 if(!tf)continue;
 const ds=g.map(r=>r.reduce((s,x)=>s+x,0));
 if(Math.min(...ds)>=2){a(ds.every(d=>d===2));fourCycles++;}
 if(alpha2){
  a([[0,1,2,3],[0,2,1,3],[0,3,1,2]].some(([i,j,k,l])=>!g[i][j]&&!g[k][l]));
  noIndependentTriple++;
 }
}
a.equal(fourCycles,3);a.equal(noIndependentTriple,18);
console.log(JSON.stringify({T,phi:f,neighborhood:w,valid209,max6,tight,fourCycles,noIndependentTriple}));
console.log('R47-FIFTEEN-SCALARS-PASS');
