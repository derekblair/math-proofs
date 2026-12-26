"use strict";
const census=()=>{
const data=[];
function census(n,restrictD){
let cand=0,width=0,passes=0,minimal=null,one=null,passing=[];
const pre=[0,0,1,1];
const four=()=>{for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(pre[j]&(1<<i)))for(let k=j+1;k<n;k++)if(!(pre[k]&((1<<i)|(1<<j))))for(let l=k+1;l<n;l++)if(!(pre[l]&((1<<i)|(1<<j)|(1<<k))))return true;return false;};
const ex=()=>{let total=0,num=Array.from({length:n},()=>Array(n).fill(0));function go(mask){if(mask===(1<<n)-1){total++;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)num[seq[i]][seq[j]]++;return;}for(let i=0;i<n;i++)if(!(mask&(1<<i))&&!(pre[i]&~mask)){seq.push(i);go(mask|(1<<i));seq.pop();}}const seq=[];go(0);return {total,num};};
function build(i){if(i===n){cand++;if(four())return;width++;
  let x=ex(), {num:A,total:E}=x; if(3*A[1][0]>=E||3*A[2][1]>=E||3*A[3][1]>=E||3*A[3][2]>=E)return;
  passes++;passing.push([pre.slice(),E,A[1][0],A[2][1],A[3][1],A[3][2]]);if(!one)one=[pre.slice(),E,A[1][0],A[2][1],A[3][1],A[3][2]];
  if(pre.join()==="0,0,1,1,3,7,39")minimal=x;return;
}
for(let m=1;m<1<<i;m++){if(!(m&3))continue;if((m&3)===1&&(restrictD||!(m&12)))continue;let ok=true;for(let j=0;j<i;j++)if((m&(1<<j))&&(pre[j]&~m)){ok=false;break;}if(!ok)continue;pre[i]=m;build(i+1);}pre.length=i;}
build(4);return {n,restrictD,cand,width,passes,passing,one,witness:minimal};}
for(let n=4;n<=7;n++)for(let s of [false,true])data.push(census(n,s));
return data;
};
const rows=census();
const counts=rows.map(r=>r.passes).join(",");
if(counts!=="0,0,0,0,0,0,6,3")throw Error(counts);
console.log(JSON.stringify(rows));
