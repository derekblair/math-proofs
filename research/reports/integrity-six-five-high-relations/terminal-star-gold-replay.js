"use strict";
const assert=(b,s)=>{if(!b)throw Error(s);};
const check=c=>{const [a,b,d,e]=c;return Math.max(a+b+Math.max(a,b),d+e+Math.max(d,e))<=a+b+d+e;};
function slots(k,x,num,den,i,j){
 const c=[0,0,0,0];
 for(let h=0;h<=k;h++){
  const on = x==="center" ? h===k : h<k;
  c[2*+(h<i)+ +(h<j)]+=den+num*+on;
 }
 return c;
}
let stars=0, inequalities=0, cells=0;
for (let k=2;k<=1024;k++) for(const x of ["center","leaf"]){
 let i,j;
 if(x==="center"&&k===2||x==="leaf"&&k===3){i=2;j=1;}
 else {
  const low=x==="center"?1:.5, high=x==="center"?2:1;
  i=Math.floor((k+low)/2);
  j=Math.max(i+1,Math.ceil(k+high-i));
 }
 assert(i>=1&&i<=k&&j>=1&&j<=k&&i!==j,"threshold bounds");
 for(const [num,den] of [[0,1],[1,1],[2,3],[17,29]]){
  const c=slots(k,x,num,den,i,j);assert(check(c),"counterexample to terminal star");
  cells+=k+1;inequalities++;
 }
 stars++;
}
for(let W=1;W<=64;W++)for(let Z=0;Z<=W;Z++)assert(check([W,Z,W,0]),"terminal pair and bridge");
const expected=[[1,2,2,1],[1,3,2,2],[1,2,3,2],[1,3,3,4]];
const p=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
for(let s=0;s<=1;s++)for(let t=0;t<=1;t++){
 const c=[0,0,0,0];
 for(const o of p){
  const pos=v=>o.indexOf(v);
  c[2*+(pos(0)<pos(1))+ +(pos(1)<pos(2))]+=(1+s*+(o[0]===0))*(1+t*+(o[2]===2));
 }
 assert(c.join()===expected[2*s+t].join()&&check(c),"antichain corner");
}
console.log(JSON.stringify({stars,inequalities,cells,terminalPairTests:2144,antichainCorners:4}));
