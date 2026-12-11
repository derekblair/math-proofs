"use strict";
const run=()=>{
let s=654229;let rng=n=>{s^=s<<13;s^=s>>>17;s^=s<<5;return (s>>>0)%n};
const checks={fixtures:0,qBelowThird:0,nonzeroLoss:0,maxSavingsNumerator:0,maxSavingsDenominator:1};
function permutation(pred,visit){function go(mask,arr){if(arr.length===pred.length){visit(arr);return;}for(let i=0;i<pred.length;i++)if(!(mask&(1<<i))&&!(pred[i]&~mask))go(mask|(1<<i),[...arr,i]);}go(0,[]);}
for(let fixture=0;fixture<600;fixture++){
 const n=4+rng(5),pred=Array(n).fill(0),type=Array(n).fill(0);pred[2]=pred[3]=1;type[2]=type[3]=1;let lastC=-1;
 for(let i=4;i<n;i++){
  pred[i]=1+rng(3); type[i]=pred[i];
  if(type[i]===2){if(lastC>=0)pred[i]|=1<<lastC;lastC=i;}
  for(let j=2;j<i;j++)if((type[j]&~type[i])===0&&rng(4)===0)pred[i]|=1<<j;
 }
 let N=0,B=0,L=0;
 const p=new Map(),h=new Map();
 permutation(pred,arr=>{
 let a=arr.filter(i=>i>1),key=a.join(","),isH=arr[0]===0||arr[1]===0; N++; p.set(key,(p.get(key)||0)+1);
 if(isH){B++;h.set(key,(h.get(key)||0)+1);}else L++;
 });
 let exactNum=0,positiveKeys=0;
 for(let [key,pw] of p){let hw=h.get(key)||0,d=pw*B-hw*N;exactNum+=Math.max(d,0);const a=key.split(",").map(Number);const k=a.findIndex(i=>type[i]&1);let K=k>=0?k:a.length;
 if(K>0) positiveKeys++;

 }
 let E=p.size,sum=0;
 for(let key of p.keys()){let a=key.split(",").map(Number),k=a.findIndex(i=>type[i]&1);let K=k>=0?k:a.length;if(K)sum+=Math.max(K*B-2*L,0);}
 if(sum!==exactNum)throw Error(JSON.stringify({fixture,sum,exactNum}));
 if(3*(L+E)<N){checks.qBelowThird++;if(exactNum!==L*(B-2*positiveKeys))throw Error("s05");}
 if(L>0){checks.nonzeroLoss++;let a=L*B-exactNum,b=L*B;if(a*checks.maxSavingsDenominator>checks.maxSavingsNumerator*b){checks.maxSavingsNumerator=a;checks.maxSavingsDenominator=b;}}
 checks.fixtures++;
}return checks;};
console.log(JSON.stringify(run()));
