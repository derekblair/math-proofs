"use strict";
const {decide}=require("./decide.js");
const power=n=>n>0n&&(n&(n-1n))===0n;
let checked=0;
for(let mask=0;mask<1024;mask++){
  const S=Array.from({length:10},(_,i)=>BigInt(i+1)).filter((_,i)=>mask&(1<<i));
  const r=decide(S);
  if(!r||!S.length)continue;
  if(r.t<3n||r.j<0n||r.j>r.t)throw Error("invalid parameters");
  let X=new Set([0n]);
  for(let i=0n;i<r.t;i++)X=new Set([...X].flatMap(x=>S.map(y=>x+y)));
  if([...X].some(x=>power(x+r.j)))throw Error("witness contains a dyadic value");
  checked++;
}
const periodic=decide(Array.from({length:48},(_,i)=>i).filter(i=>i!==1&&i!==46).map(i=>i+46));
if(checked!==260||periodic.method!=="periodic-fringe"||periodic.t!==178481n||periodic.t!==periodic.j||
   periodic.k!==23n||periodic.h!==0n||periodic.e!==-1n||decide([3,4,5,7,8,9])!==null)throw Error("regression");
console.log(JSON.stringify({solver_positive_witnesses:checked,periodic_t:String(periodic.t),wide_obstruction:true}));
