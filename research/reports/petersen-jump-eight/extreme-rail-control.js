"use strict";
const fs=require("node:fs"),path=require("node:path");
const transfer=fs.readFileSync(path.join(__dirname,"transfer-pinned.js"),"utf8").split("function gadget")[0];
const {start,next}=new Function(transfer+"\nreturn {start,next};")();
let total=0;
for(let k=3;k<=19;k+=2){
 const shift=k+1,r=(k+1)/2;
 const mask=Array.from({length:r},(_,j)=>1<<(2*j)).reduce((x,y)=>x|y,0);
 let M=start(k,mask,0);
 for(let depth=1;depth<=4*(k+1);depth++){
  const opts=next(M,k);if(opts.length!==1)throw Error("not forced: "+[k,depth,opts.length]);M=opts[0];
  const q=depth>>1;
  for(let j=0;j<r;j++){
   const h=(j-(q%r)+r)%r;
   const prediction=depth%2?(h===0?k:2*h-1):2*h;
   const left=shift+2*j;
   if(M[left]!==prediction||M[prediction]!==left)throw Error("wrong rail: "+[k,depth,j]);
   total++;
  }
 }
}
if(total!==3072)throw Error("wrong control count");
console.log({oddJumps:[3,19],fourPeriodsEach:true,railChecks:total});
