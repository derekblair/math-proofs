"use strict";
// Node.js. Supply the JSON receipt from sumner-six-path-core-width-seven-control.js.
const fs=require("node:fs");
const assert=require("node:assert/strict");
const rows=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).width7;
const n=21, leaves=n-6;
const counts={plain:0,shortIn:0,crossing:0,split:0};
const byGroup={};
for(const [code,groups] of Object.entries(rows))for(const group of groups){
 const {im,om,remain}=group;
 const active=Array.from({length:12},(_,i)=>i).filter(i=>((i<6?im:om)>>(i%6))&1);
 const accepts=new Set(remain.map(q=>q.join(",")));
 const q=Array(12).fill(0), own={plain:0,shortIn:0,crossing:0,split:0};
 function visit(i,left){
  if(i<active.length){
   for(let a=1;a<=left-(active.length-i-1);a++){q[active[i]]=a;visit(i+1,left-a);}
   return;
  }
  if(left||!accepts.has(q.map(a=>Math.min(a,3)).join(",")))return;
  const x=q[code==="1"?1:2], z=q[6], w=q[10], y=q[11], t=z+w+y;
  let method;
  if(om===33){
   assert(x>=2 && n>=13);
   assert(code==="3" || (z===1 && y>=2));
   method="plain";
  }else if(im===3){
   assert(code==="1" && om===32 && q[0]===1 && x>=2 && y>=2);
   method="shortIn";
  }else{
   assert(om===49 && x>=2 && y>=1 && z>=1 && w>=1);
   const Y=Math.max(y,z), denominator=2*x+t-2*Y+3;
   const h=denominator>0?Math.ceil((x+t+5)*(2*x+1)/denominator):2*n;
   const crossing=h-3+Math.ceil((2*x+t-1)/2)>t+4
     && (code!=="1" || 2*x+t-2*z>=5 || h>=n-x);
   if(crossing)method="crossing";
   else{
    assert(y+w>=x+z+1,JSON.stringify({code,x,y,z,w,h}));
    method="split";
   }
  }
  counts[method]++;own[method]++;
 }
 visit(0,leaves);
 byGroup[[code,im,om].join("/")]=own;
}
assert.deepEqual(counts,{plain:89,shortIn:11,crossing:308,split:44});
console.log(JSON.stringify({counts,byGroup},null,2));
