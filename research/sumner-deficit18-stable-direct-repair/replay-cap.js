"use strict";
// Run: node --jitless replay-cap.js [upper-order<=11] (read files only).
const fs=require("node:fs"), path=require("node:path"), crypto=require("node:crypto");
const load=(name,sha)=>{
 const s=fs.readFileSync(path.join(__dirname,name),"utf8");
 if(crypto.createHash("sha256").update(s).digest("hex")!==sha)throw Error("Bad source hash "+name);
 return s;
};
let mask=load("mask-cap.js","e10554fabaa9a0f23c2fe7105bdfe4845bd1a98413cacd8a34ca56e48b4d5f2c"), refineSource=load("refine-cap.js","3205b150da274f174b30df13e92f7b268a5bbbfeaceb1f9b736236a95dd04715");
const once=(s,re,patch)=>{
 const m=[...s.matchAll(re)];
 if(m.length!==1)throw Error("Unexpected patch site "+re);
 return s.replace(re,patch);
};
mask=once(mask,/ if\(n<=2\)return 0;[\s\S]*? return u-n;\n}/g,
 " if(n>=order)throw Error(\"Non-decreasing mask job order\");\n return U[n]-n;\n}");
refineSource=once(refineSource,/ let best=starter\[n\];[\s\S]*? return best;\n}/g,
 " const top=Number(process.argv[2])/2+1;\n if(n===top) return 1000;\n if(n>top||starter[n]===undefined) throw Error(\"Non-decreasing job order\");\n return starter[n];\n}");
const upper=Number(process.argv[2]||11);
if(!Number.isSafeInteger(upper)||upper<3||upper>11)throw Error("Unsupported upper bound");
const expected={
 3:[1,2,0,0,0,0],4:[2,8,0,0,0,0],5:[3,24,0,0,0,0],6:[6,96,0,0,0,0],
 7:[11,352,0,0,0,0],8:[23,1472,16,13,3,12],9:[47,6016,167,111,56,206],
 10:[106,27136,923,605,318,1795],11:[235,120320,5472,3816,1656,8271],
};
for(let n=3;n<=upper;n++){
 const t=2*n-2;
 let rows, model;
 new Function("process","receiver","console",mask)(
   {argv:["node","stdin",String(n),String(t),"2",String(n-1),"--residue"]},
   x=>rows=x,{log:x=>{if(!model)model=JSON.parse(x)}});
 const result=new Function("process","require",refineSource+"\nreturn refine(arguments[2],arguments[3]);")(
   {argv:["node","stdin",String(t)]},undefined,rows,t);
 const skeletons=Object.values(model.result).reduce((s,x)=>s+x.skeletons,0);
 const masks=Object.values(model.result).reduce((s,x)=>s+x.rawReversalMasks,0);
 const key=[skeletons,masks,rows.length,result.direct,result.total-result.direct,result.comparisons];
 if(model.unresolved!==rows.length||result.unresolved.length||String(key)!==String(expected[n]))
  throw Error(JSON.stringify({model,result,key}));
 console.log(JSON.stringify({n,models:masks,skeletons,residue:rows.length,...result}));
}
console.log("CAP-THROUGH-"+upper+"-PASS");
