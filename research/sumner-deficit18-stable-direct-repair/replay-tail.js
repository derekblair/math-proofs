"use strict";
// Revalidate the complete retained residuals at the required larger hosts.
const fs=require("node:fs"), path=require("node:path"), crypto=require("node:crypto");
const read=(f,expected)=>{
 const s=fs.readFileSync(path.join(__dirname,f),"utf8");
 if(crypto.createHash("sha256").update(s).digest("hex")!==expected)throw Error("Pinned input changed: "+f);
 return s;
};
let ref=read("refine-cap.js","3205b150da274f174b30df13e92f7b268a5bbbfeaceb1f9b736236a95dd04715");
const re=/ let best=starter\[n\];[\s\S]*? return best;\n}/g;
if([...ref.matchAll(re)].length!==1)throw Error("Unexpected patch site");
ref=ref.replace(re," const top=Number(process.argv[2])/2+1;\n if(n===top) return 1000;\n if(n>top||starter[n]===undefined) throw Error(\"Non-decreasing job order\");\n return starter[n];\n}");
const runner = new Function("process","require",ref+"\nreturn refine(arguments[2],arguments[3],arguments[4]);");
const solve=(target,rows,heights)=>runner({argv:["node","stdin",String(target)]},undefined,rows,target,heights);
const a=JSON.parse(read("cap12-width7.json","70db81de152deeb00cd9c23aaa2c346bba40f867a18e2cf5e6c1ac97be9f988c"));
const b=JSON.parse(read("cap13-width7.json","b1e99a51da5e024635c5f0268b4a40f8a769191a4aebf98699c3d3e37c656239"));
if(a.target!==21||b.target!==23||a.unresolved.length!==7||b.unresolved.length!==14)throw Error("Wrong prior frontier");
const r12=solve(22,a.unresolved,[3,4,5,6]);
if(r12.direct!==7||r12.unresolved.length)throw Error(JSON.stringify(r12));
console.log(JSON.stringify(r12));
const r13=solve(24,b.unresolved,[3,4,5,6]);
const k="(+(-()-())+(-()-())+(-()-())+(-()-()))";
if(r13.direct!==13||r13.unresolved.length!==1||r13.unresolved[0].word!==k)throw Error(JSON.stringify(r13));
console.log(JSON.stringify(r13));
const r13wide=solve(24,r13.unresolved,[8]);
if(r13wide.unresolved.length||r13wide.comparisons!==25096||r13wide.counts[8]!==1)throw Error(JSON.stringify(r13wide));
console.log(JSON.stringify(r13wide));
console.log("CAP12-22-AND-CAP13-24-RETAINED-RESIDUES-PASS");
