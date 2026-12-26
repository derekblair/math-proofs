"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),assert=require("node:assert/strict");
let src=fs.readFileSync(path.join(__dirname,"refine-cap.js"),"utf8");
assert.equal(crypto.createHash("sha256").update(src).digest("hex"),"3205b150da274f174b30df13e92f7b268a5bbbfeaceb1f9b736236a95dd04715");
const seam="return {modelSets,task,seats};";
assert.equal(src.split(seam).length,2);
src=src.replace(seam,"return {modelSets,task,seats,inMasks};");
const A=new Function("require",src+"\nreturn adaptive;")(undefined);
const all=A.modelSets(8);
function hostMasks(h,word){
 const I=A.inMasks(h,word),mask=(1<<h)-1;
 return [I,Array.from(I,(v,i)=>mask&~(v|(1<<i)))];
}
function paths(h,O,n,accept){
 const ids=[];
 function dfs(u,used){
  ids.push(u);used|=1<<u;
  let ok=false;
  if(ids.length===n)ok=accept(ids,used);
  else for(let r=O[u]&~used;r&&!ok;r&=r-1)ok=dfs(31-Math.clz32(r&-r),used);
  ids.pop();return ok;
 }
 for(let v=0;v<h;v++)if(dfs(v,0))return true;
 return false;
}
const one=[];
for(let i=2;i<=7;i++){
 const h=i+1,n=i-1,full=(1<<(2*n))-1;
 for(const {word} of all[h]){
  const [I,O]=hostMasks(h,word);let covered=0;
  const ok=paths(h,O,n,(ids,used)=>{
   for(let j=0;j<n;j++){
    if(I[ids[j]]&~used)covered|=1<<(2*j);
    if(O[ids[j]]&~used)covered|=1<<(2*j+1);
   }
   return covered===full;
  });
  assert(ok,JSON.stringify({mode:"one",i,word,covered}));
 }
 one.push([i,h,2*n,all[h].length]);
}
const double=[];
for(let a=0;a<8;a++)for(let b=a;b<8;b++)double.push({kind:"two",a,b});
for(let a=0;a<8;a++)for(const d of [0,1])double.push({kind:"branch2",a,d});
assert.equal(double.length,52);
for(const {word} of all[8]){
 const [I,O]=hostMasks(8,word);let seen=0n;
 const full=(1n<<52n)-1n;
 const ok=paths(8,O,4,(ids,used)=>{
  const V=ids.flatMap(q=>[I[q]&~used,O[q]&~used]);
  for(let j=0;j<52;j++){
   const bit=1n<<BigInt(j);if(seen&bit)continue;
   const w=double[j],a=V[w.a];
   if(w.kind==="two"){
    const b=V[w.b],u=a|b;
    if(a&&b&&(u&(u-1)))seen|=bit;
   }else{
    for(let r=a;r;r&=r-1){
     const z=31-Math.clz32(r&-r);
     if((w.d?O[z]:I[z])&~used){seen|=bit;break;}
    }
   }
  }
  return seen===full;
 });
 assert(ok,JSON.stringify({mode:"two",word,missing:(full^seen).toString(16)}));
}
console.log(JSON.stringify({one,doubledModes:double.length,median8:all[8].length,doubleChecks:double.length*all[8].length}));
console.log("D18-N27-LOCAL-AUXILIARY-CAPACITIES-PASS");
