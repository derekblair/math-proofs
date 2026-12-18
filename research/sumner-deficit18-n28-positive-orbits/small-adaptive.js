const fs=require("fs"), vm=require("vm");const path=require("node:path").join(__dirname,"adaptive15.js");
let code=fs.readFileSync(path,"utf8").split("const fs=require('fs'), limit")[0].replace("return {modelSets,task};","return {modelSets,task,minimumSpine,allNeeds};");
code=code.replace(/function seatsRaw\(A\)\{[\s\S]*?\n\}\nfunction seats\(A\)/,`function seatsRaw(A){
 const n=A.length,leaf=A.filter(x=>x.length===1).length;
 if(n<=2)return n;
 if(leaf===2){
 const anti=A.every(x=>x.length!==2||x[0][1]===x[1][1]);
 return n+Number(anti&&[3,5,7].includes(n));
 }
 const base=[0,1,2,4,6,8,10,12,14,16,18];
 return Math.min(base[n],Math.floor(1.5*(n+leaf)-2),leaf===3&&n>=5?n+1:Infinity);
}
function seats(A)`);
code=code.replace(/function seats\(A\)\{[\s\S]*?\n\}\nfunction branchJobs/,"function seats(A){return seatsRaw(A);}\nfunction branchJobs");
const K=vm.runInNewContext(code+'\nadaptive');
const GOAL=Number(process.env.N||9), H=2*GOAL-2;const T=[[],["()"]];
for(let n=2;n<=GOAL;n++){
 const pool=T.flatMap((r,b)=>r.flatMap(t=>["+"+t,"-"+t].map(s=>[b,s])));
 const P=[];
 function f(r,j,z){if(!r){P.push("("+z.slice().sort().join("")+")");return;}
  for(let i=j;i<pool.length;i++){const [b,w]=pool[i];if(b>r)break;f(r-b,i,z.concat(w));}
 }
 f(n-1,0,[]);if(new Set(P).size!==P.length)throw Error("dup");
 T[n]=P;
}

const seen=new Set(),open=[];let hist={},checks=0;const M=K.modelSets(6);
for(const t of T[GOAL]){
 const A=[];let i=0;
 function go(p,d){if(t[i++]!=="(")throw Error("root bracket");const u=A.length;A.push([]);if(p>=0){A[p].push([u,d]);A[u].push([p,-d]);}
  while(t[i]==="+"||t[i]==="-"){const s=t[i++]==="+"?1:-1;go(u,s);}
  if(t[i++]!==")")throw Error("end");}
 go(-1,0);
 function w(v,p,d){return "("+A[v].filter(([z])=>z!==p).map(([z,s])=>(s*d===1?"+":"-")+w(z,v,d)).sort().join("")+")";}
 const k=A.flatMap((_,v)=>[w(v,-1,1),w(v,-1,-1)]).sort()[0];
 if(seen.has(k))continue;seen.add(k);
 if(K.minimumSpine(A,K.allNeeds(A)).best<=H){hist[0]=(hist[0]||0)+1;continue;}
 const r=K.task({A,key:k},M,[3,4,5,6],H);
 if(r.h){hist[r.h]=(hist[r.h]||0)+1;checks+=r.checked;}else open.push(k);
}
if(seen.size!==[0,1,1,2,5,15,49,180,701,2891,12371,54564][GOAL])throw Error("global roster");
if(GOAL===9||GOAL===10){const cached=GOAL===9?{"0":2889,"4":2}:{"0":12345,"3":3,"4":22,"6":1};if(JSON.stringify(cached)!==JSON.stringify(hist)||open.length||checks!==(GOAL===9?8:202))throw Error("exact small cap receipt");}
console.log(JSON.stringify({n:GOAL,host:H,census:seen.size,hist,checks,open}));
