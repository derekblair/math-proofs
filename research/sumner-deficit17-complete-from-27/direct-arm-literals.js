
const fs=require("node:fs");
const source=fs.readFileSync(process.argv[2],"utf8");
const suffix='\nconst fs=require("fs");';
if(!source.includes(suffix))throw Error("Wrong pinned solver");
const adaptive=new Function(source.split(suffix)[0]+"\nreturn adaptive;")();
function parse(key){
 let i=0;const A=[];
 function go(p,d){
  if(key[i++]!=="(")throw Error("Wrong word");
  const x=A.length;A.push([]);
  if(p>=0){A[p].push([x,d]);A[x].push([p,-d]);}
  while(key[i]==="+"||key[i]==="-")go(x,key[i++]==="+"?1:-1);
  if(key[i++]!==")")throw Error("Wrong close");
 }
 go(-1,0);if(key.length!==i)throw Error("Wrong suffix");return A;
}

function oriented(A,r,d,from=-1){
 return "("+A[r].filter(([u])=>u!==from).map(([u,s])=>(d*s===1?"+":"-")+oriented(A,u,d,r)).sort().join("")+")";
}
function rootedBranches(rows,b){
 const out=new Set();
 for(const row of rows){
  const A=Array.from({length:b},()=>[]);
  row.edges.forEach(([u,v],i)=>{const s=(row.mask>>i)&1?1:-1;A[u].push([v,s]);A[v].push([u,-s]);});
  for(let v=0;v<b;v++)for(const d of [1,-1])out.add(oriented(A,v,d));
 }
 for(const d of ["+","-"]){
  out.add("("+Array(b-1).fill(d+"()").join("")+")");
  out.add("("+(d==="+"?"-":"+")+"("+Array(b-2).fill(d+"()").join("")+"))");
 }
 return [...out];
}
function extraForests(i,c){
 const sites=Array.from({length:i+1},(_,j)=>j===0?[[0,"+"]]:[[j,"+"],[j,"-"]]).flat();
 if(c===0)return [[]];
 if(c===1)return sites.map(([j,d])=>[[j,d+"()"]]);
 if(c===2)return [
  ...sites.flatMap(([j,d],u)=>sites.slice(u).map(([k,s])=>[[j,d+"()"],[k,s+"()"]])),
  ...sites.flatMap(([j,d])=>["+","-"].map(s=>[[j,d+"("+s+"())"]]))
 ];
 throw Error("Wrong remaining order");
}
function outer(B,i,extras){
 const R=Array.from({length:i+1},()=>[]);
 R[0].push("+()",...Array(10).fill("-()"));
 R[i].push("-"+B);
 for(const [j,w] of extras)R[j].push(w);
 function finish(j){return "("+[...R[j],...(j===i?[]:["+"+finish(j+1)])].sort().join("")+")";}
 return finish(0);
}
function solveArms(residual12,residual11,target=51){
 const groups={11:rootedBranches(residual11,11),12:rootedBranches(residual12,12),14:rootedBranches([],14)};
 const seen=new Set(),models=adaptive.modelSets(7),hist={},open=[];
 for(const [b,i] of [[14,1],[12,1],[12,2],[11,3]]){
   const z=hist[b+":"+i]={count:0,checks:0,widths:{}};
   for(const B of groups[b])for(const F of extraForests(i,15-b-i)){
    const key=outer(B,i,F);
    if(seen.has(key))continue;seen.add(key);
    const A=parse(key);
    if(A.length!==27||A[0].filter(([v,s])=>s===-1&&A[v].length===1).length!==10)throw Error("Marked remote-arm size");
    const r=adaptive.task({A,key},models,[3,4,5,6,7],target);
    z.count++;
    if(!r.h)open.push({A,key,b,i});
    else{z.checks+=r.checked;z.widths[r.h]=(z.widths[r.h]||0)+1;}
   }
 }
 return {count:seen.size,profileCounts:Object.fromEntries(Object.entries(groups).map(([b,v])=>[b,v.length])),hist,open};
}
const b12=JSON.parse(fs.readFileSync(process.argv[3],"utf8")).unresolved;
const b11=JSON.parse(fs.readFileSync(process.argv[4],"utf8")).unresolved;
if(b12.length!==7||b11.length!==3)throw Error("Unexpected branch fallback roster");
const r=solveArms(b12,b11);
if(r.count!==1329||r.open.length||Object.values(r.hist).reduce((n,z)=>n+z.checks,0)!==7454)throw Error("Unexpected host-51 result");
console.log(JSON.stringify(r));
