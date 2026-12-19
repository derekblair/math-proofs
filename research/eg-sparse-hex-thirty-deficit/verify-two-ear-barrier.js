"use strict";
const assert=require("node:assert/strict");
const pair=(u,v)=>[u,v].sort((a,b)=>a-b).join(",");
function compute(m,n){
  const A=Array.from({length:m},(_,i)=>i), E=q=>q.map((v,i)=>pair(v,q[(i+1)%q.length]));
  const W=q=>q.map((v,i)=>v+":"+pair(q[(i+q.length-1)%q.length],q[(i+1)%q.length]));
  const ae=E(A),aw=W(A);
  let rows=0, gate=0, improper=0, by={};
  function visit(q){
    if(q.length<n){for(const x of [...A,m+q.length])visit([...q,x]);return;}
    rows++;
    if(new Set(q).size!==n)return;
    if(new Set([...aw,...W(q)]).size!==m+n)return;
    const qe=E(q), adj=Array.from({length:m+n},()=>new Set());
    for(const ae0 of new Set([...ae,...qe])){const [i,j]=ae0.split(",").map(Number);adj[i].add(j);adj[j].add(i);}
    if(adj.some(s=>s.size>3))return;
    gate++;
    const ints=q.filter(x=>x<m);
    if(ints.length<2||ints.length===2&&ae.includes(pair(...ints))&&qe.includes(pair(...ints)))return;
    improper++;
    const dfs=(s,v,path,left)=>left===1?adj[v].has(s):[...adj[v]].some(x=>x>s&&!path.includes(x)&&dfs(s,x,[...path,x],left-1));
    const d=[3,4,8].find(d=>adj.some((_,s)=>dfs(s,s,[s],d)));
    assert.ok(d,JSON.stringify({m,n,q}));
    by[d]=(by[d]||0)+1;
  }
  visit([]);
  return {m,n,rows,gate,improper,by};
}
const result=[compute(5,7),compute(7,5)];
for(const x of result)console.log(JSON.stringify(x));


function cycles(adj){
  const got=new Set;
  for(let s=0;s<adj.length;s++){
    const path=[s],seen=new Set(path);
    function go(v){
      for(const u of adj[v]){
        if(u===s&&path.length>=3){got.add(path.length);continue;}
        if(u<=s||seen.has(u))continue;
        seen.add(u);path.push(u);go(u);path.pop();seen.delete(u);
      }
    }
    go(s);
  }
  return [...got].sort((a,b)=>a-b);
}
let ct=0;
for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){
 const s=[i,j];
 if(new Set(s.flatMap(x=>[x,(x+1)%7])).size!==4)continue;
 const A=Array.from({length:13},()=>[]);
 function add(u,v){if(!A[u].includes(v)){A[u].push(v);A[v].push(u);}}
 for(let o=0;o<7;o++)add(o,(o+1)%7);
 s.forEach((e,k)=>{
   const n=7+3*k, t=[e,n,n+1,n+2,(e+1)%7];
   t.forEach((x,i)=>add(x,t[(i+1)%5]));
 });
 assert.deepEqual(cycles(A),[5,7,10,13]);
 ct++;
}
assert.equal(ct,14);
console.log("All 14 separated two-ear heptagon cores: exact simple-cycle lengths 5,7,10,13; ambient cubic conclusion not asserted.");
