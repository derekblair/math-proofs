"use strict";
const assert=require("node:assert/strict");
const I=n=>Array.from({length:n},(_,i)=>i);
const pairs=(n,f)=>I(n).flatMap(i=>I(n).filter(j=>j>i&&f(i,j)).map(j=>[i,j]));
const prism=(n,path=false)=>[2*n,pairs(2*n,(i,j)=>j-i===n||((i<n)===(j<n)&&(j-i===1||(!path&&j-i===n-1))))];
const specs={
 K4:[4,pairs(4,()=>true)],
 K33:[6,pairs(6,(i,j)=>i<3&&j>=3)],
 trianglePrism:prism(3),cube:prism(4),fivePrism:prism(5),
 ladderP3:prism(3,true),ladderP4:prism(4,true),ladderP5:prism(5,true),
 Petersen:[10,pairs(10,(i,j)=>j-i===5||j<5&&[1,4].includes(j-i)||i>=5&&[2,3].includes(j-i))]
};
for(let n=6;n<=17;n++)specs["ladderP"+n]=prism(n,true);
for(let n=6;n<=16;n++)specs["prism"+n]=prism(n);
function pre(n,E){
 const component=I(n), rows=I(n).map(()=>[]); let d=0;
 for(const [a,b] of E){
  let chord=-1;
  if(component[a]===component[b]) chord=d++;
  else {const c=component[a],k=component[b];for(let i=0;i<n;i++)if(component[i]===k)component[i]=c;}
  rows[a].push([b,chord,1]);rows[b].push([a,chord,-1]);
 }
 return {d,rows};
}
function paired(n,E,L){
 const {d,rows}=pre(n,E),bp=I(d).map(i=>I(i).map(j=>d+i*(i-1)/2+j)),state=I(d*(d+1)/2).map(()=>0);
 const key=u=>u+':'+state.join(',');
 function modify(j,s){
  if(j<0)return;
  for(let i=j+1;i<d;i++)state[bp[i][j]]+=s*state[i];
  state[j]+=s;
 }
 let prefixes=0, endpoints=0, pairs=0;
 for(const s of I(n)){
  const t=new Map(), used=new Set([key(s)]), P=[s],K=[key(s)];
  function dfs(v,m) {
   prefixes++;
   if(!m){
    endpoints++;
    const k=K.at(-1), old=t.get(k)??[];
    for(const [p,h] of old) {
     pairs++;
     if(!h.slice(1,-1).some(a=>used.has(a)))return P.concat(p.slice(1,-1).reverse());
    }
    if(!old.length)t.set(k,old);
    old.push([P.slice(),K.slice()]); return;
   }
   for(const [u,j,z] of rows[v]){
    modify(j,z);const k=key(u);
    if(!used.has(k)){
     P.push(u);K.push(k);used.add(k);const found=dfs(u,m-1);
     if(found)return found;
     P.pop();K.pop();used.delete(k);
    }
    modify(j,-z);
   }
  }
  const W=dfs(s,L/2);if(W)return {W,prefixes,endpoints,pairs};
 }
 return {W:null,prefixes,endpoints,pairs};
}
// Independent rank-one tensor product realization. The state stores prefix
// counts, and all d^2 ordered-pair coordinates, including the diagonal.
function independent(n,E,W){
 const {d,rows}=pre(n,E),x=I(d).map(()=>0),C=I(d).map(()=>I(d).map(()=>0)),seen=new Set();
 for(let i=0;i<W.length;i++){
  const u=W[i],v=W[(i+1)%W.length];
  const k=JSON.stringify([u,x,C]);assert(!seen.has(k));seen.add(k);
  const arc=rows[u].find(t=>t[0]===v);assert(arc);const [,j,s]=arc;
  if(j<0)continue;
  for(let a=0;a<d;a++)C[a][j]+=x[a]*s;
  if(s===-1)C[j][j]++;
  x[j]+=s;
 }
 assert(x.every(v=>v===0)&&C.every(r=>r.every(v=>v===0)));
}
let selected=process.argv.slice(2);if(!selected.length)selected=Object.keys(specs);
for(const name of selected){
 const [n,E]=specs[name];
 for(const L of [4,8,16,32]){
  const y=paired(n,E,L);if(y.W){assert.equal(y.W.length,L);independent(n,E,y.W);}
  console.log(JSON.stringify({name,L,...y}));
  if(y.W)break;
 }
}
