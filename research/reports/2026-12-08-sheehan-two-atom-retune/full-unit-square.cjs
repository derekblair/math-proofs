"use strict";
const assert = require("node:assert/strict");
const atomsFor = (rho)=>{
const N=384,V=Array.from({length:N},(_,i)=>i),g=V.map(()=>new Set()),add=(x,y)=>{g[x].add(y);g[y].add(x);}, data=[];
for(let lane=0;lane<4;lane++){const base=96*lane,p=lane%2, b=base+(p?1:2), sp=[b-1,b+1], B=V.slice(base,base+96).filter(x=>x%2===p), A=V.slice(base,base+96).filter(x=>x%2!==p&&!sp.includes(x));const pure=B.slice(0,16);for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)if(j-i!==8)add(pure[i],pure[j]);for(let l=0;l<2;l++){const group=B.slice(16*(l+1),16*(l+2));for(let i=0;i<16;i++)for(let j=i+1;j<16;j++){if((i<14&&j<14&&(j-i===1||j-i===13))||(i===14&&j===15))continue;add(group[i],group[j]);}for(let i=0;i<14;i++)add(sp[l],group[i]);}for(let i=0;i<46;i++)for(let j=1;j<=7;j++)add(A[i],A[(i+j)%46]);data.push([lane,p,b,sp]);}
for(const x of V)if(g[x].size!==14||g[x].has((x+1)%N)||g[x].has((x+N-1)%N))throw Error("degree");
const B=(x)=>x%2!==rho%2, atom=new Map, end=new Map;
for(const x of V){const D=[x,...g[x]].sort((a,b)=>a-b), Z=D.filter(B), A=D.filter(y=>y!==rho&&!B(y)), F=A.map(y=>[(y+N-1)%N,(y+1)%N].filter(z=>!Z.includes(z)));if(F.some(e=>e.length===0))continue;
const dedup=new Set(),sel=new Set();function go(){const e=F.find(e=>!e.some(z=>sel.has(z)));if(e){for(const z of e){sel.add(z);go();sel.delete(z);}return;}if([...sel].some(v=>!F.some(e=>e.includes(v)&&e.filter(z=>sel.has(z)).length===1)))return;const R=[...sel].sort((a,b)=>a-b), k=R.join(",");if(dedup.has(k))return;dedup.add(k);const key=Z.join(",")+":"+k;
if(D.includes(rho)){const family=end.get(D.join(","))??new Map();family.set(key,{Z,R,key});end.set(D.join(","),family);}else atom.set(key,{Z,R,key});
}go();}
return {N,atoms:[...atom.values()],terminal:[...end.values()].map(x=>[...x.values()])};
};
const checkBoxes = (rows)=>{
const H=rows.map(([_,h])=>Object.entries(h).map(([r,c])=>[...r.split(",").map(Number),BigInt(c)]));
const D=16384n,L=D**15n,L11=L**11n,L15=L**15n,L14=L**14n,bdMul=(L/D)**11n, cache=new Map;
function pw(x){let p=cache.get(x);if(!p){p=[1n];for(let i=1;i<=15;i++)p.push(p[i-1]*x);cache.set(x,p);}return p;}
const dp=pw(D);
let n=0,pass=0,maxDepth=0,fail=null;const stack=[[0n,D,0n,D,0]];
while(stack.length){const [al,au,bl,bu,d]=stack.pop();n++;maxDepth=Math.max(maxDepth,d);
const ap=pw(al),bp=pw(bl),cl=L+15n*ap[15],den=cl**11n+bp[11]*bdMul,rhs=pw(bu)[11]*L11;
let lo=0n,hi=D;
while(hi-lo>1n){const mid=(hi+lo)/2n;if(pw(mid)[11]*den>=rhs)hi=mid;else lo=mid;}
if(hi<D){let pp=1n;for(const row of H){let z=L;for(const [k,j,c] of row)z+=c*ap[k]*bp[j]*dp[15-k-j];pp*=z;}
if(pw(au)[15]*L15 < pw(D-hi)[15]*(pp+ap[15]*L14)){pass++;continue;}}
if(au-al<=1n&&bu-bl<=1n){fail=[al,au,bl,bu,d].map(String);break;}
if(au-al>=bu-bl){const m=(al+au)/2n;stack.push([al,m,bl,bu,d+1],[m,au,bl,bu,d+1]);}else{const m=(bl+bu)/2n;stack.push([al,au,bl,m,d+1],[al,au,m,bu,d+1]);}}
return {n,pass,maxDepth,fail};};
function coefficients(root,zero) {
  const E=atomsFor(root).atoms;
  assert(E.some(e=>e.R.length===0&&e.Z.join()===zero.join()),"chosen zero atom exists");
  return zero.map(x=>{const h={};for(const e of E)if(e.R.includes(x)){
    const k=e.Z.length+","+e.R.length;h[k]=(h[k]??0)+1;
  } return [x,h];});
}
const odd=coefficients(0,Array.from({length:16},(_,i)=>97+2*i).filter(x=>x!==103));
const even=coefficients(1,Array.from({length:15},(_,i)=>194+2*i));
for (const [name,rows] of [["odd-target",odd],["even-target",even]]) {
  assert(rows[0][1]["14,1"]===30 && rows[1][1]["14,1"]>=15);
  const r=checkBoxes(rows); assert.equal(r.fail,null); console.log(name,JSON.stringify(r));
}
