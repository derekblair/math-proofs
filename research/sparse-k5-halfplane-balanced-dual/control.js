"use strict";
const assert=require("node:assert/strict");
const V=n=>Array.from({length:n},(_,i)=>i);
let state=362228;function R(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/128)%n;}
const stat={fixtures:0,blocks:0,primalChildren:0,dualChildren:0,extraChunks:0,coarse:0,residual:0,zeros:0,equalities:0,nonzero:0};
for(const n of [3,4,5,8])for(let z=0;z<60;z++){
 const xs=V(n), L=xs.map(a=>[a<2?1:R(7)-3,a<2?0:R(9)-4,a===0?1:a===1?-1:R(2)?1:-1,a===0?true:a===1?false:!!R(2)]);
 const P=xs.map(b=>b===0?[0,0]:[R(13)-6,R(13)-6]), Q=100000n;
 const raw=(a,b)=>L[a][0]*P[b][0]+L[a][1]-P[b][1];
 const ok=(a,b)=>L[a][3]?L[a][2]*raw(a,b)>=0:L[a][2]*raw(a,b)>0;
 const co=L.map(([s,t,o,closed],i)=>[BigInt(s)*Q,BigInt(t)*Q+BigInt(o*(closed?1:-1)*(i+1))]);
 const pt=P.map(([x,y])=>[BigInt(x),BigInt(y)*Q]);
 for(const a of xs)for(const b of xs){
   const h=co[a][0]*pt[b][0]+co[a][1]-pt[b][1];
   assert.equal(h*BigInt(L[a][2])>0n,ok(a,b));if(raw(a,b)===0)stat.equalities++;
 }
 const ready=[],terminal=[],hit=xs.map(()=>xs.map(()=>0));
 function split(U,W,d,o){
  if(!U.length||!W.length)return;
  stat.blocks++;
  const odd=Boolean(d&1);
  if(d===(z%4)+1){for(const a of U)for(const b of W)if(ok(a,b)){terminal.push([a,b]);hit[a][b]++;}return;}
  const points=odd?U:W, rows=odd?W:U;
  const label=odd?a=>co[a]:b=>pt[b];
  const h=odd?(b,[s,c])=>s*pt[b][0]+c-pt[b][1]:(a,[x,y])=>co[a][0]*x+co[a][1]-y;
  const pts=points.map(label);
  const edges=axis=>{
   const p=pts.map(x=>x[axis]);
   return [p.reduce((x,y)=>x<y?x:y)-1n,(p.reduce((x,y)=>x<y?x:y)+p.reduce((x,y)=>x>y?x:y))/2n,p.reduce((x,y)=>x>y?x:y)+1n];
  };
  let X=edges(0), Y=edges(1);
  // Check both primal and dual exact signs on remaining pairs before arbitrary grid splitting.
  for(const p of points)for(const v of rows)assert.equal(h(v,label(p))*BigInt(o)>0n,odd?ok(p,v):ok(v,p));
  const groups=[[],[],[],[]];
  for(const p of points){let [x,y]=label(p);groups[(x<=X[1]?0:2)+(y<=Y[1]?0:1)].push(p);}
  const cap=1+((z+d)%Math.max(1,points.length));
  for(let i=0;i<2;i++)for(let j=0;j<2;j++){
   const original=groups[2*i+j];if(!original.length)continue;
   const zs=[[X[i],Y[j]],[X[i],Y[j+1]],[X[i+1],Y[j]],[X[i+1],Y[j+1]]],cross=[],inside=[];
   for(const row of rows){
    const ss=zs.map(v=>h(row,v)*BigInt(o)),pos=ss.some(x=>x>0n),neg=ss.some(x=>x<0n);
    if(pos&&neg)cross.push(row);else if(pos)inside.push(row);
   }
   if(original.length>cap)stat.extraChunks++;
   for(let k=0;k<original.length;k+=cap){
    const C=original.slice(k,k+cap);assert(C.length<=cap);
    if(inside.length){const [A,B]=odd?[C,inside]:[inside,C];ready.push([A,B]);for(const a of A)for(const b of B){assert(ok(a,b));hit[a][b]++;}}
    if(cross.length){stat[odd?"dualChildren":"primalChildren"]++;if(odd)split(C,cross,d+1,o);else split(cross,C,d+1,o);}
   }
  }
 }
 for(const o of [-1,1])split(xs.filter(a=>L[a][2]===o),xs,0,o);
 for(const a of xs)for(const b of xs)assert.equal(hit[a][b],+ok(a,b));
 stat.coarse+=ready.reduce((s,[a,b])=>s+a.length*b.length,0);stat.residual+=terminal.length;
 const F=V(25).map(()=>xs.map(()=>xs.map(()=>R(5)-2))), U=V(5).map(()=>xs.map(()=>R(5)-2));
 for(const k of [4,5]){
  let full=0,fast=0,rest=V(k).slice(2),tuple=[];
  function go(){
   if(tuple.length<k-2){for(const x of xs){tuple.push(x);go();tuple.pop()}return;}
   const side=(i,a)=>rest.reduce((p,j)=>p*F[i*5+j][a][tuple[j-2]],U[i][a]);
   const base=rest.reduce((p,j)=>p*U[j][tuple[j-2]]*rest.filter(i=>i<j).reduce((v,i)=>v*F[i*5+j][tuple[i-2]][tuple[j-2]],1),1);
   for(const a of xs)for(const b of xs)if(ok(a,b)){const v=base*side(0,a)*side(1,b);full+=v;if(!v)stat.zeros++;}
   for(const [A,B] of ready)fast+=base*A.reduce((p,a)=>p+side(0,a),0)*B.reduce((p,b)=>p+side(1,b),0);
   for(const [a,b] of terminal)fast+=base*side(0,a)*side(1,b);
  }
  go();assert.equal(fast+0,full+0);if(full)stat.nonzero++;
 }
 stat.fixtures++;
}
assert(Object.values(stat).every(x=>x>0));console.log(JSON.stringify(stat));
const S=10000n,W=(a,b,c,F)=>{
 const [x,y,t]=[a,b,c].sort((a,b)=>a>b?-1:a<b?1:0),p=x*y,q=t*(x+y);
 if(F<0n||t<0n)return false;
 return p>=q?x+y<=F:(p+q)**2n<=4n*p*t*F;
};
function budget(a,b,seq,F,degree){
 let x=a,y=a,D=0n;
 for(const [i,d] of seq.entries()){
  const t=x>y?x:y;D+=d;
  assert(d>0n&&2n*D+t<=F);
  assert(W(degree===4?b:2n*b,b,t,F-2n*D));
  if(i%2){assert(x>=2n*d&&y>=d);x-=2n*d;y-=d}
  else{assert(x>=d&&y>=2n*d);x-=d;y-=2n*d}
 }
 assert(2n*a-D<=F);
 assert(W(2n*a-D,degree===4?b:2n*b,b,F));
}
budget(S,S,[2600n,860n,340n,48n],27720n,4);
const a=5738n,b=4889n,F=19062n;
budget(a,b,[1590n,490n,117n],F,5);
assert(8n*S+17n*(S-a)<=8n*F);
assert(S*S+(27720n-S)*(S-b)<=S*F);
console.log("exact 4-level local, 3-level core and asymmetric peel budgets PASS");
