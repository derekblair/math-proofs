"use strict";
const assert=require("node:assert/strict");
const rows=[[3,2865300,1945000,555342,493433,[205096,46864,24339,3192,1150],[120289,24905,8678]],[4,2923000,1968000,544518,496672,[168247,29419,17036,2120,1016],[95971,14875,6221]],[5,2961000,1982500,537695,499032,[142197,20151,12394,1379],[79492,9850,4536]],[6,2987500,1992500,532989,500680,[122914,14647,9357,926],[67782,6998,3418]],[7,3006800,1999500,529695,501994,[108112,11116,7288,645],[58960,5219]]];
const S=1000000n, W=(a,b,c,F)=>{
 const [x,y,t]=[a,b,c].sort((a,b)=>a>b?-1:a<b?1:0),p=x*y,q=t*(x+y);
 if(F<0n||t<0n)return false;
 return p>=q?x+y<=F:(p+q)**2n<=4n*p*t*F;
};
for(const [dimension,k,f,a,b,kl,cl] of rows){
 const D=BigInt(dimension), A=BigInt(a), B=BigInt(b), K=BigInt(k), F=BigInt(f);
 function oracle(a,b,seq,cap,which){
  let x=a,y=a,T=0n;
  for(const [i,j] of seq.entries()){
   const delta=BigInt(j),t=x>y?x:y;T+=delta;
   assert(D*T+t<=cap&&delta>0n);
   assert(W(which===4?b:2n*b,b,t,cap-D*T));
   if(i%2){assert(x>=D*delta&&y>=delta);x-=D*delta;y-=delta}
   else{assert(x>=delta&&y>=D*delta);x-=delta;y-=D*delta}
  }
  assert(2n*a-T<=cap);
  assert(W(2n*a-T,which===4?b:2n*b,b,cap));
 }
 oracle(S,S,kl,K,4);oracle(A,B,cl,F,5);
 assert(8n*S+17n*(S-A)<=8n*F);
 assert(S*S+(K-S)*(S-B)<=S*F);
 assert(F<2n*S);
}
console.log("dimensions 3..7 exact local, core, and peel budgets PASS");
const V=n=>Array.from({length:n},(_,i)=>i);
let state=612705;function R(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/512)%n;}
const stat={fixtures:0,primalChildren:0,dualChildren:0,extraChunks:0,coarse:0,residual:0,zeros:0,equalities:0,nonzero:0};
for(const [D] of rows)for(const n of [3,5,7])for(let z=0;z<30;z++){
 const xs=V(n), dot=(a,b)=>a.reduce((p,x,i)=>p+x*b[i],0n), Q=100000n;
 const slope=xs.map(a=>V(D-1).map(i=>BigInt(a<2?(i===0?1:0):R(7)-3)));
 const at=xs.map(a=>BigInt(a<2?0:R(9)-4)), sgn=xs.map(a=>a===0?1n:a===1?-1n:R(2)?1n:-1n);
 const closed=xs.map(a=>a===0?true:a===1?false:!!R(2));
 const point=xs.map(b=>V(D).map(()=>BigInt(b?R(13)-6:0)));
 const raw=(a,b)=>dot(slope[a],point[b].slice(0,-1))+at[a]-point[b][D-1];
 const ok=(a,b)=>closed[a]?sgn[a]*raw(a,b)>=0n:sgn[a]*raw(a,b)>0n;
 const co=slope.map((s,a)=>[...s.map(x=>x*Q),at[a]*Q+sgn[a]*(closed[a]?1n:-1n)*BigInt(a+1)]);
 const pt=point.map(p=>[...p.slice(0,-1),p[D-1]*Q]);
 for(const a of xs)for(const b of xs){
  const h=dot(co[a].slice(0,-1),pt[b].slice(0,-1))+co[a][D-1]-pt[b][D-1];
  assert.equal(h*sgn[a]>0n,ok(a,b));if(raw(a,b)===0n)stat.equalities++;
 }
 const ready=[],terminal=[],hit=xs.map(()=>xs.map(()=>0));
 function split(U,W,d,o){
  if(!U.length||!W.length)return;
  const odd=Boolean(d&1);
  if(d===(z%4)+1){for(const a of U)for(const b of W)if(ok(a,b)){terminal.push([a,b]);hit[a][b]++;}return;}
  const points=odd?U:W, rows=odd?W:U, label=odd?a=>co[a]:b=>pt[b];
  const h=odd?(b,p)=>dot(p.slice(0,-1),pt[b].slice(0,-1))+p[D-1]-pt[b][D-1]:(a,p)=>dot(co[a].slice(0,-1),p.slice(0,-1))+co[a][D-1]-p[D-1];
  const pts=points.map(label);
  const edges=axis=>{
   const p=pts.map(x=>x[axis]),mn=p.reduce((x,y)=>x<y?x:y),mx=p.reduce((x,y)=>x>y?x:y);
   return [mn-1n,(mn+mx)/2n,mx+1n];
  };
  const E=V(D).map(edges), groups=new Map();
  for(const p of points)for(const v of rows)assert.equal(h(v,label(p))*o>0n,odd?ok(p,v):ok(v,p));
  for(const p of points){
   const coord=label(p), k=coord.reduce((v,c,i)=>v|(c<=E[i][1]?0:1<<i),0);
   if(!groups.has(k))groups.set(k,[]);groups.get(k).push(p);
  }
  const cap=1+((z+d)%Math.max(1,points.length));
  for(const [key,original] of groups){
   const cross=[],inside=[];
   for(const row of rows){
    let pos=false,neg=false;
    for(let u=0;u<(1<<D);u++){
     const c=E.map((v,i)=>v[((key>>i)&1)+((u>>i)&1)]), sig=h(row,c)*o;
     if(sig>0n)pos=true;if(sig<0n)neg=true;if(pos&&neg)break;
    }
    if(pos&&neg)cross.push(row);else if(pos)inside.push(row);
   }
   if(original.length>cap)stat.extraChunks++;
   for(let k=0;k<original.length;k+=cap){
    const C=original.slice(k,k+cap);assert(C.length<=cap);
    if(inside.length){
     const [A,B]=odd?[C,inside]:[inside,C];ready.push([A,B]);
     for(const a of A)for(const b of B){assert(ok(a,b));hit[a][b]++;}
    }
    if(cross.length){stat[odd?"dualChildren":"primalChildren"]++;if(odd)split(C,cross,d+1,o);else split(cross,C,d+1,o);}
   }
  }
 }
 for(const o of [-1n,1n])split(xs.filter(a=>sgn[a]===o),xs,0,o);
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
