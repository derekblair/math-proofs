"use strict";
const A=require("node:assert/strict");
const range=n=>Array.from({length:n},(_,i)=>i);
let rnd=725251;function R(n){rnd=(Math.imul(rnd,1664525)+1013904223)>>>0;return Math.floor(rnd/32)%n;}
const stats={cases:0,strictBoundary:0,weakBoundary:0,artificialBoundary:0,coarsePairs:0,conflictTrue:0,conflictFalse:0,nonzero:0};
const pairs=k=>range(k).flatMap(i=>range(k).filter(j=>j>i).map(j=>[i,j]));
for(const n of [3,5,7])for(let trial=0;trial<72;trial++){
 const V=range(n), side=8, B=V.map(i=>i===0?[0,0]:[R(2*side-1)-side+1,R(2*side-1)-side+1]);
 const H=V.map(i=>i<=1?[1,1,0,Boolean(i)]:[R(7)-3,R(7)-3,R(9)-4,Boolean(R(2))]).map(([a,b,k,s])=>[a||!b?a||1:a,b,k,s]);
 const h0=(i,p)=>H[i][0]*p[0]+H[i][1]*p[1]+H[i][2];
 const b0=(i,p)=>H[i][3]?h0(i,p)>0:h0(i,p)>=0;
 const sign=(i,p)=>BigInt(h0(i,p))*1000000n+BigInt((H[i][3]?-1:1)*(i+1));
 const cuts=[-8,-4,0,4,8],w=cuts.length-1,key=(x,y)=>x*w+y, pts=range(w*w).map(()=>[]);
 const owner=q=>range(w).find(i=>cuts[i]<=q&&q<=cuts[i+1]);
 for(const b of V){const [x,y]=B[b],i=owner(x),j=owner(y);A(i>=0&&j>=0);pts[key(i,j)].push(b);
  if(cuts.includes(x)||cuts.includes(y))stats.artificialBoundary++;
  for(const a of V){A.equal(sign(a,B[b])>0n,b0(a,B[b]));if(h0(a,B[b])===0)stats[H[a][3]?"strictBoundary":"weakBoundary"]++;}
 }
 const rect=[],res=[],got=V.map(()=>V.map(()=>0));
 for(const i of range(w))for(const j of range(w)){
  const P=pts[key(i,j)], L=[];
  const corners=[[cuts[i],cuts[j]],[cuts[i+1],cuts[j]],[cuts[i],cuts[j+1]],[cuts[i+1],cuts[j+1]]];
  for(const a of V){
   const z=corners.map(p=>sign(a,p)),cross=z.some(v=>v<0n)&&z.some(v=>v>0n);
   if(cross){for(const b of P){if(b0(a,B[b])){got[a][b]++;res.push([a,b]);stats.conflictTrue++;}else stats.conflictFalse++;}}
   else if(z.some(v=>v>0n)){L.push(a);for(const b of P){got[a][b]++;stats.coarsePairs++;}}
  }
  if(L.length&&P.length)rect.push([L,P]);
 }
 for(const a of V)for(const b of V)A.equal(got[a][b],+b0(a,B[b]));
 const F=Array.from({length:25},()=>V.map(()=>V.map(()=>R(5)-2))), U=range(5).map(()=>V.map(()=>R(5)-2));
 const fac=(i,j,a,b)=>F[i*5+j][a][b];
 for(const k of [4,5]){
  const P=pairs(k), rest=range(k).slice(2);let full=0,split=0;
  function add(t){
   const [c,d,e]=t;
   const side=(i,x)=>rest.reduce((s,r)=>s*fac(i,r,x,t[r-2]),U[i][x]);
   const cap=rest.reduce((s,r)=>s*U[r][t[r-2]],1)*P.filter(([i,j])=>i>=2).reduce((s,[i,j])=>s*fac(i,j,t[i-2],t[j-2]),1);
   for(const a of V)for(const b of V)if(b0(a,B[b])){let z=[a,b,...t];full+=P.filter(([i,j])=>i||j!==1).reduce((s,[i,j])=>s*fac(i,j,z[i],z[j]),1)*z.reduce((s,x,i)=>s*U[i][x],1);}
   for(const [L,R] of rect)split+=cap*L.reduce((s,a)=>s+side(0,a),0)*R.reduce((s,b)=>s+side(1,b),0);
   for(const [a,b] of res)split+=cap*side(0,a)*side(1,b);
  }
  for(const c of V)for(const d of V)if(k===4)add([c,d]);else for(const e of V)add([c,d,e]);
  A.equal(full+0,split+0);if(full)stats.nonzero++;
 }
 stats.cases++;
}
A(Object.values(stats).every(x=>x>0));console.log(JSON.stringify(stats));
const S=10000n, W=(a,b,c,allow)=>{
 const [x,y,t]=[a,b,c].sort((a,b)=>a>b?-1:a<b?1:0);
 const p=x*y,q=t*(x+y);
 return p>=q?x+y<=allow:(p+q)**2n<=4n*p*t*allow;
};
const a=5600n,b=4940n,d=1730n,F=19353n,K=28480n,dk=2990n;
A(W(10000n,10000n,10000n,K-2n*dk));A(W(2n*S-dk,S,S,K));
A(W(2n*b,b,a,F-2n*d));A(W(2n*a-d,2n*b,b,F));
A(8n*S+17n*(S-a)<=8n*F);
A(S*S+(K-S)*(S-b)<=S*F);
A(a+2n*d<F&&2n*a-d<F);
console.log("exact rational cutting/peeling budget PASS");
