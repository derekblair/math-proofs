"use strict";
const assert=require("node:assert/strict");
let lightBoxes=0,heavyBoxes=0,livePairZeros=0,strictAxisShrinks=0,axisMassChecks=0;
let state=24326,cases=0,coarseLive=0,residLive=0,nonzero=0,zeroLive=0,boxCount=0;
function rng(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state>>>19;}
const range=n=>Array.from({length:n},(_,i)=>i);
function perm(n){const a=range(n);for(let i=n-1;i>0;i--){const j=rng()%(i+1);[a[i],a[j]]=[a[j],a[i]]}return a;}
function cover(L,R,h,k){
 const out=[],stack=[[0,0,2**h]];
 while(stack.length){const [j,start,len]=stack.pop();
  if(start>=R||start+len<=L)continue;
  if(L<=start&&start+len<=R){out.push([j,start/len]);continue;}
  if(j<k){const w=len/2;stack.push([j+1,start,w],[j+1,start+w,w]);}
 }
 return out;
}
function cart(ls,i=0,p=[]){return i===ls.length?[p]:ls[i].flatMap(t=>cart(ls,i+1,[...p,t]));}
for(const n of [3,5,8])for(const d of [1,2,3])for(let seed=0;seed<45;seed++){
 const V=range(n), h=Math.ceil(Math.log2(n)), depth=seed%(h+1);
 const points=range(d).map(()=>perm(n));
 const iv=V.map(()=>range(d).map(()=>{const a=rng()%(n+1),b=rng()%(n+1);return [Math.min(a,b),Math.max(a,b)]}));
 const edges=range(5).flatMap(i=>range(5).filter(j=>i<j).map(j=>[i,j]));
 const F=new Map(edges.map(([i,j])=>[i*5+j,V.map(()=>V.map(()=>rng()%5-2))]));
 const ac=V.map(()=>V.map(()=>rng()%5!==0)),bd=V.map(()=>V.map(()=>rng()%5!==0));
 for(const x of V)for(const y of V){
  if(!ac[x][y])F.get(2)[x][y]=0;
  if(!bd[x][y])F.get(8)[x][y]=0;
 }
 const U=range(5).map(()=>V.map(()=>rng()%5-2));
 const fac=(i,j,a,b)=>F.get(i*5+j)[a][b];
 const ok=(a,b)=>iv[a].every(([L,R],i)=>L<=points[i][b]&&points[i][b]<R);
 const box=new Map(),hit=V.map(()=>V.map(()=>0));
 for(const a of V){
  for(const idx of cart(iv[a].map(([L,R])=>cover(L,R,h,depth)))){
   const key=JSON.stringify(idx);
   if(!box.has(key))box.set(key,{idx,rows:[]});
   box.get(key).rows.push(a);
  }
 }
 const P=[],MP=[],MR=[],massHit=V.map(()=>V.map(()=>0)),sideCut=seed%(n+1),full=new Map();
 for(const a of V)for(const idx of cart(iv[a].map(([L,R])=>cover(L,R,h,h)))){const key=JSON.stringify(idx);if(!full.has(key))full.set(key,{idx,rows:[]});full.get(key).rows.push(a);}
 for(const {idx,rows} of full.values()){
  const cols=V.filter(b=>idx.every(([j,x],i)=>Math.floor(points[i][b]/2**(h-j))===x));
  for(const a of rows)for(const b of cols){assert(ok(a,b));massHit[a][b]++;}
  if(Math.min(rows.length,cols.length)<=sideCut){for(const a of rows)for(const b of cols)MR.push([a,b]);}
  else MP.push([rows,cols]);
 }
 for(const a of V)for(const b of V)assert.equal(massHit[a][b],+ok(a,b));
 for(const {idx,rows} of box.values()){
  const cols=V.filter(b=>idx.every(([j,x],i)=>Math.floor(points[i][b]/2**(h-j))===x));
  for(const a of rows)for(const b of cols){assert(ok(a,b));hit[a][b]++;}
  P.push([rows,cols]);boxCount++;
 }
 const residual=[], slab=2**(h-depth);
 for(const a of V){
  const cand=new Set();
  for(let i=0;i<d;i++){
   const [L,R]=iv[a][i];if(L===R)continue;
   for(const b of V){const p=points[i][b],start=Math.floor(p/slab)*slab;
    if(L<=p&&p<R&&(start<L||start+slab>R))cand.add(b);
   }
  }
  for(const b of cand)if(ok(a,b)){assert.equal(hit[a][b],0);hit[a][b]++;residual.push([a,b]);}
 }
 for(const a of V)for(const b of V)assert.equal(hit[a][b],+ok(a,b));
 coarseLive+=P.reduce((s,[r,c])=>s+r.length*c.length,0);residLive+=residual.length;
 let literal=0,fast=0,mass=0,k4mas=0,k4lit=0;
 const light=[],heavy=[],reverse=[new Map(),new Map()];
 for(const [A,B] of MP){
  const X=A.flatMap(a=>V.filter(c=>ac[a][c]).map(c=>[a,c]));
  const Y=B.flatMap(b=>V.filter(d=>bd[b][d]).map(d=>[b,d]));
  if(X.length<A.length*n||Y.length<B.length*n)strictAxisShrinks++;
  X.forEach(([a,c])=>{const k=a*n+c;reverse[0].set(k,1+(reverse[0].get(k)||0));if(!fac(0,2,a,c))livePairZeros++;});
  Y.forEach(([b,d])=>{const k=b*n+d;reverse[1].set(k,1+(reverse[1].get(k)||0));if(!fac(1,3,b,d))livePairZeros++;});
  if(Math.max(X.length,Y.length)<=((Math.floor(seed/(n+1))%(n+1))*n))light.push([X,Y]);else heavy.push([A,B]);
 }
 lightBoxes+=light.length;heavyBoxes+=heavy.length;
 for(const m of reverse)for(const v of m.values()){assert(v<=(2*(h+1))**d);axisMassChecks++;}
 let mixed=0;
 for(const [X,Y] of light)for(const [a,c] of X)for(const [b,d] of Y)for(const e of V){
  const u0=U[0][a]*U[2][c]*fac(0,2,a,c),u1=U[1][b]*U[3][d]*fac(1,3,b,d);
  const xy=u0*u1*fac(0,3,a,d)*fac(1,2,b,c)*fac(2,3,c,d);
  const xe=fac(0,4,a,e)*fac(2,4,c,e)*U[4][e];
  const ye=fac(1,4,b,e)*fac(3,4,d,e);
  mixed+=xy*xe*ye;
 }

 for(const c of V)for(const e of V)for(const f of V){
  const triple=U[2][c]*U[3][e]*U[4][f]*fac(2,3,c,e)*fac(2,4,c,f)*fac(3,4,e,f);
  const side=(i,a)=>U[i][a]*fac(i,2,a,c)*fac(i,3,a,e)*fac(i,4,a,f);
  for(const a of V)for(const b of V)if(ok(a,b)){
   const w=edges.reduce((z,[i,j])=>i===0&&j===1?z:z*fac(i,j,[a,b,c,e,f][i],[a,b,c,e,f][j]),1)*[a,b,c,e,f].reduce((z,x,i)=>z*U[i][x],1);
   literal+=w;if(!w)zeroLive++;
  }
  for(const [rows,cols] of heavy)mixed+=triple*rows.reduce((z,a)=>z+side(0,a),0)*cols.reduce((z,b)=>z+side(1,b),0);
  for(const [a,b] of MR)mixed+=triple*side(0,a)*side(1,b);
  for(const [rows,cols] of MP)mass+=triple*rows.reduce((z,a)=>z+side(0,a),0)*cols.reduce((z,b)=>z+side(1,b),0);
  for(const [a,b] of MR)mass+=triple*side(0,a)*side(1,b);
  if(f===0){
   const w2=U[2][c]*U[3][e]*fac(2,3,c,e);
   const tw=(i,a)=>U[i][a]*fac(i,2,a,c)*fac(i,3,a,e);
   for(const a of V)for(const b of V)if(ok(a,b))k4lit+=w2*tw(0,a)*tw(1,b);
   for(const [rows,cols] of MP)k4mas+=w2*rows.reduce((z,a)=>z+tw(0,a),0)*cols.reduce((z,b)=>z+tw(1,b),0);
   for(const [a,b] of MR)k4mas+=w2*tw(0,a)*tw(1,b);
  }
  for(const [rows,cols] of P)fast+=triple*rows.reduce((z,a)=>z+side(0,a),0)*cols.reduce((z,b)=>z+side(1,b),0);
  for(const [a,b] of residual)fast+=triple*side(0,a)*side(1,b);
 }
 assert.equal(fast+0,literal+0);assert.equal(mass+0,literal+0);assert.equal(mixed+0,literal+0);assert.equal(k4mas+0,k4lit+0);if(fast)nonzero++;cases++;
}
assert(nonzero&&coarseLive&&residLive&&zeroLive&&lightBoxes&&heavyBoxes&&livePairZeros&&strictAxisShrinks&&axisMassChecks);
console.log(JSON.stringify({lightBoxes,heavyBoxes,livePairZeros,strictAxisShrinks,axisMassChecks}));
console.log(JSON.stringify({cases,coarseLive,residLive,nonzero,zeroLive,boxCount}));

let delCases=0, deletedLive=0, remainingLive=0, partialCases=0;
for(const n of [3,4,5])for(let trial=0;trial<48;trial++){
 const V=range(n), order=perm(n), iv=V.map(()=>{const a=rng()%(n+1),b=rng()%(n+1);return [Math.min(a,b),Math.max(a,b)]});
 const N=5*n, ed=Array.from({length:N},()=>Array(N).fill(false)),val=Array.from({length:N},()=>Array(N).fill(0)),u=range(N).map(()=>rng()%5-2);
 const part=i=>Math.floor(i/n);
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)if(part(i)!==part(j)){
  if(part(i)===0&&part(j)===1){const [L,R]=iv[i];ed[i][j]=L<=order[j-n]&&order[j-n]<R;val[i][j]=1;}
  else {ed[i][j]=(rng()%5)>0;val[i][j]=rng()%5-2;}
  ed[j][i]=ed[i][j];val[j][i]=val[i][j];
 }
 const count=(dom,skip=-1,restrict=null)=>{
  let ret=0,tup=[];
  function rec(k,sc){if(k===5){ret+=sc;return;}
    for(const x of dom[k]){let p=u[x];for(const y of tup){if(!ed[x][y]){p=0;break;}p*=val[x][y];}
     if(k===skip&&x!==restrict)continue;tup.push(x);rec(k+1,sc*p);tup.pop();
    }
  }
  rec(0,1); return ret+0;
 };
 const dom=range(5).map(i=>V.map(x=>i*n+x)),direct=count(dom), live=new Set(range(N));
 const delta=2*n+(trial%(n+1)), logs=[];
 while(true){
  const v=[...live].find(i=>[...live].filter(j=>ed[i][j]).length<=delta);
  if(v===undefined)break;
  const p=part(v);
  const sliced=dom.map((D,i)=>i===p?[v]:D.filter(x=>ed[v][x]));
  if(sliced.every(D=>D.length))deletedLive++;
  logs.push(count(sliced));live.delete(v);dom[p]=dom[p].filter(x=>x!==v);
 }
 const bo=dom[1].slice().sort((a,b)=>order[a-n]-order[b-n]);
 for(const a of dom[0]){const bits=bo.map(b=>Number(ed[a][b])).join("");assert(!/10+1/.test(bits));}
 const rem=count(dom); if(rem)remainingLive++;
 if(logs.length&&live.size)partialCases++;
 assert.equal((rem+logs.reduce((a,b)=>a+b,0))+0,direct);
 delCases++;
}
assert(deletedLive&&remainingLive&&partialCases);
console.log(JSON.stringify({delCases,deletedLive,remainingLive,partialCases}));
const S=10000n;
const W=(a,b,c,allow)=>{
 const z=[a,b,c].sort((a,b)=>a>b?-1:a<b?1:0),[x,y,t]=z;
 if(x*y>=t*(x+y))return x+y<=allow;
 const v=x*y+t*(x+y);
 return v*v<=4n*x*y*t*allow;
};
assert(W(20000n,14890n,10000n,35110n));
assert(40000n-4890n===35110n);
assert(W(14110n,10000n,10000n,25890n));
assert(30000n-4110n===25890n);
const [a,b,s,F]=[6134n,4829n,2406n,18217n];
assert(3n*b+a-s<=F&&3n*a+7n*b<=3n*F&&a<=2n*b);
assert(W(a+s,2n*b,b,F));
assert(8n*S+17n*(S-a)<=8n*F);
assert(S*S+(25890n-S)*(S-b)<=S*F);
console.log("all-dimensional dense, local K4 and asymmetric sparse budget PASS (exact cross products)");

const [a2,b2,s2,z2,F2]=[6200n,4918n,1995n,6680n,18076n];
assert(a2<=2n*b2);
assert(3n*b2+S-z2<=F2&&3n*a2+7n*b2<=3n*F2);
assert(W(z2,z2,b2,F2-a2+s2));
assert(W(a2+s2,2n*b2,b2,F2));
assert(8n*S+17n*(S-a2)<=8n*F2);
assert(S*S+(25890n-S)*(S-b2)<=S*F2);
console.log("cross-axis occurrence core exact rational budget PASS");
