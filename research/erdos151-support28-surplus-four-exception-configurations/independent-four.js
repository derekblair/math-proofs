'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs');
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
const pos=x=>Array.from({length:12},(_,i)=>i).filter(i=>x>>i&1);
const tableau={};
for(const f of [8,9,10]){
 const R=JSON.parse(fs.readFileSync(process.argv[2]+'/ATLAS-'+f+'.log'));
 tableau[f]=R.types.filter(t=>t.maxThreshold==='inf'||t.maxThreshold>4-2*(f-8)).map(t=>t.adj);
}
const ord=tableau[8], exc=tableau[9].filter(A=>!A.some((a,i)=>pop(a)===4&&A.some((b,j)=>i<j&&pop(b)===4&&pop(a&b)>=4)));
assert.equal(exc.length,49);
const slots=(A,d)=>A.map((x,i)=>pop(x)===d?i:-1).filter(i=>i>=0);
const key=(A)=>[slots(A,4).length,slots(A,2).length].join(',');
const subset=(xs)=>xs.reduce((m,j)=>m|1<<j,0);
const edges=(A,V)=>V.reduce((s,j)=>s+pop(A[j]&subset(V)),0)/2;
assert.deepEqual(ord.map(key).sort(),['0,0','0,2','0,4','0,4','2,2','2,4','2,6']);
for(const A of ord) {
 const H=slots(A,4), L=slots(A,2);
 if(H.length) {
  assert.equal(H.length,2);assert.equal(edges(A,H),0);
  const [h,i]=H, T=A[h]&A[i];
  assert.equal(pop(T),2);assert(pos(T).every(j=>L.includes(j)));
  assert.equal(pop(A[h]|A[i]),6);
  if(L.length===6) {
   const N=L.filter(i=>!(T>>i&1));
   assert.equal(edges(A,N),2);
   assert(N.every(i=>pop(A[i]&subset(N))===1));
  }
  if(L.length===4) {
   const N=L.filter(i=>!(T>>i&1));
   assert.equal(A[N[0]]&A[N[1]],0);
   assert(N.every(i=>pop(A[i]&subset(H))===1));
  }
 }
 for (const i of L) for(const j of L) if(i<j&&A[i]===A[j])assert.equal(A[i]&subset(H),A[i]);
 for (const i of L) for(const j of L) for(const k of L) if (i<j&&j<k&&new Set([A[i],A[j],A[k]]).size===3)assert.notEqual(pop(A[i]|A[j]|A[k]),3);
 if(key(A)==='0,2') {
  assert.equal(edges(A,L),0);
  const [i,j]=L;
  assert.equal(A[i]&A[j],0);
  assert(pos(A[i]).every(u=>pop(A[u]&A[j])===1));assert(pos(A[j]).every(u=>pop(A[u]&A[i])===1));
 }
 if(key(A)==='0,4') {
  assert([0,2].includes(edges(A,L)));
  assert(L.every(i=>pop(A[i]&subset(L))<=1));
  assert.equal(edges(A,slots(A,3)),edges(A,L)+2);
 }
}
assert.equal(Math.max(...exc.map(A=>slots(A,4).length)),3);
const thr=exc.filter(A=>slots(A,4).length===3).map(A=>edges(A,slots(A,4))).sort();
assert.equal(thr.length,8);assert(thr.every(x=>x<=1));console.log('three-high atlas induced edge counts',thr.join(','));
// For four independent labeled parents, count P-group matchings and the aggregate ledger.
let bags={}, cases=0;
const parentPairs=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)parentPairs.push([i,j]);
for (let k=0;k<3**6;k++) {
 let z=k,p=0,dmax=0;const h=[0,0,0,0];
 for (const [i,j] of parentPairs) {const n=z%3;z=(z-n)/3;p+=n;dmax+=+(n===2);h[i]+=n;h[j]+=n;}
 if(Math.max(...h)>3)continue;
 for(let d=0;d<=dmax;d++)for(let q=0;q+2*p<=12;q+=2)for(let r=0;r+q/2<=d;r++) {
  if(!q&&r)continue;
  const H=2*p+3*q/2+r, B=2*(p+q+r)-d, s=H-B;
  assert(s>=0&&s<=2);
  if(d===2){assert(p>=4);if(q===4)assert.equal(p,4);if(q===2)assert(p<=5);}
  if(q===0&&d===0)assert.equal(s,0);
  const g=[d,q,r,s].join(',');bags[g]=(bags[g]||0)+1;cases++;
 }
}
assert.deepEqual(Object.keys(bags).sort(),['0,0,0,0','1,0,0,1','1,2,0,0','2,0,0,2','2,2,0,1','2,2,1,0','2,4,0,0']);
console.log("protected degree-nine atlas",exc.length,"and seven ordinary receipt rows: PASS");
console.log("four independent parents: labeled capacity/ledger rows",cases,JSON.stringify(Object.fromEntries(Object.entries(bags).sort())));
console.log("PASS independent exceptional quartet local and integer controls");
