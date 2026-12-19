'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs');
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
const pos=x=>Array.from({length:12},(_,i)=>i).filter(i=>x>>i&1);
const tableau={};
for(const f of [8,9,10]){
 const R=JSON.parse(fs.readFileSync(process.argv[2]+'/ATLAS-'+f+'.log'));
 tableau[f]=R.types.filter(t=>t.maxThreshold==='inf'||t.maxThreshold>4-2*(f-8)).map(t=>t.adj);
}
assert.deepEqual([8,9,10].map(f=>tableau[f].length),[7,53,567]);
const reduced={};
for(const f of [9,10])reduced[f]=tableau[f].filter(A=>!A.some((a,i)=>pop(a)===4&&A.some((b,j)=>i<j&&pop(b)===4&&pop(a&b)>=13-f)));
assert.deepEqual([9,10].map(f=>reduced[f].length),[49,384]);
assert.deepEqual([9,10].map(f=>Math.max(...reduced[f].map(A=>A.filter(x=>pop(x)===4).length))),[3,5]);
const residues=reduced[9].filter(A=>A.filter(x=>pop(x)===4).length===3&&!A.some(x=>pop(x)===2)).map(A=>{
 const V=A.reduce((s,x,i)=>s|(pop(x)===4?1<<i:0),0);
 return pos(V).reduce((s,i)=>s+pop(A[i]&V),0)/2;
}).sort((a,b)=>a-b);
assert.deepEqual(residues,[0,1]);
let triple=0,fold=0,two=[];
for(const A of tableau[8]){
 const d=A.map(pop),lo=pos(d.reduce((s,x,i)=>s|(x===2?1<<i:0),0));
 const hi=d.reduce((s,x,i)=>s|(x===4?1<<i:0),0);
 assert(lo.length%2===0);
 for(const i of lo)for(const j of lo)for(const k of lo)if(i<j&&j<k&&new Set([A[i],A[j],A[k]]).size===3&&pop(A[i]|A[j]|A[k])===3)triple++;
 if(lo.length===4&&hi){
  const v=lo.filter(i=>pop(A[i]&hi)!==2);
  assert.equal(v.length,2);assert.equal(A[v[0]]&A[v[1]],0);fold++;
 }
 if(lo.length===4&&!hi){
  assert(lo.every(i=>lo.filter(j=>A[i]>>j&1).length<=1));
  two.push(lo.reduce((s,i)=>s+lo.filter(j=>A[i]>>j&1).length,0)/2);
 }
}
assert.equal(triple,0);assert(fold>0);assert.deepEqual(two.sort(),[0,2]);
console.log("adjacent protected-wing gate: degree nine",reduced[9].length,"degree ten",reduced[10].length);
console.log("degree-nine three-high zero-low induced high-edge counts",JSON.stringify(residues));
console.log("ordinary triple low-neighborhood obstruction and four-low controls: PASS");

const tripleHighShape=reduced[9].filter(A=>A.filter(x=>pop(x)===4).length===3).map(A=>{
 const H=A.reduce((m,x,i)=>m|(pop(x)===4?1<<i:0),0);
 return pos(H).reduce((s,i)=>s+pop(A[i]&H),0)/2;
}).sort((a,b)=>a-b);
assert.deepEqual(tripleHighShape,[0,0,1,1,1,1,1,1]);
const twin=[];
for(const f of [9,10]){
 let all=0, nonhigh=0;
 for(const A of reduced[f])for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
  const k=A.filter(x=>x===((1<<i)|(1<<j))).length;
  all=Math.max(all,k);
  if(pop(A[i])<4&&pop(A[j])<4)nonhigh=Math.max(nonhigh,k);
 }
 twin.push([all,nonhigh]);
}
assert.deepEqual(twin,[[2,1],[2,2]]);
let h4=0, midMatching=0;
for(const A of tableau[8]){
 const d=A.map(pop),L=pos(d.reduce((m,x,i)=>m|(x===2?1<<i:0),0)),H=d.reduce((m,x,i)=>m|(x===4?1<<i:0),0);
 if(L.length===2&&!H){
  const [i,j]=L, X=pos(A[i]),Y=pos(A[j]);
  assert.equal(A[i]&A[j],0);
  assert(X.every(x=>pop(A[x]&A[j])===1)&&Y.every(x=>pop(A[x]&A[i])===1));
  midMatching++;
 }
 if(L.length!==4||!H)continue;h4++;
 assert(L.every(i=>L.every(j=>!(A[i]>>j&1))));
 const N=L.filter(i=>pop(A[i]&H)!==2);
 assert.equal(N.length,2);
 const p=N.map(i=>{const B=pos(A[i]);assert.deepEqual(B.map(j=>d[j]).sort(),[3,4]);return B.find(j=>d[j]===3);});
 assert(p[0]!==p[1]&&(A[p[0]]>>p[1]&1));
}
assert.equal(h4,1);assert.equal(midMatching,1);
console.log("degree-nine three-high induced edges",JSON.stringify(tripleHighShape));
console.log("max repeated low slots [all, no high parent] at f9/f10",JSON.stringify(twin));
console.log("four-low/high independent low slots and adjacent mid partners; no-high two-low witness matching checked");
console.log("PASS local receipts for no-exception-high exclusion");

const count=(A,t)=>A.filter(x=>pop(x)===t).length;
const p=(A,t)=>A.map((x,i)=>pop(x)===t?i:-1).filter(i=>i>=0);
const six=tableau[8].filter(A=>count(A,2)===6);
assert.equal(six.length,1);
assert(six.every(A=>p(A,2).every(i=>p(A,2).filter(j=>A[i]>>j&1).length<=1)));
const no2=tableau[8].filter(A=>count(A,4)===0&&count(A,2)===2);
assert.deepEqual(no2,[[168,112,224,65,130,7,14,21]]);
for(const i of [3,4]){const W=pos(no2[0][i]);assert.equal(no2[0][W[0]]&no2[0][W[1]],1<<i);}
const no4=tableau[8].filter(A=>count(A,4)===0&&count(A,2)===4);
assert(no4.every(A=>p(A,2).every(i=>p(A,2).filter(j=>A[i]>>j&1).length<=1)));
const isoM=no4.filter(A=>p(A,2).some(i=>p(A,2).some(j=>A[i]>>j&1)));
assert.deepEqual(isoM,[[40,80,224,193,130,5,14,28]]);
const L=p(isoM[0],2),Lm=L.reduce((x,i)=>x|1<<i,0);
assert.equal(new Set(L.map(i=>isoM[0][i]&~Lm)).size,4);
const hi2=tableau[8].filter(A=>count(A,4)===2&&count(A,2)===2);
assert.equal(hi2.length,1);
const u=hi2[0],v=p(u,4), P=pos(u[v[0]]&~u[v[1]]),Q=pos(u[v[1]]&~u[v[0]]);
assert.equal(P.length,2);assert.equal(Q.length,2);assert(P.every(i=>Q.every(j=>u[i]>>j&1)));
const pat=reduced[9].filter(A=>count(A,4)===3&&count(A,2)===0&&p(A,4).some(i=>p(A,4).some(j=>A[i]>>j&1)));
assert.deepEqual(pat,[[240,176,448,448,259,259,13,15,60]]);
assert.deepEqual(pos(pat[0][0]&~pat[0][8]&~(1<<7)),[6]);
assert.deepEqual(pos(pat[0][7]&~pat[0][8]&~1),[1]);
const ns=[];
for(let D=0;D<=1;D++)for(let P0=D?2:0;P0<=2;P0++)for(let q=0;q<=6;q+=2)for(let r=0;r<=3;r++){
 if(q/2+r>D+2||(!q&&r)||2*P0+4+q>11)continue;
 const H=2*P0+3*q/2+r+2, b=2*(P0+q+r)-D;
 ns.push([D,P0,q,r,H-b]);
}
for(const t of ns.filter(x=>x[0]===1))assert(t[2]<=2);
console.log("X2 degree/high/bridge arithmetic profiles",ns.length);
console.log("X2 ordinary six-low, witness matching, exact endpoint markings and K2,2: PASS");
console.log("PASS high/high path local atlas receipts");
