'use strict';
const assert=require('node:assert/strict');
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
function independent(A,m){return A.every((v,i)=>!(m>>i&1)||!(v&m));}
const maskCache={}; function masks(n,k){const key=n*13+k;if(maskCache[key])return maskCache[key];const out=[];for(let i=0;i<1<<n;i++)if(pop(i)===k)out.push(i);return maskCache[key]=out;}
function colors(A){
 let c=A.map(pop),prev=-1;
 while(true){
  const sig=A.map((v,i)=>[c[i],...c.filter((_,j)=>v>>j&1).sort((a,b)=>a-b)].join(','));
  const uni=[...new Set(sig)].sort();
  c=sig.map(s=>uni.indexOf(s));
  if(uni.length===prev)return [uni.join(';')+'|'+c.slice().sort((a,b)=>a-b).join(','),c];
  prev=uni.length;
 }
}
function equivalent(A,B,ca,cb){
 const n=A.length, image=Array(n).fill(-1);let used=0;
 function rec(left){
  if(left===0)return true;
  let q=-1, choices=0,best=Infinity;
  for(let i=0;i<n;i++)if(image[i]<0){
   let cmp=0;
   for(let j=0;j<n;j++)if(cb[j]===ca[i]&&!(used>>j&1)){
    let ok=true;
    for(let k=0;k<n;k++)if(image[k]>=0&&((A[i]>>k&1)!==(B[j]>>image[k]&1))){ok=false;break;}
    if(ok)cmp|=1<<j;
   }
   const count=pop(cmp);if(count===0)return false;
   if(count<best){best=count;choices=cmp;q=i;if(best===1)break;}
  }
  for(let s=choices;s;s&=s-1){
   const bit=s&-s,j=31-Math.clz32(bit);
   image[q]=j;used|=bit;
   if(rec(left-1))return true;
   image[q]=-1;used^=bit;
  }
  return false;
 }
 return rec(n);
}
function atlas(limit){
 const out=[[[]]];
 for(let size=1;size<=limit;size++){
  const buckets=new Map(),next=[];
  const f=masks(size-1,4);
  for(const A of out[size-1]){
   const I4=f.filter(m=>independent(A,m));
   const d=A.map(pop);
   for(let N=0;N<1<<(size-1);N++){
    if(pop(N)>4||!independent(A,N)||d.some((a,j)=>a===4&&(N>>j&1))||I4.some(i=>!(i&N)))continue;
    const G=A.map((v,i)=>v|((N>>i&1)<<(size-1))).concat(N);
    const [key,c]=colors(G);
    let b=buckets.get(key);if(!b){b=[];buckets.set(key,b);}
    if(b.some(([H,h])=>equivalent(G,H,c,h)))continue;
    b.push([G,c]);next.push(G);
   }
  }
  out.push(next);
 }
 return out;
}
const bonusAt=[0,0,3,6,12,18,25,32,43,54];
const minPenalty=[17,24,34,44,57,70,84,98,116,134];
for(let h=0;h<10;h++)assert.equal(bonusAt[h],Math.min(...minPenalty.map((x,j)=>j>=h?x-17-7*j:Infinity)));
const G=atlas(12);
assert.deepEqual(G.map(L=>L.length),[1,1,2,3,7,13,32,71,179,290,313,105,12]);

const J4=masks(12,4),profiles={},cache=new Map();
function badColorability(a,F) {
 const V=Array.from({length:12},(_,i)=>i).filter(i=>F>>i&1);
 const L=V.map(i=>V.reduce((m,j,h)=>m|((a[i]>>j&1)<<h),0));
 const [key,c]=colors(L);let B=cache.get(key);if(!B){B=[];cache.set(key,B);}
 for(const [H,h,r] of B)if(equivalent(L,H,c,h))return r;
 const E=[];for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++)if(L[i]>>j&1)E.push((1<<i)|(1<<j));
 const result=E.length>0&&hasUnsat(E,L.length);
 B.push([L,c,result]);return result;
}
function hasUnsat(E,n){
 const k=E.length,N=1<<k,full=N-1;
 const clauses=Array.from({length:1<<n},(_,x)=>{let R=0,B=0;E.forEach((e,i)=>{if((x&e)===e)R|=1<<i;if(!(x&e))B|=1<<i;});return [R,B];});
 for(let x=0;x<N/2;x++){if(!clauses.some(([r,b])=>!(r&x)&&!(b&(full^x))))return true;}
 return false;
}

function process(a,F,X,delta,record){
 const active=F|X,p=pop(active)-3,k=29-p,d=a.map(pop),J=J4.filter(m=>(m&active)===m&&independent(a,m)&&pos(m).every(i=>d[i]));
 const ed=[]; for(let i=0;i<12;i++)if(F>>i&1) for(let j=i+1;j<12;j++)if((F&a[i])>>j&1)ed.push([i,j]);
 function oldPass(){
 for(const w of J){let K=0,I=0,M=0,Hwing=0,bonus=0;
  for(let i=0;i<12;i++){if(w>>i&1){K+=pop(a[i]&(active^w));I+=pop(a[i]&~active);Hwing+=d[i];bonus+=bonusAt[d[i]]}else if(active>>i&1) M+=4-d[i];}
  const H=Math.max(Hwing,5*p-33+K+M+2*I+delta),E=Math.floor((1166-7*k-H)/2);
  if(17*k+7*H+bonus>33*E-15794)return true;
 }
 return false;
 }
 if(oldPass()||!badColorability(a,F))return null;
 const A=a.map((v,i)=>F>>i&1?v&F:0);
 const counts=[0,0,0,0];
 function step(e){
  if(e!==ed.length){
    const [i,j]=ed[e];
    step(e+1);
    if(pop(A[i])>2&&pop(A[j])>2){A[i]^=1<<j;A[j]^=1<<i;step(e+1);A[i]^=1<<j;A[j]^=1<<i;}
    return;
  }
  counts[0]++;
  const c=A.map(pop),haz=c.some((v,i)=>v===4&&c.filter((w,j)=>w===2&&(A[i]>>j&1)).length<=1);
  if(haz)counts[1]++;
  let needed=Infinity;
  for(const w of J){
   let K=0,I=0,M=0,Hwing=0,bonus=0;
   for(let i=0;i<12;i++){if(w>>i&1){
     K+=pop(a[i]&(active^w));const iw=pop(a[i]&(((F>>i&1)?F&~A[i]:0)|~active));I+=iw;
     const hh=d[i]+iw+(!(F>>i&1)?1:0); Hwing+=hh; if(hh>9)return; bonus+=bonusAt[hh];
   }else if(active>>i&1) M+=4-d[i]+pop(a[i]&F&~A[i]&~w)*((F>>i&1)?1:0);}
   for(let dd=delta;dd<needed&&dd<=35;dd++){
    const H=Math.max(Hwing,5*p-33+K+M+2*I+dd),E=Math.floor((1166-7*k-H)/2);
    if(17*k+7*H+bonus>33*E-15794){needed=dd;break;}
   }
   if(needed<=delta)return;
  }
  if(!badColorability(A,F))return;
  record(A,needed); countTail();
  function countTail(){counts[2]++;if(haz)counts[3]++;}
 }
 step(0);
 return counts;
}


const pos=x=>Array.from({length:12},(_,i)=>i).filter(i=>x>>i&1);

function compact(A,F){return pos(F).map(u=>pos(F).reduce((m,v,i)=>m|((A[u]>>v&1)<<i),0));}
const todo=[8,9,10];let tableau={};
for(const f of todo){
 if(!Number.isSafeInteger(f))continue;
 const types=[];
 let raw=0, counts=[0,0,0,0];
 const base=f===9?2:0;
 const hazardCount=new Map();
 for(let n=f;n<=12;n++)for(const word of G[n]){
  const a=word.concat(Array(12-n).fill(0)),d=a.map(pop);
  if(d.slice(0,n).some(x=>x===0))continue;
  for(const F of masks(n,f)){
   if(a.some((v,i)=>(F>>i&1)&&pop(v&F)<2))continue;
   const rest=4095^F;
   for(let X=rest;;X=(X-1)&rest){
    const out=process(a,F,X,base,(A,t)=>{
     const L=compact(A,F), [key,c]=colors(L), lp=L.map(pop),hz=lp.some((v,i)=>v===4&&lp.filter((x,j)=>x===2&&(L[i]>>j&1)).length<2);
     const e=types.find(pair=>pair.key===key&&equivalent(L,pair.L,c,pair.c));
     if(e)e.t=Math.max(e.t,t);else types.push({L,c,key,t,hz});
     if(hz)hazardCount.set(t,(hazardCount.get(t)||0)+1);
    });
    if(out){raw++;out.forEach((x,i)=>counts[i]+=x);}
    if(!X)break;
   }
  }
 }
 const catalogue=types.map(x=>x.L); tableau[f]=catalogue; console.log('F-link types at degree',f,catalogue.length);
}


assert.deepEqual([8,9,10].map(f=>tableau[f].length),[7,49,189]);
const reduced={};
for(const f of [9,10])reduced[f]=tableau[f].filter(A=>!A.some((a,i)=>pop(a)===4&&A.some((b,j)=>i<j&&pop(b)===4&&pop(a&b)>=13-f)));
assert.deepEqual([9,10].map(f=>reduced[f].length),[46,121]);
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
assert.deepEqual(tripleHighShape,[0,0,1,1,1,1]);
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
assert.deepEqual(twin,[[2,1],[2,1]]);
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

const P=(A,d)=>A.map((x,i)=>pop(x)===d?i:-1).filter(i=>i>=0);
const cot=tableau[8].filter(A=>P(A,2).length===6);
assert.equal(cot.length,1);
const A=cot[0], L=P(A,2), H=P(A,4), M=H.reduce((s,i)=>s|1<<i,0);
assert.equal(H.length,2);
assert(L.every(i=>L.filter(j=>A[i]>>j&1).length<=1));
const N=L.filter(i=>pop(A[i]&M)<2);
for(const i of N)for(const j of N)if(i<j)assert.equal((A[i]&A[j])&~M,0);
const lowOne=reduced[9].filter(A=>P(A,4).length===2&&P(A,2).length===1);
assert.equal(lowOne.length,5);
assert(lowOne.every(A=>!(A[P(A,4)[0]]>>P(A,4)[1]&1)));
const h2=(f,i)=>reduced[f].filter(A=>P(A,4).length===i&&!P(A,2).length);
const AT=h2(9,3).filter(A=>P(A,4).some(i=>P(A,4).some(j=>A[i]>>j&1)));
assert.deepEqual(AT,[[240,176,448,448,259,259,13,15,60]]);
const BT=h2(9,1), CT=h2(10,2).filter(A=>A[P(A,4)[0]]>>P(A,4)[1]&1);
assert.deepEqual([AT.length,BT.length,CT.length],[1,2,5]);
assert.equal(AT[0][4],AT[0][5]);assert.equal(AT[0][2],AT[0][3]);
console.log("six-low ordinary slot checks passed; f9 h2/l1 rows",lowOne.length,"adjacent highs 0");
console.log("last exceptional chart counts",AT.length,BT.length,CT.length);
console.log("PASS analytic branch receipts; low-5-cycle terminal is separate");
