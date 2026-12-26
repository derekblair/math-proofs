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
const todo=[8,10];let tableau={};
for(const f of todo){
 if(!Number.isSafeInteger(f))continue;
 const types=[];
 let raw=0, counts=[0,0,0,0];
 const base=6-2*(f-8);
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
 const catalogue=types.map(x=>x.L); tableau[f]=catalogue; const S={};for(const L of catalogue){const d=L.map(pop),k=d.filter(x=>x===4).length+','+d.filter(x=>x===2).length;S[k]=(S[k]||0)+1;} console.log('F-link types at degree',f,catalogue.length,JSON.stringify(S));
}




const calc=(W,d)=>W.reduce((X,a,i)=>X|(pop(a)===d?1<<i:0),0);
const sig=new Set(),sizes=new Set();let split=0;
for(const W of tableau[10]){
 const H=calc(W,4),L=calc(W,2);sig.add(pop(H)+':'+pop(L));
 for(let X=H;;X=(X-1)&H){
  if(pos(X).every(j=>pop(W[j]&X)===2)){
   sizes.add(pop(X));
   if(H===1023&&pop(X)===5&&pos(H^X).every(j=>pop(W[j]&(H^X))===2))split++;
  }
  if(!X)break;
 }
}
assert.deepEqual([...sig].sort(),['10:0','3:1','4:0','4:2','5:3','6:0']);
assert.deepEqual([...sizes].sort((a,b)=>a-b),[0,4,5]);
assert.equal(split,32);
const ij=[[0,1],[0,2],[1,2]], survivors=[];
for(const a of sizes)for(const b of sizes)for(const c of sizes){
 const P=a+b+c,part=[a,b,c];
 for(let w=0;w<64;w++){
  const S=part.map((_,j)=>w>>(2*j)&3);
  if(S.some((s,j)=>s&&part[j]))continue;
  const h=[a+b,a+c,b+c],l=[0,0,0];
  for(let j=0;j<3;j++)for(const i of ij[j]){h[i]+=Number(S[j]===3);l[i]+=Number(S[j]===1);}
  if(!h.every((v,i)=>sig.has(v+':'+l[i])))continue;
  const H=2*P+S.filter(x=>x===3).length,L=P+S.filter(x=>x===1).length;
  if(H>=L&&(H-L)%3===0)survivors.push([part,S,H,L]);
 }
}
assert.deepEqual(survivors,[[[5,5,5],[0,0,0],30,15]]);
console.log('PASS degree10 signatures and induced 2-regular high shapes',JSON.stringify([...sig].sort()),JSON.stringify([...sizes].sort((a,b)=>a-b)));
console.log('PASS unordered C5/C5 partitions in all-high chart',split/2);
console.log('PASS only 18-vertex saturation terminal remains',JSON.stringify(survivors));
const shapes=new Map();
function form(W,X){
 const out=[];
 while(X){
  let C=X&-X;
  for(;;){const d=pos(C).reduce((m,j)=>m|(W[j]&X),C);if(d===C)break;C=d;}
  out.push([pop(C),pos(C).reduce((n,j)=>n+pop(W[j]&C),0)/2]);X^=C;
 }
 out.sort(([a,b],[c,d])=>a-c||b-d);
 assert(out.every(([n,d])=>d===n-1||d===n&&n>=4));
 return [out.map(x=>x.join(':')).join(',')||'empty',out.reduce((x,[n])=>x+n,0),out.reduce((x,[,d])=>x+d,0)];
}
const byHigh=new Map();
for(const T of sig){const [h,l]=T.split(':').map(Number);if(!byHigh.has(h))byHigh.set(h,[]);byHigh.get(h).push(l);}
for(const W of tableau[10]){
 const H=calc(W,4);
 for(let X=H;;X=(X-1)&H){
  if(pos(X).every(j=>pop(W[j]&X)<=2)){const [q,...r]=form(W,X);shapes.set(q,r);}
  if(!X)break;
 }
}
assert.equal(shapes.size,18);
let count=0;const words=new Set(),si=[...shapes.entries()];
for(const [a,[na,da]] of si)for(const [b,[nb,db]] of si)for(const [c,[nc,dc]] of si){
 const n=[na,nb,nc],r=[a,b,c],P=na+nb+nc,d=da+db+dc;
 if(n.filter(Boolean).length<2||P-d>1)continue;
 for(let t=0;t<64;t++){
  const S=r.map((_,j)=>t>>(2*j)&3);
  if(S.some((x,j)=>x&&n[j]))continue;
  const h=[na+nb,na+nc,nb+nc],l=[0,0,0];
  for(let j=0;j<3;j++)for(const i of ij[j]){h[i]+=Number(S[j]===3);l[i]+=Number(S[j]===1);}
  const x=S.filter(s=>s===3).length,k=S.filter(s=>s===1).length,delta=x+d-k-1;
  if(delta<0||delta%3)continue;
  const need=h.map((z,j)=>Math.min(...(byHigh.get(z)||[]).filter(l0=>l0>=l[j]).map(l0=>l0-l[j])));
  if(need.reduce((a,b)=>a+b,0)>1)continue;
  assert.equal(P-d,1);
  assert.equal(r.flatMap(x=>x.split(',')).filter(x=>x!=='empty'&&x.split(':')[0]-x.split(':')[1]===1).join(''),'1:0');
  count++;
  words.add(r.map((q,j)=>q+'@'+S[j]).sort().join('|'));
 }
}
assert.equal(count,9);
assert.deepEqual([...words].sort(),['1:0,4:4@0|5:5@0|empty@3','1:0@0|5:5@0|5:5@0']);
console.log('PASS one-spare exact signed groups',count,JSON.stringify([...words].sort()));
const twins=tableau[8].map(W=>[W,calc(W,2),calc(W,4)]);
for(const [W,L,H] of twins)for(const i of pos(L))for(const j of pos(L))if(i<j&&W[i]===W[j])assert.equal(W[i],H);
const six=tableau[10].filter(W=>pop(calc(W,4))===6);assert.equal(six.length,1);
for(const W of six)for(const j of pos(calc(W,4))){
 const X=calc(W,4)^(1<<j);
 assert(!pos(X).every(k=>pop(W[k]&X)===2));
}
{const SCOUNT=2;let count=0;const words=new Set();
for(const [a,[na,da]] of si)for(const [b,[nb,db]] of si)for(const [c,[nc,dc]] of si){
 const n=[na,nb,nc],r=[a,b,c],P=na+nb+nc,d=da+db+dc;
 if(n.filter(Boolean).length<2||P-d>SCOUNT)continue;
 for(let t=0;t<64;t++){
  const S=r.map((_,j)=>t>>(2*j)&3);
  if(S.some((x,j)=>x&&n[j]))continue;
  const h=[na+nb,na+nc,nb+nc],l=[0,0,0];
  for(let j=0;j<3;j++)for(const i of ij[j]){h[i]+=Number(S[j]===3);l[i]+=Number(S[j]===1);}
  const x=S.filter(s=>s===3).length,k=S.filter(s=>s===1).length,delta=x+d-k-SCOUNT;
  if(delta<0||delta%3)continue;
  const need=h.map((z,j)=>Math.min(...(byHigh.get(z)||[]).filter(l0=>l0>=l[j]).map(l0=>l0-l[j])));
  if(need.reduce((a,b)=>a+b,0)>SCOUNT)continue;
  count++;
  words.add(r.map((q,j)=>q+'@'+S[j]).sort().join('|'));
 }
}
assert.equal(count,21);
assert.deepEqual([...words].sort(),['1:0,1:0,4:4@0|4:4@0|empty@0','1:0,1:0,4:4@0|4:4@0|empty@2','1:0,4:4@0|5:5@0|5:5@0','3:2@0|3:2@0|empty@3','5:5@0|5:5@0|empty@3']);
console.log('PASS two-spare exact signed groups',count,JSON.stringify([...words].sort()));
}

// Supplemental, independently checked necessary ledger for three spare lows.
const sixHigh=calc(six[0],4);
for(let X=sixHigh;X;X=(X-1)&sixHigh)if(pop(X)===4&&pos(X).every(i=>pop(six[0][i]&X)===2)){
 const Y=sixHigh^X;
 assert(pos(Y).every(i=>pop(six[0][i]&Y)===0));
}
assert.deepEqual([...shapes].filter(([key,[n]])=>n===6),[['1:0,1:0,4:4',[6,4]]]);
{
const exact=new Set();let count=0;
for(const [a,[na,da]] of si)for(const [b,[nb,db]] of si)for(const [c,[nc,dc]] of si){
 const n=[na,nb,nc],r=[a,b,c],P=na+nb+nc,d=da+db+dc,g=n.filter(Boolean).length;
 if(g<2||P-d>=3)continue; // Strict no-equality theorem.
 for(let t=0;t<64;t++){
  const S=r.map((_,j)=>t>>(2*j)&3);
  if(S.some((x,j)=>x&&n[j]))continue;
  const h=[na+nb,na+nc,nb+nc],l=[0,0,0];
  for(let j=0;j<3;j++)for(const i of ij[j]){h[i]+=Number(S[j]===3);l[i]+=Number(S[j]===1);}
  if(h.every(x=>x===10)||g===2&&h.includes(10))continue; // Saturation, two-group law.
  if(r.some((q,j)=>q.split(',').includes('5:5')&&ij[j].some(i=>h[i]===6)))continue;
  if(h.some((x,i)=>x===6&&ij.flatMap((pair,j)=>pair.includes(i)&&n[j]?[r[j]]:[]).sort().join('|')==='2:1|4:4'))continue;
  const x=S.filter(s=>s===3).length,k=S.filter(s=>s===1).length,delta=x+d-k-3;
  if(delta<0||delta%3)continue;
  const need=h.map((z,j)=>Math.min(...(byHigh.get(z)||[]).filter(l0=>l0>=l[j]).map(l0=>l0-l[j])));
  if(need.reduce((a,b)=>a+b,0)>3)continue;
  count++;
  exact.add(r.map((q,j)=>q+'@'+S[j]).sort().join('|'));
 }
}
assert.equal(count,6);
assert.deepEqual([...exact].sort(),['2:1@0|2:1@0|empty@3','3:2@0|3:2@0|empty@1']);
console.log('PASS three-spare exact signed groups',count,JSON.stringify([...exact].sort()));
}
