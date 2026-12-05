'use strict';
const assert=require('node:assert/strict');
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
function independent(A,m){return A.every((v,i)=>!(m>>i&1)||!(v&m));}
function masks(n,k){const out=[];for(let i=0;i<1<<n;i++)if(pop(i)===k)out.push(i);return out;}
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
function addIso(types,L) {
 const [key,c]=colors(L);
 const e=types.find(pair=>pair.key===key&&equivalent(L,pair.L,c,pair.c));
 if(e)return false;
 types.push({L,c,key});
 return true;
}
for(const [f,base] of [[8,0],[9,0],[10,-2],[11,-2],[12,-4]]){
 const types=[], cubic=[];
 let raw=0,counts=[0,0,0,0], maxT=-Infinity, high8=0,min4=Infinity,cubicAt0=0;
 for(let n=f;n<=12;n++)for(const word of G[n]){
  const a=word.concat(Array(12-n).fill(0)),d=a.map(pop);
  if(d.slice(0,n).some(x=>x===0))continue;
  for(const F of masks(n,f)){
   if(a.some((v,i)=>(F>>i&1)&&pop(v&F)<2))continue;
   const rest=4095^F;
   for(let X=rest;;X=(X-1)&rest){
    const out=process(a,F,X,base,(A,t)=>{
     const L=compact(A,F), lp=L.map(pop), h=lp.filter(q=>q===4).length;
     if(f>=9)maxT=Math.max(maxT,t);
     if(f===8){
      addIso(types,L);
      if(h&&t>8)high8++;
      if(h&&t>6){
       assert.equal(n,8);assert.equal(X,0);assert.deepEqual(a,A);
       addIso(cubic,L); // expected three rich high types; not cubic in f=8.
      }
     }else if(f===12&&t>0)min4=Math.min(min4,h);
     if(f>=9&&lp.every(q=>q===3)){
      addIso(cubic,L);
      if(t>0)cubicAt0++;
     }
    });
    if(out){raw++;out.forEach((x,i)=>counts[i]+=x);}
    if(!X)break;
   }
  }
 }
 assert.deepEqual([raw,counts],({
  8:[6029,[162338,0,18188,0]],9:[2068,[253029,26490,4264,2090]],
  10:[2889,[2317659,594131,19458,16905]],11:[296,[2931456,1156618,6397,6396]],
  12:[12,[2016154,1084382,5699,5699]]
 })[f]);
 if(f===8){
  assert.equal(types.length,7);assert.equal(high8,0); assert.equal(cubic.length,3);
  const W=Array.from({length:8},(_,i)=>(1<<((i+7)%8))|(1<<((i+1)%8))|(1<<((i+4)%8)));
  const cW=colors(W)[1]; let cw=0;
  for(const {L,c} of types){
   const p=L.map(pop),low=p.filter(x=>x===2).length,h=pos(p.reduce((m,x,i)=>x===4?m|(1<<i):m,0));
   assert(h.length===0||h.length===2);
   if(!h.length){
    if(p.every(x=>x===3)){++cw;assert(equivalent(L,W,c,cW));}
   }else{
    const [x,y]=h; assert.equal((L[x]>>y)&1,0);
    const I=pos(L[x]&L[y]);
    assert.equal(I.length,2); assert(I.every(i=>p[i]===2)); assert.equal(pop(L[x]|L[y]),6);
    for(const j of h){
     const k=pos(L[j]).filter(i=>p[i]===2).length;
     assert(k>=2); if(k===4)assert.equal(low,6);
    }
   }
   console.log('degree-eight F-link',L.join(','));
  }
  assert.equal(cw,1);
 }else{
  assert.equal(maxT,({9:5,10:3,11:3,12:4})[f]);
  if(f===10){assert.equal(cubic.length,4);for(const {L} of cubic)console.log('cubic degree-ten F-link',L.join(','));}
  else assert.equal(cubic.length,0);
  if(f===12)assert.equal(min4,4);
 }
 console.log('sieve',f,'delta',base,'raw',raw,'counts',counts.join(','),'max sufficient delta',f===8?'not universal':maxT,'cubic charts at delta zero',cubicAt0);
}
console.log('PASS local seven-type classification and support29 reductions');

// Inactive anchor: no actual F-link edges incident to the anchor.
const hist=new Map();let cnt=0;
for(let n=4;n<=12;n++)for(const word of G[n]){
 if(word.some(x=>!x))continue;
 const a=word.concat(Array(12-n).fill(0)),d=a.map(pop),J=J4.filter(w=>w<(1<<n)&&independent(a,w));
 if(!J.length) continue;
 for(let X=0;X<=4095;X++) {
  const js=J; let best=Infinity, bestP=-1,failmax=0;
  for(const w of js){
   let K=0,I=0,M=0,Hwing=0,bonus=0;
   const j=pop(w&X),p=pop(X)-j,k=29-p;failmax=Math.max(failmax,j);
   for(let i=0;i<12;i++){
    if(w>>i&1) {
     K+=pop(a[i]&X);if(!(X>>i&1))continue;
     const ix=pop(a[i]&~X&~w);I+=ix;
     const h=pop(a[i]&~w)+ix+1;Hwing+=h;bonus+=bonusAt[h]??Infinity;
    }else if(X>>i&1)M+=4-d[i];
   }
   for(let dd=0;dd<best&&dd<=8;dd++){
    const H=Math.max(Hwing,5*p-29+2*j+K+M+2*I+dd),E=Math.floor((1166-7*k-H)/2);
    if(17*k+7*H+bonus>33*E-15794){best=dd;break;}
   }
  }
  cnt++;const key=[failmax,best].join(',');hist.set(key,(hist.get(key)||0)+1);
 }
}
assert.equal(cnt,3854336);
const expected=[[0,0,17736],[0,1,292],[0,2,32],[0,3,4407],[0,4,643],[0,5,152],[0,6,8],[1,0,227088],[1,1,4],[2,0,957217],[3,0,1681253],[4,0,965504]];
for(const [j,a,count] of expected) assert.equal(hist.get([j,a].join(',')),count);
assert.equal(hist.size,expected.length);
for(const [j,t,n] of expected)console.log('exterior: max active wings',j,'sufficient surplus',t,'placements',n);
console.log('PASS exterior anchor sieve');
