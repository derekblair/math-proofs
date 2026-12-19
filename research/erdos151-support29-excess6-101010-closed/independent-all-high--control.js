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





const p=x=>x.toString(2).replaceAll('0','').length;
const low=tableau[8].filter(W=>W.every(x=>p(x)<4)).map(W=>W.join(',')).sort();
assert.deepEqual(low,[[48,144,96,192,67,133,28,42],[40,80,224,193,130,5,14,28],[168,112,224,65,130,7,14,21],[56,112,224,193,131,7,14,28]].map(W=>W.join(',')).sort());
const pick=k=>tableau[10].filter(W=>W.filter(x=>p(x)===4).length===k);
assert.deepEqual(pick(5),[[720,480,448,640,257,514,7,15,534,297]]);
assert.deepEqual(pick(10),[[240,240,960,960,771,771,15,15,60,60]]);
assert.equal(pick(6).length,1);
for(const W of pick(6)){
 const H=W.reduce((m,x,i)=>m|(p(x)===4?1<<i:0),0);
 for(const j of pos(H)){
  const C=H^(1<<j);assert(!pos(C).every(i=>p(W[i]&C)===2));
 }
}
console.log('PASS regenerated double-C5 chart inputs; f10 h6 has no high-slot C5');

const W=pick(10)[0], ids=[...Array(10).keys()],sq=[0,1,2,3];
const adj=(i,j)=>W[i]>>j&1;
const c4=(i,j)=>+((i-j+4)%2===1);
function literal(A){return A.every((u,i)=>A.every((v,j)=>adj(u,v)===c4(i,j)));}
let align=[];
function scan(a){if(a.length===4){if(literal(a))align.push(a);return;}for(const i of ids)if(!a.includes(i))scan(a.concat(i));}
scan([]);assert.equal(align.length,200);
function cross(a,b){return a.reduce((n,u,i)=>b.reduce((q,v,j)=>q|(adj(u,v)<<(4*i+j)),n),0);}
const patterns=new Set();
for(const a of align)for(const b of align)if(!a.some(i=>b.includes(i)))patterns.add(cross(a,b));
const least=[];
for(let s=0;s<1024;s++)if(p(s)===4&&pos(s).every(u=>p(W[u]&s)===2)){
 const start=pos(s)[0],ends=pos(W[start]&s);
 const Q=ends.map(u=>[start,u,pos(W[u]&s&~(1<<start))[0],ends.find(x=>x!==u)]);
 const all=Q.flatMap(t=>sq.map(i=>t.slice(i).concat(t.slice(0,i))));
 assert(all.every(literal));least.push([s,all]);
}
const alt=new Set();
for(const [X,A] of least)for(const [Y,B] of least)if(!(X&Y))for(const a of A)for(const b of B)alt.add(cross(a,b));
assert.deepEqual([...patterns].sort((a,b)=>a-b),[...alt].sort((a,b)=>a-b));
assert.equal(patterns.size,28);
const row=(M,i)=>p((M>>(4*i))&15),col=(M,i)=>sq.reduce((n,j)=>n+(M>>(4*j+i)&1),0);
let live=0,balanced=0;
for(const a of patterns)for(const b of patterns)for(const c of patterns){
 const M=[a,b,c];
 const edge=(x,y,i,j)=>x<y?M[x+y-1]>>(4*i+j)&1:M[x+y-1]>>(4*j+i)&1;
 let good=true;
 for(let x=0;x<3;x++)for(let y=x+1;y<3;y++){
  const z=3-x-y;
  for(const i of sq)for(const j of sq)if(edge(x,y,i,j)){
   const k=sq.filter(u=>edge(x,z,i,u)&&edge(y,z,j,u)).length;
   if(k<1||k>2)good=false;
  }
 }
 if(!good)continue;
 live++;
 if(sq.some(i=>row(a,i)!==row(b,i)||col(a,i)!==row(c,i)||col(b,i)!==col(c,i)))continue;
 balanced++;
 for(const D of M)assert([1285,2570,20560,41120].includes(D));
}
assert.equal(live,72);assert.equal(balanced,8);
const regular=tableau[8].filter(r=>r.filter(x=>p(x)===4).length===2);
assert.equal(regular.length,3);
for(const X of regular){
 const H=ids.slice(0,8).filter(i=>p(X[i])===4),[a,b]=H,T=X[a]&X[b];
 const A=pos(X[a]&~T),B=pos(X[b]&~T);
 assert.equal(A.length,2);assert.equal(B.length,2);
 assert(A.every(i=>B.some(j=>X[i]>>j&1)));assert(B.every(i=>A.some(j=>X[i]>>j&1)));
 const L=A.concat(B).filter(i=>p(X[i])===2);
 if(L.length===2)assert.equal(X[L[0]]&1<<L[1],0);
 if(L.length===4)assert(A.every(i=>B.filter(j=>X[i]>>j&1).length===1)&&B.every(i=>A.filter(j=>X[i]>>j&1).length===1));
}
console.log('PASS triple-C4 local matrices',patterns.size,live,balanced,'all balanced matrices are opposite-half K2,2');
