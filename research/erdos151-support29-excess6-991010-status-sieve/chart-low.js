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




const ord=tableau[8], exc=tableau[9];
assert.deepEqual(Object.values(tableau).map(A=>A.length),[7,4,19]);
assert.equal(exc.length,4);
const EF=[9,10,11], ne=EF.length;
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
  assert(L.every(t=>(T>>t&1)||pop(A[t]&subset(H))===1));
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
assert(exc.every(A=>edges(A,slots(A,4))===0));


const D=[9,9,10,10], E=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
const perm=[[0,1,2,3],[1,0,2,3],[0,1,3,2],[1,0,3,2]];
const idx=(i,j)=>E.findIndex(([u,v])=>u===Math.min(i,j)&&v===Math.max(i,j));
const status=(w,i,j)=>w[idx(i,j)];
const classes=new Map();
for(let word=0;word<4096;word++){
 const w=E.map((_,i)=>word>>>(2*i)&3);
 if(w.every(x=>x))continue;
 const bag=perm.map(p=>E.map(([i,j])=>status(w,p[i],p[j])).join(''));
 const k=bag.slice().sort()[0]; if(w.join('')===k)classes.set(k,w);
}
function fit(g,kind,edge){
 let X=[];
 const deg=g.map(pop);
 function dfs(k,U){
  if(k===kind.length)return true;
  for(let j=0;j<g.length;j++)if(!(U>>j&1)&&deg[j]===kind[k]&&X.every((t,a)=>!!(g[t]>>j&1)===edge(a,k))){
   X.push(j);if(dfs(k+1,U|1<<j))return true;X.pop();
  }
  return false;
 }
 return dfs(0,0);
}
function shape(g,S){
 const C=[];
 while(S){
  let x=S&-S;
  for(;;){let b=x;for(let i=0;i<g.length;i++)if(x>>i&1)x|=g[i]&S;if(x===b)break;}
  const n=pop(x),k=g.reduce((s,a,i)=>s+((x>>i&1)?pop(a&x):0),0)/2;
  assert(k===n-1||k===n&&n>=4);C.push([n,k]);S^=x;
 }
 return C.sort((a,b)=>a[0]-b[0]||a[1]-b[1]).map(z=>z.join(':')).join(',');
}
const sh=new Set();
for(const g of tableau[10]){
 const H=subset(slots(g,4));
 for(let x=H;;x=(x-1)&H){
  if(g.every((a,i)=>!(x>>i&1)||pop(a&x)<=2))sh.add(shape(g,x));
  if(!x)break;
 }
}
console.log('canonical status words',classes.size,'reciprocal (10,10) shapes',sh.size,JSON.stringify([...sh].sort()));
const data={};
for(const [key,w] of classes){
 const maps=D.map((f,i)=>{const others=D.map((_,j)=>j).filter(j=>j!==i&&status(w,i,j));
 return tableau[f].filter(g=>fit(g,others.map(j=>status(w,i,j)+1),(a,b)=>!!status(w,others[a],others[b])));});
 if(maps.some(x=>!x.length))continue;
 data[key]=maps.map(W=>[...new Set(W.map(g=>slots(g,4).length))].sort((a,b)=>a-b));
}
console.log('chart compatible',Object.keys(data).length,'status words, by edge count:',E.map((_,i)=>Object.keys(data).filter(k=>k.split('').filter(x=>x!=='0').length===i).length));
console.log('max high count sums',Object.keys(data).reduce((o,k)=>{let s=data[k].reduce((t,x)=>t+x.at(-1),0);o[s]=(o[s]||0)+1;return o},{}));
console.log(JSON.stringify(data));
const lowProfiles={};
for(const [k,w] of classes){
 if(!(k in data))continue;
 lowProfiles[k]=D.map((f,i)=>{
  const V=D.map((_,j)=>j).filter(j=>j!==i&&status(w,i,j));
  const out={};
  for(const g of tableau[f])if(fit(g,V.map(j=>status(w,i,j)+1),(a,b)=>!!status(w,V[a],V[b]))){
   const h=slots(g,4).length,l=slots(g,2).length;
   if(!(h in out)||out[h]>l)out[h]=l;
  }
  return out;
 });
}
console.log('LOW_MIN '+JSON.stringify(lowProfiles));
