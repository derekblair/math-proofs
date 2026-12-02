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
const todo=[8,9];let tableau={};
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




const ord=tableau[8], exc=tableau[9].filter(A=>!A.some((a,i)=>pop(a)===4&&A.some((b,j)=>i<j&&pop(b)===4&&pop(a&b)>=4)));
assert.equal(exc.length,46);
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
assert.deepEqual(exc.filter(A=>slots(A,4).length===3).map(A=>edges(A,slots(A,4))).sort(),[0,0,1,1,1,1]);


const wide=x=>{let xs=[];for(;x;x&=x-1)xs.push(31-Math.clz32(x&-x));return xs;};
const choose=[
 exc.filter(A=>slots(A,4).length===3&&[0,2].includes(slots(A,2).length)&&edges(A,slots(A,4))===1),
 ord.filter(A=>slots(A,4).length===2),ord.filter(A=>!slots(A,4).length)
];
let high=[(1<<1)|(1<<4)|(1<<5),1|(1<<6)|(1<<7),(1<<3)|(1<<4)|(1<<5),(1<<2)|(1<<6)|(1<<7),5,5,10,10];
const At=Array(8).fill(0),Nt=Array(8).fill(0),Lt=Array(8).fill(0),Mt=Array(8).fill(0);
for(let i=0;i<8;i++)At[i]=high[i];
for(const [i,j] of [[4,5],[6,7]]){At[i]|=1<<j;At[j]|=1<<i;Lt[i]|=1<<j;Lt[j]|=1<<i;}
for(let i=0;i<8;i++)Nt[i]=255^At[i];
let stats={n:0,max:0,cap:0,complete:0},fixed=8,special=4,goal=29,lowCount=10;
const ORD=new Map(choose.flat().map(W=>[W,W.map(pop)]));
function autos(W){
 const X=[];function rec(P,u){
  let i=P.length;if(i===W.length){X.push(P.slice());return;}
  for(let j=0;j<W.length;j++)if(!(u>>j&1)&&P.every((k,h)=>(W[i]>>h&1)===(W[j]>>k&1))){
   P.push(j);rec(P,u|1<<j);P.pop();
  }
 }rec([],0);return X;
}
const AUT=new Map(choose.flat().map(W=>[W,autos(W)]));
const deg=i=>i<special?9:8;
let want=[],Csets=[],Psets=[];
const isH=(i,j)=>((high[i]||0)>>j)&1;
function rec(A,N,L,M,C,mode){
 stats.n++;const n=A.length,all=(1<<n)-1;
 stats.max=Math.max(stats.max,n);
 
 function edge(i,j,z){
  const p=1<<i,q=1<<j;
  if(z){
   if(N[i]&q)return -1;
   if(A[i]&q)return 0;
   if((C&(p|q))||pop(A[i])>=deg(i)||pop(A[j])>=deg(j))return -1;
   A[i]|=q;A[j]|=p;return 1;
  }else{
   if(A[i]&q)return -1;
   if(N[i]&q)return 0;
   N[i]|=q;N[j]|=p;return 1;
  }
 }
 let changed=1;
 while(changed){
  changed=0;
  if(L.reduce((s,x)=>s+pop(x),0)>2*lowCount)return null;
  for(let i=0;i<n;i++){
   const p=pop(A[i]);if(p>deg(i))return null;
   if(p===deg(i))for(const j of wide(all&~(A[i]|N[i]))){const z=edge(i,j,0);if(z<0)return null;changed+=z;}
  }
  for(let i=0;i<n;i++)for(const j of wide(A[i]&~((1<<(i+1))-1))){
   const common=A[i]&A[j], k=pop(common), isL=L[i]>>j&1, ex=isH(i,j)?4:isL?2:3;
   const exact=isH(i,j)||isL||(M[i]>>j&1);
   if(k>ex||wide(common).some(v=>A[v]&common))return null;
   if(k===3&&!exact){M[i]|=1<<j;M[j]|=1<<i;}
   const poss=all&~(N[i]|N[j]),sealed=(C>>i&1)||(C>>j&1)||pop(A[i])===deg(i)||pop(A[j])===deg(j);
   if(sealed&&pop(poss)<(exact?ex:2))return null;
   if(k===ex){
    for(const a of wide(A[i]&poss&~A[j])){const z=edge(j,a,0);if(z<0)return null;changed+=z;}
    for(const a of wide(A[j]&poss&~A[i])){const z=edge(i,a,0);if(z<0)return null;changed+=z;}
   }else if(mode===0&&sealed&&pop(poss)===(exact?ex:2)){
    for(const a of wide(poss)){let z=edge(i,a,1);if(z<0)return null;changed+=z;z=edge(j,a,1);if(z<0)return null;changed+=z;}
   }
  }
 }
 const open=wide(all&~C).sort((i,j)=>pop(A[j])-pop(A[i])||deg(j)-deg(i)||(mode===1?j-i:i-j));
 if(!open.length){
  stats.complete++;
  if(n!==goal||!want.includes(L.reduce((s,x)=>s+pop(x),0)/2))return null;
  if(A.some((a,i)=>pop(a)!==deg(i)||wide(a).some(j=>pop(a&A[j])!==(isH(i,j)?4:L[i]>>j&1?2:3))))return null;
  return {A,L};
 }
 const i=open[0],K=wide(A[i]).sort((v,w)=>pop((A[w]|N[w])&A[i])-pop((A[v]|N[v])&A[i])), U=wide(all&~(A[i]|N[i]|C));
 for(const W of (i<special?Csets[i]:Psets[i]||[ord.find(W=>key(W)==='0,0')])){
  const Wd=ORD.get(W),per=AUT.get(W), m=(1<<W.length)-1, x=Array(W.length).fill(-1),seq=[];
  function fit(v,t){
   if(Wd[t]===4)return !!isH(i,v);
   if(isH(i,v)||Wd[t]===2&&(M[i]>>v&1)||Wd[t]===3&&(L[i]>>v&1))return false;
   return true;
  }
  function adj(u,v,z){
   if(u>=n||v>=n){const w=u<n?u:v;return !z||w>=n||!(C>>w&1)&&pop(A[w])<deg(w);}
   if(!z)return !(A[u]>>v&1);
   return !(N[u]>>v&1)&&((A[u]>>v&1)||!(C>>u&1)&&!(C>>v&1)&&pop(A[u])<deg(u)&&pop(A[v])<deg(v));
  }
  function fill(todo,k,newc,u){
   if(k===todo.length){
    const a=[...A,...Array(newc).fill(0)], b=[...N,...Array(newc).fill(0)];
    const l=[...L,...Array(newc).fill(0)], w=[...M,...Array(newc).fill(0)];
    const nn=n+newc, mask=(1<<nn)-1, extra=mask^all;
    for(const t of wide(C))b[t]|=extra;
    for(let t=n;t<nn;t++)b[t]=C|1<<t;
    function set(v,h,vv){if(vv){if(b[v]>>h&1)return false;a[v]|=1<<h;a[h]|=1<<v;return pop(a[v])<=deg(v)&&pop(a[h])<=deg(h);}
     if(a[v]>>h&1)return false;b[v]|=1<<h;b[h]|=1<<v;return true;}
    for(let t=0;t<W.length;t++){
     const v=x[t];if(!set(i,v,1))return null;
     if(Wd[t]===2){l[i]|=1<<v;l[v]|=1<<i;}
     if(Wd[t]===3){w[i]|=1<<v;w[v]|=1<<i;}
     for(let q=t+1;q<W.length;q++)if(!set(v,x[q],W[t]>>q&1))return null;
    }
    for(const q of wide(mask&~a[i]))if(!set(i,q,0))return null;
    return rec(a,b,l,w,C|1<<i,mode);
   }
   const t=todo[k],vals=U.filter(v=>!(u>>v&1));
   if(n+newc<goal)vals.push(n+newc);else stats.cap++;
   for(const v of vals)if(fit(v,t)&&x.every((w,s)=>w<0||adj(v,w,W[t]>>s&1))){
    x[t]=v;const z=fill(todo,k+1,newc+Number(v>=n),u|1<<v);x[t]=-1;if(z)return z;
   }
   return null;
  }
  function place(k,u){
   if(k===K.length){
    if(per.some(p=>{for(const t of seq){if(p[t]!==t)return p[t]<t;}return false;}))return null;
    const todo=wide(m^u).sort((s,t)=>pop(W[t]&u)-pop(W[s]&u));
    return fill(todo,0,0,0);
   }
   const v=K[k];for(const t of wide(m^u))if(fit(v,t)&&x.every((w,s)=>w<0||adj(v,w,W[t]>>s&1))){
    seq[k]=t;x[t]=v;const z=place(k+1,u|1<<t);seq.length=k;x[t]=-1;if(z)return z;
   }
   return null;
  }
  const z=place(0,0);if(z)return z;
 }
 return null;
}





{
const T=[[0,2],[0,3],[1,2],[1,3]],gg=(i,j)=>T.findIndex(W=>W.includes(i)&&W.includes(j));
const perms=[];
function pm(P,U){if(P.length===4){if((P[0]^1)===P[1]&&(P[2]^1)===P[3])perms.push(P);return;}
 for(let i=0;i<4;i++)if(!(U>>i&1))pm([...P,i],U|1<<i);}
pm([],0);assert.equal(perms.length,8);
const reduced=[],statsR={tuple:0,assignments:0,valid:0},seen=new Set();
function mk(N,K,Q){
 const H=Array(N).fill(0),A=H.slice(),P=H.slice(),L=H.slice(),M=H.slice(),J=H.map((_,i)=>1<<i),R=H.slice();
 const add=(X,i,j)=>{X[i]|=1<<j;X[j]|=1<<i;};
 function edge(i,j,k){if(i===j)return false;add(A,i,j);if(k)add(k,i,j);return true;}
 edge(0,1,H);edge(2,3,H);for(const i of [0,1])for(const j of [2,3])add(J,i,j);
 for(let i=0;i<K.length;i++)for(const j of T[K[i]])edge(i+4,j,H);
 for(let i=0;i<K.length;i++)for(let j=i+1;j<K.length;j++)if(K[i]===K[j])add(J,i+4,j+4);
 for(let i=0;i<Q.length;i++){
  const a=4+Math.floor(i/2),b=Q[i];if(!edge(a,b,L))return null;
  R[b]|=1<<K[Math.floor(i/2)];
  for(const t of T[K[Math.floor(i/2)]])edge(b,t,null);
 }
 return {A,H,L,J,R,edge,add};
}
function go(C,K,B,N){
 if(B.length===K.length*2){
  statsR.assignments++;
  const X=mk(N,K,B),odd=[];
  if(!X)return;
  for(let i=0;i<N;i++)if((i<4?pop(X.H[i])%2===0:pop(X.R[i])%2===1))odd.push(i);
  if(![2,4].includes(odd.length))return;
  const shapes=[];
  if(odd.length===2){
   for(let j=0;j<=N;j++)if(!odd.includes(j))shapes.push([[odd[0],j],[j,odd[1]]]);
  }else{
   for(let j=1;j<4;j++)shapes.push([[odd[0],odd[j]],odd.filter((v,i)=>i!==0&&i!==j)]);
  }
  for(const s of shapes){
   const n=Math.max(N,1+Math.max(...s.flat())), X=mk(n,K,B);
   let ok=true, spare=Array(n).fill(0);
   for(const [u,v] of s){
    if(u<4&&v<4||(X.H[u]|X.L[u])>>v&1||X.J[u]>>v&1){ok=false;break;}
    X.edge(u,v,X.L);spare[u]++;spare[v]++;
   }
   if(!ok||X.A.some((a,i)=>a&X.J[i]))continue;
   for(let i=4;i<n;i++){
    let b=pop(X.R[i]),r=spare[i];
    if(!r&&b&&(i<4+K.length||![2,4].includes(b)||b===2&&!([9,6].includes(X.R[i])))){ok=false;break;}
    if(r===1&&b===1&&s.some(([u,v])=>u===i&&v<4||v===i&&u<4)){ok=false;break;}
   }
   if(!ok)continue;
   const Cs=X.H.map((x,i)=>{
    const h=pop(x),l=pop(X.L[i]);
    return (i<4?exc:ord).filter(A=>key(A)===h+','+l);
   });
   if(Cs.some(a=>a.length===0))continue;
   const word=[...X.A,...X.J,...X.L,...X.H].join(',');
   if(seen.has(word))continue;seen.add(word);statsR.valid++;
   reduced.push({A:X.A,N:X.J,L:X.L,H:X.H,Cs,C:C.join('')});
  }
  return;
 }
 const i=Math.floor(B.length/2),g=K[i],source=4+i;
 for(let v=4;v<=N;v++){
  if(v===source||v<4+K.length&&K[v-4]===g)continue;
  if(B.some((x,j)=>x===v&&K[Math.floor(j/2)]===g))continue;
  if(B.length%2&&v<B[B.length-1])continue;
  if(v<4+K.length&&B.some((x,j)=>x===source&&4+Math.floor(j/2)===v))continue;
  B.push(v);go(C,K,B,N+Number(v===N));B.pop();
 }
}
for(let m=1;m<81;m++){
 let n=[],z=m;for(let i=0;i<4;i++){n.push(z%3);z=Math.floor(z/3);}
 if([n[0]+n[1],n[2]+n[3],n[0]+n[2],n[1]+n[3]].some(v=>v>2))continue;
 const w=n.join('');
 if(perms.some(p=>{let q=Array(4);T.forEach(([i,j],a)=>q[gg(p[i],p[j])]=n[a]);return q.join('')<w;}))continue;
 statsR.tuple++;
 const K=n.flatMap((v,i)=>Array(v).fill(i));go(n,K,[],4+K.length);
}
const counts=reduced.reduce((s,u)=>(s[u.C]=(s[u.C]||0)+1,s),{});
assert.deepEqual(statsR,{tuple:8,assignments:11394,valid:2569});
assert.deepEqual(counts,{"1111":1594,"0220":970,"0111":2,"0002":3});
console.log('roster',statsR,JSON.stringify(counts));
for(const mode of [0,1]){
let count=0,total=0,max=0,cap=0,co=0;
for(const z of reduced){
 high=z.H;fixed=z.A.length;special=4;goal=29;lowCount=z.L.reduce((s,x)=>s+pop(x),0)/2;want=[lowCount];
 Csets=z.Cs.slice(0,4);Psets=z.Cs;
 for(const W of Csets.concat(Psets).flat()){ORD.set(W,W.map(pop));AUT.set(W,autos(W));}
 stats={n:0,max:0,cap:0,complete:0};
 const ans=rec(z.A.slice(),z.N.slice(),z.L.slice(),Array(fixed).fill(0),0,mode);
 if(ans)throw Error('candidate');
 count++;total+=stats.n;max=Math.max(max,stats.max);cap+=stats.cap;co+=stats.complete;

}
assert.equal(co,0);assert.equal(cap,0);
console.log('signed completion mode',mode,JSON.stringify({count,total,max,cap,co}));
}

}
{
const T=[[0,2],[0,3],[1,2],[1,3]], O=[1,0,3,2], pairs=[];
for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)pairs.push([i,j]);
const V=[],seen=new Set();let configs=0,found=0;
function capture(G,n,labs,E,B,single,mid,Qid,nInner){
 const p=G.length, q0=4+p;
 const A=Array(nInner).fill(0),H=A.slice(),L=A.slice(),N=A.map((_,i)=>1<<i);
 const put=(T,i,j)=>{T[i]|=1<<j;T[j]|=1<<i;};
 function positive(i,j,t){put(A,i,j);if(t)put(t,i,j);}
 positive(0,1,H);positive(2,3,H);for(const i of [0,1])for(const j of [2,3])put(N,i,j);
 for(let i=0;i<4;i++){positive(q0+i,labs[i],H);put(N,q0+(i^1),labs[i]);if(i%2===0)positive(q0+i,q0+i+1,H);}
 for(let i=0;i<p;i++){for(const j of T[G[i]])positive(4+i,j,H);for(let j=0;j<i;j++)if(G[i]===G[j])put(N,4+i,4+j);}
 for(let i=0;i<B.length;i++){
  positive(4+Math.floor(i/2),B[i],L);
  for(const j of T[G[Math.floor(i/2)]])positive(B[i],j,null);
 }
 function hit(i,x,only){
  positive(q0+i,x,L);positive(q0+(i^1),x,null);positive(labs[i],x,null);
  if(only)put(N,labs[i^1],x);
 }
 for(let i=0;i<4;i++)if(E>>i&1)hit(i,O[labs[i]],false);
 for(const [q,x] of single)hit(q,x,true);
 for(const [i,j,x] of mid){hit(i,x,true);hit(j,x,true);}
 if(A.some((x,i)=>x&N[i]))return;
 const Cs=H.map((x,i)=>(i<4?exc:ord).filter(W=>key(W)===pop(H[i])+','+pop(L[i])));
 if(Cs.some(c=>c.length===0))return;
 const id=[...H,...L,...A,...N].join(',');
 if(seen.has(id))return;seen.add(id);V.push({A,H,L,N,Cs,n});
}
for(let n0=0;n0<3;n0++)for(let n1=0;n1<3;n1++)for(let n2=0;n2<3;n2++)for(let n3=0;n3<3;n3++){
 const n=[n0,n1,n2,n3], G=n.flatMap((v,i)=>Array(v).fill(i)),p=G.length,q0=4+p;
 if(p>2)continue;
 for(let a=0;a<6;a++)for(let b=a;b<6;b++){
  const labs=[...pairs[a],...pairs[b]],h=[1,1,1,1];
  for(const g of G)for(const j of T[g])h[j]++;
  for(const j of labs)h[j]++;
  if(h.some(x=>x>3))continue;
  for(let E=0;E<16;E++){
   let ell=[0,0,0,0],cap=[2,2,2,2],ok=true;
   for(let q=0;q<4;q++)if(E>>q&1){
    if(O[labs[q]]===labs[q^1])ok=false;
    ell[O[labs[q]]]++;cap[q]--;
   }
   if(!ok||ell.some((x,i)=>(x+h[i])%2!==1))continue;
   configs++;
   function exits(B,N){
    if(B.length===2*p){
     const rs=Array.from({length:N},()=>[]);
     B.forEach((v,i)=>rs[v].push(G[Math.floor(i/2)]));
     for(let v=4;v<N;v++)if(rs[v].length===2&&(v<q0+4||rs[v][0]+rs[v][1]!==3))return;
     const single=rs.map((x,i)=>x.length===1?i:-1).filter(x=>x>=0), usedP=new Set(rs.map((x,i)=>x.length?i:-1));
     function patch(i,seen){
      if(i===single.length){match(0,[],N,0);return;}
      const x=single[i],g=rs[x][0];
      for(let j=0;j<4;j++)if(cap[j]&&!T[g].includes(labs[j])&&!T[g].includes(labs[j^1])){
       if(x<q0&&(!T[G[x-4]].includes(labs[j])||!T[G[x-4]].some(i=>T[g].includes(i))))continue;
       cap[j]--;seen.push([j,x]);patch(i+1,seen);seen.pop();cap[j]++;
      }
      function match(lo,edges,m,useP){
       if(cap.every(x=>x===0)){
        found++;capture(G,n,labs,E,B,seen,edges,q0,m);return;
       }
       const i=cap.findIndex(x=>x>0);
       for(let j=i+1;j<4;j++)if(cap[j]&&(i>>1)!==(j>>1)&&labs[i]!==labs[j]&&labs[i]!==labs[j^1]&&labs[j]!==labs[i^1]){
        const z=i*4+j;if(z<lo)continue;
        const targets=[m];
        for(let k=4;k<q0;k++)if(!usedP.has(k)&&!(useP>>k&1)&&T[G[k-4]].includes(labs[i])&&T[G[k-4]].includes(labs[j]))targets.push(k);
        cap[i]--;cap[j]--;
        for(const v of targets){
         edges.push([i,j,v]);match(z,edges,m+Number(v===m),useP|1<<v);edges.pop();
        }
        cap[i]++;cap[j]++;
       }
      }
     }
     patch(0,[]);return;
    }
    const j=Math.floor(B.length/2),g=G[j],source=j+4;
    for(let v=4;v<=N;v++){
     if(v>=q0&&v<q0+4||v===source||v<q0&&G[v-4]===g)continue;
     if(B.some((x,i)=>x===v&&G[Math.floor(i/2)]===g))continue;
     if(B.length%2&&v<B[B.length-1])continue;
     if(v<q0&&B.some((x,i)=>x===source&&4+Math.floor(i/2)===v))continue;
     B.push(v);exits(B,N+Number(v===N));B.pop();
    }
   }
   exits([],q0+4);
  }
 }
}
console.log('D0 Q4 roster parity configurations, paired placements, distinct typed seeds',configs,found,V.length);
for(const mode of [0,1]){
let count=0,total=0,max=0,cap=0,co=0;
for(const z of V){
 high=z.H;fixed=z.A.length;special=4;goal=29;lowCount=z.L.reduce((s,x)=>s+pop(x),0)/2;want=[lowCount];
 Csets=z.Cs.slice(0,4);Psets=z.Cs;
 for(const W of Csets.concat(Psets).flat()){ORD.set(W,W.map(pop));AUT.set(W,autos(W));}
 stats={n:0,max:0,cap:0,complete:0};
 const ans=rec(z.A.slice(),z.N.slice(),z.L.slice(),Array(fixed).fill(0),0,mode);
 if(ans)throw Error('candidate');
 count++;total+=stats.n;max=Math.max(max,stats.max);cap+=stats.cap;co+=stats.complete;

}
assert.equal(co,0);assert.equal(cap,0);
console.log('signed completion mode',mode,JSON.stringify({count,total,max,cap,co}));
}

}
{
const T=[[0,2],[0,3],[1,2],[1,3]],O=[1,0,3,2];
const group=(a,b)=>T.findIndex(g=>g.includes(a)&&g.includes(b));
function alloc(items,cap,ok){
 if(cap.reduce((a,b)=>a+b,0)!==items.length||cap.some(x=>x<0))return false;
 function go(i){
  if(i===items.length)return true;
  for(let t=0;t<cap.length;t++)if(cap[t]&&ok(items[i],t)){
   cap[t]--;const pass=go(i+1);cap[t]++;
   if(pass)return true;
  }
  return false;
 }
 return go(0);
}
assert(alloc([1,0],[1,0,1],(i,t)=>i===1?t===0:t===2));
assert(!alloc([1,0],[1,0,1],(i,t)=>i===1?t===0:false));

let out=[], counter={all:0, independent:0, local:0};
for(let z0=0;z0<81;z0++)for(let a=0;a<4;a++)for(let b=a;b<4;b++){
 let n=[],z=z0;for(let i=0;i<4;i++){n.push(z%3);z=Math.floor(z/3);}
 if(n.reduce((a,b)=>a+b,0)>3)continue;
 const labs=[a,b],h=[1,1,1,1];T.forEach((g,i)=>g.forEach(x=>h[x]+=n[i]));labs.forEach(x=>h[x]++);if(h.some(x=>x>3))continue;
 for(let J=0;J<16;J++){
  if(J>>a&1||J>>b&1)continue;
  for(let pin=0;pin<64;pin++){
   const RR=pin&15,qa=pin>>4&1,qb=pin>>5&1;
   if(RR&~J||(qa&&!(J>>O[a]&1))||(qb&&!(J>>O[b]&1)))continue;
   const ell=[0,0,0,0],cap=[2-qa,2-qb,2-RR.toString(2).replaceAll('0','').length];
   if(cap[2]<0)continue;let ok=true;
   for(let e=0;e<4;e++){
    const r=RR>>e&1,c=(qa&&O[a]===e?1:0)+(qb&&O[b]===e?1:0),d=Number(O[a]===e)+Number(O[b]===e);
    if(r?c!==d:c===2)ok=false;ell[e]=r+c;
   }
   if(!ok||ell.some((v,i)=>(v+h[i])%2!==1))continue;
   for(let c=0;c<=2*Math.min(n[0],n[3]);c++)for(let d=0;d<=2*Math.min(n[1],n[2]);d++){
    if(c+d>4)continue;
    const L=[2*n[0]-c,2*n[1]-d,2*n[2]-d,2*n[3]-c].flatMap((d,i)=>Array(d).fill(i));
    function can(g,t){
     const G=T[g];
     if(t===2)return G.every(i=>!(J>>i&1)&&!labs.includes(i));
     const l=labs[t], i=G.find(i=>O[i]===l);if(i===undefined)return false;
     const j=G.find(x=>x!==i);
     if(J>>j&1)return true;
     const p=group(l,j);return p>=0&&n[p]>0&&!!(J>>i&1);
    }
    if(alloc(L,cap,can)){
     counter.all++;
     if((RR&3)===3||(RR&12)===12)continue;
     counter.independent++;
     if(ell.some((v,e)=>!exc.some(W=>slots(W,2).length===v&&slots(W,4).length===h[e]&&edges(W,slots(W,2))>=((RR>>e&1)?v-1:0))))continue;
     counter.local++;out.push({n,labs,J,RR,qa,qb,c,d});
    }
   }
  }
 }
}
assert.equal(out.length,0);console.log('D0 high/high Q2R1 raw/bridge independent/protected low-degree',JSON.stringify(counter));

}
function fano(){
 const lines=new Map();
 for(let a=1;a<=7;a++)for(let b=a+1;b<=7;b++){
  const x=[a,b,a^b].sort((a,b)=>a-b);lines.set(x.join(","),x);
 }
 const V=[...lines.values()].flatMap(L=>L.map(p=>[p,L]));
 return V.map(([p,L])=>V.map(([q,M])=>Number(!L.includes(q)&&!M.includes(p))));
}
const Gpos=fano();

for(const mode of [0,1]){
 high=[];fixed=0;special=0;goal=21;lowCount=0;want=[0];Psets=[];Csets=[];
 stats={n:0,max:0,cap:0,complete:0};
 const t=Gpos.slice(0,19).map(R=>R.slice(0,19).reduce((S,x,i)=>S|x<<i,0)),z=Array(19).fill(0);
 const ret=rec(t,t.map(x=>((1<<19)-1)^x),z.slice(),z.slice(),0,mode);
 assert(ret&&[false,true].some(flip=>ret.A.every((a,i)=>Gpos.every((_,j)=>(a>>j&1)===Gpos[flip&&i>=19?39-i:i][flip&&j>=19?39-j:j]))));
 console.log('Fano flag positive signed typed-completion passes mode',mode);
}
console.log('PASS all four D0 high/high cases');

const W=ord.find(A=>key(A)==='0,4'&&edges(A,slots(A,2))===2),L=slots(W,2),m=subset(L);
assert.equal(edges(W,slots(W,3)),4);
assert.equal(new Set(L.map(i=>W[i]&~m)).size,4);
const A=ord.find(A=>key(A)==='2,4'),H=slots(A,4),t=A[H[0]]&A[H[1]];
const m2=slots(A,2).filter(i=>!(t>>i&1)).map(i=>wide(A[i]&~subset(H))[0]);
assert.equal(A[m2[0]]>>m2[1]&1,1);
console.log('D0 distinct matched mid witnesses and adjacent high-four-low mid partners PASS');
