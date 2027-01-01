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




const ord=tableau[8];
assert.deepEqual(Object.values(tableau).map(A=>A.length),[7,19]);

const EF=[10,10,10], ne=EF.length;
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



const wide=x=>{let xs=[];for(;x;x&=x-1)xs.push(31-Math.clz32(x&-x));return xs;};
const choose=[...new Set(EF)].map(f=>tableau[f]).concat([ord]);
let high=[];
let stats={n:0,max:0,cap:0,complete:0},fixed=0,special=ne,goal=29,lowCount=10;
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
const deg=i=>i<special?EF[i]:8;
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
 const open=wide(all&~C).sort((i,j)=>pop(A[j])-pop(A[i])||deg(j)-deg(i)||i-j);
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







const family='10-10-10-residual', universalE=[[0,1],[0,2],[1,2]];
let eEdges=[],maskE=[],T=[];
const statusCodes=[];
for(let a=0;a<4;a++)for(let b=a;b<4;b++)for(let c=b;c<4;c++)if(a===0)statusCodes.push([a,b,c]);
assert.equal(statusCodes.length,10);
const hcap=EF.map(f=>Math.max(...tableau[f].map(A=>slots(A,4).length))), cap= hcap.reduce((a,b)=>a+b,0);
const hsig=EF.map(f=>new Set(tableau[f].map(W=>slots(W,4).length)));
assert(EF.every(f=>tableau[f].every(W=>slots(W,2).length<=3)));
const report={},allSeeds=[];let packetMode=0,eStatus=[];
function popEdge(W){return W.reduce((i,j)=>i+pop(j),0)/2;}
function cv(P,F,a){P[F[0]]|=1<<F[1];P[F[1]]|=1<<F[0];}
function subgroup(m){let a=[];for(let s=m;;s=(s-1)&m){a.push(s);if(!s)return a;}}
const allAtlas=new Map();for(const [f,arr] of Object.entries(tableau))for(const W of arr){const s=f+'|'+key(W);(allAtlas.get(s)||allAtlas.set(s,[]).get(s)).push(W);}
const rpLines=["empty","1:0","1:0,1:0","1:0,1:0,1:0","1:0,1:0,1:0,1:0","1:0,1:0,2:1","1:0,1:0,3:2","1:0,1:0,4:4","1:0,2:1","1:0,3:2","1:0,4:3","1:0,4:4","2:1","2:1,2:1","3:2","4:3","4:4","5:5"];
function reciprocal(word){
 const ans=[];let at=0;
 if(word==='empty')return {n:0,ans};
 for(const frag of word.split(',')){
  const [n,e]=frag.split(':').map(Number);
  for(let j=1;j<n;j++)ans.push([at+j-1,at+j]);
  if(e===n)ans.push([at+n-1,at]);
  at+=n;
 }
 return {n:at,ans};
}
const RP=rpLines.map(reciprocal);
function transportShape(W,S){
 const C=[];
 while(S){
  let Z=S&-S;
  for(;;){let p=Z;for(const i of wide(Z))Z|=W[i]&S;if(p===Z)break;}
  const n=pop(Z),e=wide(Z).reduce((m,i)=>m+pop(W[i]&Z),0)/2;
  assert(e===n-1||e===n&&n>=4);C.push([n,e]);S^=Z;
 }
 return C.sort(([n,e],[k,f])=>n-k||e-f).map(x=>x.join(':')).join(',')||'empty';
}
const recShape=f=>{
 const B=new Set();
 for(const W of tableau[f])for(const S of subgroup(subset(slots(W,4))))if(wide(S).every(i=>pop(W[i]&S)<=2))B.add(transportShape(W,S));
 return B;
};
assert.deepEqual([...recShape(10)].sort(),rpLines.slice().sort());
for(let i=0;i<RP.length;i++){
 const {n,ans}=RP[i],W=Array(n).fill(0);
 for(const p of ans)cv(W,p);
 assert.equal(transportShape(W,(1<<n)-1),rpLines[i]);
}
function limitedMasks(m,k){
 const O=[];
 function ex(a,b,j){
  O.push(b);if(j===0)return;
  for(;a;a&=a-1){const z=a&-a;ex(a^z,b|z,j-1);}
 }
 ex(m,0,k);return O;
}
const skeletonCache=new Map(), packetCache=new Map(), liveSketch={}, fullSeedCache=new Map();let diagCount=0;
function knownFit(A,N,H,L,M,i,U){
 const K=wide(A[i]);
 const typed=K.map(v=>(H[i]>>v&1)?4:(L[i]>>v&1)?2:(M[i]>>v&1)?3:0);
 const Req=K.map(v=>K.map(w=>(A[v]>>w&1)?1:(N[v]>>w&1)?0:-1));
 const key0=EF[i]+'|'+pop(H[i])+'|'+typed.join('')+'|'+Req.map((R,v)=>R.slice(v+1).map(v=>v+1).join('')).join('.');
 if(skeletonCache.has(key0))return skeletonCache.get(key0);
 for(const W of U){
  const degree=ORD.get(W), a=Array(K.length).fill(-1);
  const initial=typed.map(k=>degree.reduce((m,d,j)=>m|(d===k||!k&&d!==4?1<<j:0),0));
  function go(dep,mask){
   if(dep===K.length)return true;
   let count=Infinity, ix=-1, how=0;
   for(let j=0;j<K.length;j++)if(a[j]<0){
    let v=initial[j]&~mask;
    for(let k=0;k<K.length;k++)if(a[k]>=0&&Req[j][k]>=0)v&=Req[j][k]?W[a[k]]:~W[a[k]];
    const d=pop(v);if(!d)return false;
    if(d<count){ix=j;count=d;how=v;if(d===1)break;}
   }
   for(const b of wide(how)){a[ix]=b;if(go(dep+1,mask|1<<b))return true;a[ix]=-1;}
   return false;
  }
  if(go(0,0)){if(skeletonCache.size<250000)skeletonCache.set(key0,true);return true;}
 }
 if(skeletonCache.size<250000)skeletonCache.set(key0,false);return false;
}
function fullSeedFit(A,N,H,L,i,WList,remain=null,M=null){
 const K=wide(A[i]).sort((a,b)=>pop((A[b]|N[b])&A[i])-pop((A[a]|N[a])&A[i]));
 const req=K.map(v=>K.map(w=>A[v]>>w&1?1:N[v]>>w&1?0:-1));
 const kinds=K.map(v=>(H[i]>>v&1)?4:L[i]>>v&1?2:remain&&remain[i]&&remain[v]&&!(M[i]>>v&1)?0:3);
 const key0=[i<ne?10:8,pop(H[i]),pop(L[i])+(remain?remain[i]:0),kinds.join(''),req.map((a,j)=>a.slice(j+1).map(x=>x+1).join('')).join('.')].join('|');
 if(fullSeedCache.has(key0))return fullSeedCache.get(key0);
 const W=Array(K.length).fill(-1);
 for(const G of WList){
  const d=ORD.get(G), base=kinds.map(t=>d.reduce((m,x,j)=>m|(x===t||t===0&&x<4?1<<j:0),0));
  function inject(p,used){
   if(p===K.length)return true;
   let best=-1,domain=0,k=Infinity;
   for(let i=0;i<K.length;i++)if(W[i]<0){
    let D=base[i]&~used;
    for(let j=0;j<K.length;j++)if(W[j]>=0&&req[i][j]>=0)D&=req[i][j]?G[W[j]]:~G[W[j]];
    const c=pop(D);if(!c)return false;if(c<k){best=i;domain=D;k=c;}
   }
   for(const x of wide(domain)){W[best]=x;if(inject(p+1,used|1<<x))return true;W[best]=-1;}
   return false;
  }
  if(inject(0,0)){if(fullSeedCache.size<200000)fullSeedCache.set(key0,true);return true;}
 }
 if(fullSeedCache.size<200000)fullSeedCache.set(key0,false);return false;
}
function gen(g,r,chosenS,q,ls){
 const n=g.map(x=>x.n),d=g.reduce((p,x)=>p+x.ans.length,0);
 const limit=require('node:process').env.ONLY_KEY;
 if(limit&&limit!==g.map(o=>rpLines[RP.indexOf(o)]).join('|')+';'+q+';'+r.join(',')+';'+ls.join(',')+';cyc'+r.cycles.join(',')+';s'+chosenS)return;
 const P=n.flatMap((v,i)=>Array(v).fill(i)),f=ne+P.length+q+r.reduce((u,v)=>u+v,0)+r.cycles.reduce((u,v)=>u+v,0),b=ne+P.length;
 if(f>29)return;
 const H=Array(f).fill(0),N=H.map((_,i)=>1<<i),L=H.slice(), M=H.slice();
 eEdges.forEach((w,i)=>cv([L,M,H][eStatus[i]-2],w));
 for(let i=0;i<ne;i++)for(let j=i+1;j<ne;j++)if(!(maskE[i]>>j&1))cv(N,[i,j]);
 for(let i=0;i<P.length;i++){
  for(const j of T[P[i]])cv(H,[i+ne,j]);
  for(let j=0;j<i;j++)if(P[i]===P[j])cv(g[P[i]].ans.some(([a,b])=>j===a+P.indexOf(P[i])&&i===b+P.indexOf(P[i])||i===a+P.indexOf(P[i])&&j===b+P.indexOf(P[i]))?L:N,[i+ne,j+ne]);
 }
 let at=b;const path=r.map(k=>Array.from({length:k+2},()=>at++));
 for(const c of r.cycles){assert(c>=4);for(let i=0;i<c;i++)cv(H,[at+i,at+((i+1)%c)]);at+=c;} assert.equal(at,f);
 let y=0;
 for(const W of path){
  for(let i=1;i<W.length;i++)cv(H,[W[i-1],W[i]]);
  cv(H,[W[0],ls[y++]]);cv(H,[W[W.length-1],ls[y++]]);
 }
 if(H.slice(0,ne).some((x,i)=>!tableau[EF[i]].some(W=>slots(W,4).length===pop(x)&&slots(W,2).length>=pop(L[i]))))return;
 for(let i=ne;i<f;i++)cv(N,wide(H[i]));
 const A=H.map((x,i)=>x|L[i]|M[i]);

 for(let u=ne;u<f;u++)for(let i=0;i<ne;i++)if(pop(H[u]&7)===2&&!(H[u]>>i&1)&&!(maskE[i]&H[u]))cv(N,[i,u]);
 for(let i=0;i<ne;i++)if(pop(H[i])===EF[i])for(let j=0;j<f;j++)if(!(H[i]>>j&1))cv(N,[i,j]);
 for(let u=ne;u<f;u++)if(pop(H[u]&7)===2){
  const [a,b]=wide(H[u]);if(pop(H[a])!==10||pop(H[b])!==10)continue;
  const allow=H[u]|H[a]|H[b];
  for(let v=0;v<f;v++)if(!(allow>>v&1))cv(N,[u,v]);
 }
 if(N.some((x,i)=>x&A[i]))return;
 if(H.slice(0,ne).some((w,i)=>!knownFit(A,N,H,L,M,i,tableau[EF[i]].filter(W=>slots(W,4).length===pop(w)))))return;
 if(require('node:process').env.QUICK){quickCount++;return;}
 const hcs=H.slice(0,ne).map(pop), iL=L.slice(0,ne).map(pop);
 if(eEdges.length===0){
  let charge=0;
  for(let e=0;e<ne;e++)if(hcs[e]===10){
   const Q=[];
   for(let u=ne+P.length;u<f;u++)if((H[u]&7)===(1<<e))Q.push(wide(H[u]&~7)[0]);
   const G=T.flatMap((p,i)=>p.includes(e)&&n[i]?[[p.find(v=>v!==e),n[i]]]:[]);
   let best=0;
   for(let S=0;S<1<<G.length;S++){
    const sz=G.reduce((v,[_,x],i)=>v+(S>>i&1?0:x),0)
          +Q.filter(w=>G.some(([a],i)=>(S>>i&1)&&!(N[a]>>w&1))).length;
    if(!S||sz<best)best=sz;
   }
   charge+=2*Math.max(0,Q.length-best);
  }
  if(charge>2*chosenS)return;
 }
 if((!q||eEdges.length===0)&&hcs.every(x=>x===10))return;
 for(let g0=0;g0<T.length;g0++)if(n[g0]){
  const [a,b]=T[g0],w=3-a-b;
  if(hcs[a]!==10||hcs[b]!==10)continue;
  let bnd=0,perHead=0;
  if((maskE[a]>>w&1)&&(maskE[b]>>w&1)){
   bnd=Math.max(...tableau[10].filter(W=>slots(W,4).length===hcs[w]&&slots(W,2).length>=iL[w]).map(W=>slots(W,2).length-iL[w]));
   perHead=1;
  }
  const need=P.flatMap((t,i)=>t===g0?[2-pop(L[ne+i])]:[]);
  if(need.some(t=>t>perHead)||need.reduce((a,b)=>a+b,0)>bnd)return;
 }
 const possible=EF.map((_,i)=>tableau[10].filter(W=>slots(W,4).length===hcs[i]&&slots(W,2).length>=iL[i]).map(W=>slots(W,2).length-iL[i]));
 const minL=possible.map(A=>Math.min(...A));
 const cap=H.slice(ne).map((_,j)=>2-pop(L[j+ne]));
 const r0=f-ne-P.length-q;
 if(eEdges.length===0&&(minL.reduce((a,b)=>a+b,0)>chosenS+2*r0||
   6*(P.length-d)>2*q+6*(r0+chosenS)-3*minL.reduce((a,b)=>a+b,0)||
   2*(P.length-d)>2*chosenS+2*r0+2*r.filter(x=>x===1).length-minL.reduce((a,b)=>a+b,0)))return;
 if(minL.reduce((a,w,i)=>a+Math.max(0,w-cap.filter((c,j)=>c>0&&!((H[j+ne]|N[j+ne]|L[j+ne]|M[j+ne])>>i&1)&&!(H[j+ne]&N[i])).length),0)>chosenS)return;
 let tE=0;
 if(eEdges.length===2){const i=maskE.findIndex(x=>pop(x)===2);tE=Math.min(P.length,Math.max(...possible[i]));}
 if(2*(P.length-d)>2*chosenS+2*(q+r0)+tE)return;
 const emitted=new Set(),aut=[];
 const G0=[A,N,H,L,M];
 function transport(w,x){let a=0;for(const i of wide(w))a|=1<<x[i];return a;}
 function accept(x){
  if(x.every((v,i)=>v===i)||!G0.every(W=>W.every((w,i)=>transport(w,x)===W[x[i]])))return;
  const inv=x.map((_,i)=>x.indexOf(i));
  aut.push([x,inv]);
 }
 for(let i=ne;i<f;i++)for(let j=i+1;j<f;j++){
  if(H[i]!==H[j])continue;
  const x=Array.from({length:f},(_,k)=>k===i?j:k===j?i:k);
  accept(x);
 }
 for(let a=0;a<path.length;a++){
  const u=path[a];
  if(ls[2*a]===ls[2*a+1])accept(Array.from({length:f},(_,i)=>u.includes(i)?u[u.length-1-u.indexOf(i)]:i));
  for(let b=a+1;b<path.length;b++){
   const v=path[b];
   if(u.length===v.length&&ls[2*a]===ls[2*b]&&ls[2*a+1]===ls[2*b+1])accept(Array.from({length:f},(_,i)=>u.includes(i)?v[u.indexOf(i)]:v.includes(i)?u[v.indexOf(i)]:i));
  }
 }
 for(let j=0,at=ne;j<g.length;at+=g[j++].n){
  const G=Array(g[j].n).fill(0);
  for(const [u,v] of g[j].ans)cv(G,[u,v]);
  for(const h of autos(G)){
   if(h.length===0||aut.length>=512)break;
   const x=Array.from({length:f},(_,u)=>u>=at&&u<at+h.length?at+h[u-at]:u);
   accept(x);
  }
 }
 function less(a,b,[p,inv]){
  for(const W of [a,b])for(let i=0;i<W.length;i++){
   const z=transport(W[p[i]],inv);
   if(z!==W[i])return z<W[i];
  }
  return false;
 }
 const orderE=[0,1,2].sort((i,j)=>hcs[j]-hcs[i]||i-j);
 function projects(p,A,N){
  const v=orderE[p];
  if(p===ne){
   const seenKey=A.concat(N).join(',');
   if(!emitted.has(seenKey)){emitted.add(seenKey);process(A,N);}
   return;
  }
  const localSeen=new Set();
  const H0=H[v],start=wide(H0).sort((i,j)=>pop((A[j]|N[j])&H0)-pop((A[i]|N[i])&H0));
  for(const W of tableau[10].filter(W=>slots(W,4).length===start.length&&slots(W,2).length>=pop(L[v]))){
   const x=Array(start.length).fill(-1),auts=AUT.get(W),slot=slots(W,4).reduce((m,j)=>m|1<<j,0);
   function lay(k,u){
    if(k===start.length){
     const a=A.slice(),b=N.slice();
     for(let i=0;i<start.length;i++)for(let j=i+1;j<start.length;j++)cv((W[x[i]]>>x[j])&1?a:b,[start[i],start[j]]);
     const key1=a.concat(b).join(',');
     if(localSeen.has(key1))return;localSeen.add(key1);
     if(p===0&&aut.some(x=>less(a,b,x)))return;
     if(a.slice(ne).some((_,i)=>!knownFit(a,b,H,L,M,i+ne,ord.filter(W=>slots(W,4).length===2))))return;
     if(!H.slice(0,ne).some((w,i)=>!knownFit(a,b,H,L,M,i,tableau[EF[i]].filter(W=>slots(W,4).length===pop(w)))))projects(p+1,a,b);
     return;
    }
    const i=start[k];
    for(const j of wide(slot^u))if(x.slice(0,k).every((t,h)=>!(A[i]>>start[h]&1)||W[j]>>t&1)&&x.slice(0,k).every((t,h)=>!(N[i]>>start[h]&1)||!(W[j]>>t&1))){
     x[k]=j;
     if(!auts.some(p=>{for(let h=0;h<=k;h++)if(p[x[h]]!==x[h])return p[x[h]]<x[h];return false;}))lay(k+1,u|1<<j);
    }
   }
   lay(0,0);
  }
 }
 projects(0,A,N);
 function process(A,N){
  function sane(a,n,l){
   for(let u=0;u<a.length;u++){
    if(pop(a[u])>deg(u))return false;
    for(const v of wide(a[u]&~((1<<(u+1))-1))){
     const c=a[u]&a[v], k=pop(c),h=(H[u]||0)>>v&1,
       isLo=l[u]>>v&1, mid=(M[u]||0)>>v&1, upper=h?4:isLo?2:3;
     if(k>upper)return false;
     const Aavail=a[u]&~(a[v]|n[v]),Bavail=a[v]&~(a[u]|n[u]),du=deg(u)-pop(a[u]),dv=deg(v)-pop(a[v]),need=(h||isLo||mid?upper:2)-k;
     if(need>du+Math.min(pop(Aavail),dv)||need>dv+Math.min(pop(Bavail),du))return false;
     for(const w of wide(c))if(a[w]&c)return false;
    }
   }
   return true;
  }

 const sk=g.map(o=>rpLines[RP.indexOf(o)]).join('|')+';'+q+';'+r.join(',')+';'+ls.join(',')+';cyc'+r.cycles.join(',')+';s'+chosenS;
 liveSketch[sk]=(liveSketch[sk]||0)+1;
 if(require('node:process').env.DIAG&&++diagCount%8000===1)console.error('diag',diagCount,sk,H.slice(0,ne).map(pop).join(','),Date.now());
 if(require('node:process').env.SKONLY)return;
 const pure=f===ne+P.length, wedge=eEdges.length===2?maskE.findIndex(x=>pop(x)===2):-1;
 const maxE=wedge<0?0:Math.min(P.length,Math.max(...tableau[EF[wedge]].filter(W=>slots(W,4).length===pop(H[wedge])).map(W=>slots(W,2).length-pop(L[wedge]))));
 const C=Array.from({length:f-ne},(_,i)=>2-pop(L[i+ne])), ht=popEdge(H);
 if(A.slice(ne).some((_,i)=>!knownFit(A,N,H,L,M,i+ne,ord.filter(W=>slots(W,4).length===2))))return;
 const reqIncoming=Array(f).fill(0);
 for(let j=0;j<C.length;j++){
  const u=j+ne;
  let k=0;
  for(const v of wide(A[u]&~L[u]))if((H[u]&A[v])===H[u]){reqIncoming[v]|=1<<j;k++;}
  if(k>C[j])return;
 }
 const permitted=(a,i)=>{
  if(i<0)return wide(H[ne+a]).every(w=>pop(A[w])<deg(w));
  if((L[ne+a]|M[ne+a]|N[ne+a]|H[ne+a])>>i&1)return false;
  const p=H[ne+a];
  if((p>>i&1)||(p&N[i]))return false;
  if(i>=ne){const z=p&H[i];if(!z||z&(z-1)||!(z&7))return false;}
  return true;
 };
 const avail=i=>C.reduce((b,z,k)=>b|(z&&permitted(k,i)?1<<k:0),0);
 if(reqIncoming.some((m,i)=>m&~avail(i)))return;
 if(!sane(A,N,L))return;
 let minSideSpare=0;
 for(let g=0;g<T.length;g++)if(n[g]){
  const K=P.reduce((u,j,i)=>u|(j===g?1<<(i+ne):0),0);
  for(const [e,f] of [T[g],T[g].slice().reverse()])if(pop(A[e])===deg(e)){
   let demand=0,opposite=0;const links=new Set();
   for(let j=0;j<C.length;j++)if(C[j]&&!(K>>(j+ne)&1)){
    const u=j+ne;
    if(H[u]>>f&1)opposite+=C[j];
    if(!(H[u]>>e&1))continue;
    demand+=C[j];
    for(const v of wide(A[e]&~K))if(permitted(j,v)&&
      (v>=ne||tableau[EF[v]].some(W=>slots(W,4).length===pop(H[v])&&slots(W,2).length>pop(L[v])))){
      links.add(Math.min(u,v)*32+Math.max(u,v));
    }
   }
   minSideSpare=Math.max(minSideSpare,demand-links.size-opposite);
  }
 }
 function packet(i,w,s){
  if(pure&&(i<0||i>=ne)&&(s<pop(w)||pop(w)>(i<0?2:1)))return false;
  if(i>=ne&&w){
   const [a,b]=wide(H[i]);let m=0,t=0;
   for(const j of wide(w)){m+=(H[ne+j]>>a)&1;t+=(H[ne+j]>>b)&1;}
   if(s<Math.abs(m-t))return false;
  }
  const special=i>=0&&i<ne, h=i<0?0:pop(H[i]), low=(i>=ne?2:special?pop(L[i]):0)+pop(w)+s;
  const charts=allAtlas.get((special?EF[i]:8)+'|'+h+','+low)||[];
  if(!charts.length)return false;
  const K=i<0?0:A[i], lo=i<0?0:L[i], hi=i<0?0:H[i];
  let W=K,need=new Map(),neg=new Map();
  if(i>=ne)for(const j of wide(lo))need.set(j,H[j]);
  for(const j of wide(w).map(k=>k+ne)){need.set(j,H[j]);W|=1<<j|H[j];}
  if(i>=0&&(W&N[i]))return false;
  if(pop(W)>(special?EF[i]:8))return false;
  const X=wide(W);
  const has=[];
  for(const a of X){
   const vals=new Map();
   for(const b of X)if(a!==b){
    let v=(A[a]>>b&1)?1:(N[a]>>b&1)?0:-1;
    for(const [u,k] of [[a,b],[b,a]])if(need.has(u)){
     const p=need.get(u)>>k&1;if(v>=0&&p!==v)return false;v=p;
    }
    vals.set(b,v);
   }
   has.push(vals);
  }
  const kinds=X.map(j=>hi>>j&1?4:(lo>>j&1)||need.has(j)?2:i>=0&&M[i]>>j&1?3:0);
  const req=has.map((d,a)=>X.map(b=>d.get(b)??-1));
  const ck=packetMode+';'+(special?EF[i]:8)+';'+h+';'+low+';'+kinds.join('')+';'+req.map((d,a)=>d.slice(a+1).map(k=>k+1).join('')).join('.');
  if(packetCache.has(ck))return packetCache.get(ck);
  for(const G of charts){
   const gd=ORD.get(G), full=(1<<G.length)-1;
   const expected=kinds.map(k=>gd.reduce((m,z,j)=>m|(k===z||k===0&&z<4?1<<j:0),0));
   const Z=Array(X.length).fill(-1);
   function first(dep,U){
    if(dep===X.length)return true;
    let best=-1,bits=0,c=Infinity;
    for(let u=0;u<X.length;u++)if(Z[u]<0){
     let m=expected[u]&~U;
     for(let v=0;v<X.length;v++)if(Z[v]>=0&&req[u][v]>=0)m&=req[u][v]?G[Z[v]]:~G[Z[v]];
     const p=pop(m);if(!p)return false;
     if(p<c){best=u;bits=m;c=p;}
    }
    for(const i of wide(bits)){Z[best]=i;if(first(dep+1,U|1<<i))return true;Z[best]=-1;}
    return false;
   }
   const order=X.map((_,i)=>i).sort((a,b)=>pop(expected[a])-pop(expected[b])||req[b].filter(x=>x>=0).length-req[a].filter(x=>x>=0).length||b-a);
   function second(dep,dom){
    if(dep===X.length)return true;
    const u=order[dep];
    for(const i of wide(dom[u])){
     const next=dom.slice();let ok=true;
     for(let j=dep+1;j<X.length;j++){
      const v=order[j], k=req[u][v];
      next[v]&=~(1<<i)&(k<0?full:k?G[i]:~G[i]);
      if(!next[v]){ok=false;break;}
     }
     if(ok&&second(dep+1,next))return true;
    }
    return false;
   }
   if(packetMode?second(0,expected):first(0,0)){if(packetCache.size<160000)packetCache.set(ck,true);return true;}
  }
  if(packetCache.size<160000)packetCache.set(ck,false);
  return false;
 }
 const table=Array.from({length:f},()=>[]), spareSets=[];
 const B=C.reduce((x,y)=>x+y,0)+popEdge(L);
 const possible=[];for(let s=ht-B;s>=0;s-=3)possible.push(s);
 for(const s of possible){
  if(s!==chosenS)continue;
  if(s<minSideSpare)continue;
  if(pure&&!s||2*P.length-2*d>2*s+2*(f-ne-P.length)+maxE)continue;
  if(pure&&maxE===0&&s===P.length-d&&s>0)continue;
  for(let i=0;i<f;i++){table[i]=[];for(const m of limitedMasks(avail(i),i<ne?3:4))if((reqIncoming[i]&m)===reqIncoming[i])for(let t=0;t<=s;t++)if(packet(i,m,t))table[i].push([m,t]);}
  if(table.some(x=>!x.length))continue;
  const F=[];for(const m of limitedMasks(avail(-1),4))if(m)for(let t=0;t<=s;t++)if(packet(-1,m,t))F.push([m,t]);
  const ord=Array.from({length:f},(_,i)=>i).sort((a,b)=>table[a].length-table[b].length);
  const picks=Array(f).fill(null), mask=k=>C.reduce((m,x,i)=>m|(x?1<<i:0),0);
  const start=[A,N,L];
  let visits=0,S=0;
  function preview(views,i,B){
   if(i>=29)return null;
   if(!B)return views;
   const [a,n,l]=views.map(x=>x.slice());
   while(a.length<=i){n.push(1<<a.length);a.push(0);l.push(0);}
   function add(A,N,u,v){
    if(N[u]>>v&1)return false;
    cv(A,[u,v]);return true;
   }
   for(const k of wide(B)){
    const u=k+ne;
    if(!add(a,n,u,i))return null;
    for(const v of wide(H[u]))if(!add(a,n,i,v))return null;
    for(const t of wide(a[u]&~(H[u]|1<<i)))if(!add(n,a,i,t))return null;
    cv(l,[u,i]);
   }
   if(!sane(a,n,l))return null;
   return [a,n,l];
  }
  function fixes(U,left,views,spE){
   if(left<0)return;
   if(!U){if(wide(mask()).some(j=>wide(H[ne+j]).some(w=>pop(views[0][w])===deg(w))))return;fresh([],left,-1,views);return;}
   const m=mask(),maxEs=s-spE;
   const must=wide(m).filter(j=>wide(H[ne+j]).some(w=>pop(views[0][w])===deg(w))), room=Array(C.length).fill(0);
   let v=-1,choices=[],least=0,minE=0;
   for(const i of wide(U)){
    const opts=table[i].filter(([w,t])=>!(w&~m)&&t<=left&&(i>=ne||t<=maxEs));
    if(!opts.length)return;
    const vmin=Math.min(...opts.map(x=>x[1]));
    if(must.length){const allow=opts.reduce((z,x)=>z|x[0],0);for(const j of must)if(allow>>j&1)room[j]++}
    least+=vmin;if(i<ne)minE+=vmin;
    if(v<0||opts.length<choices.length){v=i;choices=opts;}
   }
   if(least>left||minE>maxEs||must.some(j=>room[j]<C[j]))return;
   const has=choices.reduce((z,x)=>z|x[0],0), force=must.reduce((z,j)=>z|((has>>j&1)&&room[j]===C[j]?1<<j:0),0);
   for(const [w,t] of choices)if((force&w)===force){
    const next=preview(views,v,w);if(!next)continue;
    for(const j of wide(w))C[j]--;picks[v]=[w,t];fixes(U^(1<<v),left-t,next,spE+(v<ne?t:0));for(const j of wide(w))C[j]++;
   }
  }
  function fresh(P,left,prev,views){
   visits++;
   const m=mask();
   if(!m){
    if(left%2||left>2*s||left>0&&s<2)return;
    for(let four=0;four<=Math.floor(left/4);four++)addPure(P.concat(Array(four).fill([0,4]),Array(left/2-2*four).fill([0,2])));
    return;
   }
   function addPure(edges){
    const R=picks.concat(edges),ff=R.length;if(ff>29)return;
    const ha=H.concat(Array(ff-f).fill(0)),la=L.concat(Array(ff-f).fill(0)),ma=M.concat(Array(ff-f).fill(0)),na=N.concat(Array.from({length:ff-f},(_,i)=>1<<(i+f)));
    const aa=A.concat(Array(ff-f).fill(0)), targets=C.map((_,i)=>wide(L[i+ne]||0)), signs=[...na];
    for(let i=0;i<ff;i++)for(const j of wide(R[i][0])){
     const u=j+ne;if(aa[u]>>i&1){
      if((ha[u]|la[u]|ma[u])>>i&1)return;
     }
     cv(aa,[u,i]);cv(la,[u,i]);targets[j].push(i);
     for(const v of wide(H[u]))cv(aa,[i,v]);
    }
    for(const W of targets){if(W.length!==2)return;cv(signs,W);}
    if(signs.some((x,i)=>x&aa[i]))return;
    const rr=R.map(O=>O[1]),type=rr.map((v,i)=>allAtlas.get((i<ne?EF[i]:8)+'|'+pop(ha[i])+','+(pop(la[i])+v)));
    if(type.some(t=>!t?.length))return;
    function graph(k){
     const need=rr.reduce((x,n,i)=>x|(n?1<<i:0),0);
     if(rr.some((n,i)=>n&&pop(need&~(signs[i]|ha[i]|la[i]|ma[i]|1<<i))<n))return;
     if(aa.some((_,i)=>!fullSeedFit(aa,signs,ha,la,i,type[i],rr,ma)))return;
     const x=rr.findIndex(t=>t>0);
     if(x<0){
      S++;

      const MM=ma.map((z,i)=>z|(aa[i]&~(ha[i]|la[i])));
      add({A:aa.slice(),N:signs.slice(),H:ha,L:la.slice(),M:MM,type,s,meta:[n,d,q,r,ls]});return;
     }
     for(let j=Math.max(k,x+1);j<ff;j++)if(rr[j]&&!(signs[x]>>j&1)&&!((ha[x]|la[x]|ma[x])>>j&1)){
      const old=aa[x]>>j&1;rr[x]--;rr[j]--;cv(aa,[x,j]);cv(la,[x,j]);
      if(sane(aa,signs,la))graph(rr[x]?j+1:0);
      rr[x]++;rr[j]++;la[x]^=1<<j;la[j]^=1<<x;
      if(!old){aa[x]^=1<<j;aa[j]^=1<<x;}
     }
    }
    graph(0);return;
   }
   const p=m&-m;
   for(let i=Math.max(0,prev);i<F.length;i++){
    const[w,t]=F[i];if(!(w&p)||w&~m||t>left)continue;
    const next=preview(views,f+P.length,w);if(!next)continue;
    for(const j of wide(w))C[j]--;P.push([w,t]);fresh(P,left-t,mask()&p?i:-1,next);P.pop();for(const j of wide(w))C[j]++;
   }
  }
  if(sane(A,N,L))fixes((1<<f)-1,2*s,start,0);
  if(S){const k=sk;report[k]=(report[k]||0)+S;}
 }
}
}
const seen=new Set();
function add(x){
 const key0=[...x.A,...x.N,...x.H,...x.L,...x.M].join(',');
 if(!seen.has(key0)){seen.add(key0);allSeeds.push(x);}
}
function isoReps(seeds){
 const buckets=new Map(),out=[];
 for(const z of seeds){
  const n=z.A.length;
  const W=[z.A,z.N,z.H,z.L,z.M],base=Array.from({length:n},(_,v)=>v<ne?v+1:0);
  let c=base;
  for(;;){
   const words=c.map((k,v)=>[k,...W.map(T=>wide(T[v]).map(w=>c[w]).sort((a,b)=>a-b).join(','))].join('/'));
   const vals=[...new Set(words)].sort();const next=words.map(w=>vals.indexOf(w));
   if(new Set(c).size===vals.length){
    const k=vals.join(';')+'#'+next.slice().sort((a,b)=>a-b).join(',');
    const B=buckets.get(k)||[];if(!buckets.has(k))buckets.set(k,B);
    let duplicate=false;
    for(const [q,cc] of B){
     if(q.A.length!==n)continue;
     const V=[q.A,q.N,q.H,q.L,q.M], order=[...Array(n).keys()].sort((a,b)=>Number(b<ne)-Number(a<ne)||pop(z.A[b])-pop(z.A[a]));
     const P=[];
     function go(i,used){
      if(i===n)return true;
      const a=order[i];
      for(let b=0;b<n;b++){
       if((used>>b&1)||next[a]!==cc[b]||(a<ne||b<ne)&&a!==b)continue;
       if(P.some((t,j)=>W.some((row,h)=>(row[a]>>order[j]&1)!==(V[h][b]>>t&1))))continue;
       P.push(b);if(go(i+1,used|1<<b))return true;P.pop();
      }
      return false;
     }
     if(go(0,0)){duplicate=true;break;}
    }
    if(!duplicate){B.push([z,next]);out.push(z);}
    break;
   }
   c=next;
  }
 }
 return out;
}
let quickCount=0;
function scan(){
 let count=0;
 const ends=[[0,0],[0,1],[0,2],[1,1],[1,2],[2,2]],g=[];
 const x=eStatus.filter(v=>v===4).length,k=eStatus.filter(v=>v===2).length;
 const base=EF.map((_,j)=>eEdges.filter((p,i)=>eStatus[i]===4&&p.includes(j)).length);
 const pp=[[0,1],[0,2],[1,2]], stat=pp.map(([i,j])=>maskE[i]>>j&1?eStatus[eEdges.findIndex(([a,b])=>a===i&&b===j)]-1:0);
 const pm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]].map(v=>pp.map(([a,b])=>pp.findIndex(([i,j])=>i===Math.min(v[a],v[b])&&j===Math.max(v[a],v[b])))).filter(v=>v.every((j,i)=>stat[j]===stat[i]));
 const tmap=T.map(([i,j])=>pp.findIndex(([a,b])=>i===a&&j===b));
 function groups(i){
  if(i<T.length){for(const a of RP){g.push(a);groups(i+1);g.pop();}return;}
  const P=g.reduce((u,v)=>u+v.n,0),d=g.reduce((u,v)=>u+v.ans.length,0),flex=x+d-k;
  if(!d||flex<1)return;
  if(require('node:process').env.DMAX&&d>+require('node:process').env.DMAX)return;
  if(require('node:process').env.DMIN&&d<+require('node:process').env.DMIN)return;
  const gi=pp.map((e,j)=>tmap.includes(j)?RP.indexOf(g[tmap.indexOf(j)]):0);
  if(pm.some(p=>{for(let i=0;i<3;i++)if(gi[i]!==gi[p[i]])return gi[p[i]]<gi[i];return false;}))return;
  const h=EF.map((_,j)=>T.reduce((z,p,i)=>z+(p.includes(j)?g[i].n:0),base[j]));
  if(h.some(y=>y>10))return;
  for(const a of hsig[0])if(a>=h[0])for(const b of hsig[1])if(b>=h[1])for(const c of hsig[2])if(c>=h[2]){
   const dem=[a-h[0],b-h[1],c-h[2]],q=dem.reduce((u,v)=>u+v,0);
   if(q%2||q/2>flex)continue;
   const L=[],r=[],cycles=[];
   function cyc(B,start,inner){
    if(P+q+inner>26)return;
    if(q||inner)for(let spare=B;spare>=0;spare-=3){
     r.cycles=cycles;
     count++;gen(g,r,spare,q,L);
    }
    for(let n=start;n<=B;n++){cycles.push(n);cyc(B-n,n,inner+n);cycles.pop();}
   }
   function walk(i,B,start,inner){
    if(P+q+inner>26)return;
    if(i===q/2){cyc(B,4,inner);return;}
    const prev=r.at(-1)||0;
    for(let z=prev;z<=B;z++){
     const low=i&&z===prev?start:0;
     for(let j=low;j<ends.length;j++){
      const [a,b]=ends[j];
      if(dem[a]<(a===b?2:1)||dem[b]<1)continue;
      dem[a]--;dem[b]--;r.push(z);L.push(a,b);walk(i+1,B-z,j,inner+z);L.length-=2;r.pop();dem[a]++;dem[b]++;
     }
    }
   }
   walk(0,flex-q/2,0,0);
  }
 }
 groups(0);return count;
}
console.log('high caps',hcap,'ordinary grouped reciprocal shapes',RP.length);
const modes=require('node:process').env.MODES==='ONE'?[0]:[0,1];
for(const S of statusCodes){
 if(require('node:process').env.STATUS&&require('node:process').env.STATUS!==S.join(''))continue;
 if(require('node:process').env.STATUS_SET&&!require('node:process').env.STATUS_SET.split(',').includes(S.join('')))continue;
 eEdges=universalE.filter((_,i)=>S[i]);T=universalE.filter((_,i)=>!S[i]);
 eStatus=S.filter(Boolean).map(a=>a+1);
 maskE=Array(ne).fill(0);for(const e of eEdges)cv(maskE,e);
 let expected;
 for(const p of modes){
  packetMode=p;seen.clear();allSeeds.length=0;for(const k of Object.keys(report))delete report[k];
  for(const k of Object.keys(liveSketch))delete liveSketch[k];
  quickCount=0;
  const raw=scan(), equal=[...seen].sort();
  if(require('node:process').env.QUICK)console.log('exact preprojection',S.join(''),p,quickCount,raw);
  if(p===0)expected=equal;else assert.deepEqual(equal,expected);
  if(require('node:process').env.SKLOG)console.log('sketch',S.join(''),p,Object.keys(liveSketch).length,Object.values(liveSketch).reduce((a,b)=>a+b,0));
  const digest=require('node:crypto').createHash('sha256').update(equal.join('\n')).digest('hex');
  console.log(family,'statuses',S.join(''),'packet mode',p,'raw',raw,JSON.stringify(report),'unique',allSeeds.length,'sha256',digest);
 }

 const reps=isoReps(allSeeds);
 console.log(family,'statuses',S.join(''),'fixed-exception signed-isomorphism reps',reps.length);
 for(const mode of modes){
  const sum={nodes:0,max:0,cap:0,whole:0};
  if(!require('node:process').env.NOCOMPLETE)for(const z of reps){
   high=z.H;fixed=z.A.length;special=ne;goal=29;lowCount=popEdge(z.L);want=[lowCount];Csets=z.type.slice(0,ne);Psets=z.type;
   for(const W of Csets.concat(Psets).flat()){if(!ORD.has(W))ORD.set(W,W.map(pop));if(!AUT.has(W))AUT.set(W,autos(W));}
   stats={n:0,max:0,cap:0,complete:0};
   const out=rec(z.A.slice(),z.N.slice(),z.L.slice(),z.M.slice(),0,mode);
   if(out)throw Error('candidate, inconclusive '+JSON.stringify({z,out}));
   sum.nodes+=stats.n;sum.max=Math.max(sum.max,stats.max);sum.cap+=stats.cap;sum.whole+=stats.complete;
  }
  console.log(family,'statuses',S.join(''),'completion mode',mode,JSON.stringify(sum));
 }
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
console.log('PASS scoped packet and typed completion replay',family);
